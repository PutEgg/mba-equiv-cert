"""Unit tests for DIRECTIVE_06 §§4.1–4.3 (Unified CLI + Single-File Standalone Python TCB)."""

from __future__ import annotations

import ast
import gzip
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from src.cert_verify.verify_cert import verify_certificate as verify_cert_pkg
from src.joint.dispatcher import prove_joint_pair
from tools.verify_cert_standalone import verify_certificate as verify_cert_tcb

CLI_PATH = ROOT / "scripts" / "mba_equiv_cli.py"
TCB_PATH = ROOT / "tools" / "verify_cert_standalone.py"


def test_tcb_zero_non_stdlib_imports() -> None:
    src = TCB_PATH.read_text(encoding="utf-8")
    tree = ast.parse(src)
    stdlib_names = set(sys.stdlib_module_names)
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                top = alias.name.split(".")[0]
                assert top in stdlib_names, f"Non-stdlib import in TCB: {alias.name}"
        elif isinstance(node, ast.ImportFrom):
            assert node.level == 0, "Relative import forbidden in standalone TCB"
            assert node.module is not None
            top = node.module.split(".")[0]
            assert top in stdlib_names, f"Non-stdlib from-import in TCB: {node.module}"


def test_tcb_matches_pkg_across_all_four_cert_types() -> None:
    pairs = [
        # 1. A6 carry automaton (stateful carry + shift)
        ("((x ^ y) + 2 * (x & y)) << 3", "(x + y) << 3", 64, "A6_CARRY_AUTOMATON_POTENTIAL"),
        # 2. Rule 1 syntactic minterm poly
        ("(x & y) * (x | y) + (x & ~y) * (~x & y)", "x * y", 64, "RULE1_SYNTACTIC_MINTERM_POLY"),
        # 3. Rule 1 atom-simplified minterm poly (inner carry-automaton simplified before outer poly)
        ("(((x ^ y) + 2 * (x & y) - x - y) | x) * z", "x * z", 64, "RULE1_ATOM_SIMP_MINTERM_POLY"),
        # 4. Rule 2 falling factorial
        ("(1 << 63) * x * (x - 1) + y", "y", 64, "RULE2_FALLING_FACTORIAL"),
    ]
    seen_types = set()
    for obf, out_e, w, exp_ct in pairs:
        res = prove_joint_pair(obf, out_e, w=w, timeout_s=5.0, emit_cert=True)
        assert res.verdict == "PROVED_EQUAL", f"Failed to prove {obf} == {out_e}: {res}"
        assert res.cert_type == exp_ct, f"Expected {exp_ct}, got {res.cert_type}"
        assert res.cert_obj is not None
        seen_types.add(res.cert_type)

        r_pkg = verify_cert_pkg(obf, out_e, w, res.cert_obj)
        r_tcb = verify_cert_tcb(obf, out_e, w, res.cert_obj)
        assert r_pkg.ok and r_tcb.ok, f"Honest cert rejected: pkg={r_pkg}, tcb={r_tcb}"

        # Wrong expression binding must be rejected by both
        r_pkg_bad = verify_cert_pkg(f"({obf}) + 1", out_e, w, res.cert_obj)
        r_tcb_bad = verify_cert_tcb(f"({obf}) + 1", out_e, w, res.cert_obj)
        assert (not r_pkg_bad.ok) and (not r_tcb_bad.ok)

    assert len(seen_types) == 4


def test_cli_prove_verify_and_batch_exit_codes(tmp_path: Path) -> None:
    cert_file = tmp_path / "eq.cert.json"

    # 1. `prove` -> PROVED_EQUAL (exit 0) + writes cert
    p1 = subprocess.run(
        [
            sys.executable,
            str(CLI_PATH),
            "prove",
            "--obf",
            "(x ^ y) + 2 * (x & y)",
            "--out",
            "x + y",
            "--width",
            "64",
            "--cert-out",
            str(cert_file),
        ],
        capture_output=True,
        text=True,
        check=False,
    )
    assert p1.returncode == 0, p1.stderr
    j1 = json.loads(p1.stdout)
    assert j1["verdict"] == "PROVED_EQUAL"
    assert j1["cert_verified"] is True
    assert cert_file.exists()

    # 2. `verify-cert` -> valid (exit 0), tampered -> rejected (exit 1)
    v_ok = subprocess.run(
        [
            sys.executable,
            str(CLI_PATH),
            "verify-cert",
            "--obf",
            "(x ^ y) + 2 * (x & y)",
            "--out",
            "x + y",
            "--width",
            "64",
            "--cert",
            str(cert_file),
        ],
        capture_output=True,
        text=True,
        check=False,
    )
    assert v_ok.returncode == 0
    assert json.loads(v_ok.stdout)["ok"] is True

    v_bad = subprocess.run(
        [
            sys.executable,
            str(CLI_PATH),
            "verify-cert",
            "--obf",
            "(x ^ y) + 2 * (x & y)",
            "--out",
            "x + y + 1",
            "--width",
            "64",
            "--cert",
            str(cert_file),
        ],
        capture_output=True,
        text=True,
        check=False,
    )
    assert v_bad.returncode == 1
    assert json.loads(v_bad.stdout)["ok"] is False

    # 3. `prove` -> REFUTED (exit 10) with counterexample
    p_ref = subprocess.run(
        [
            sys.executable,
            str(CLI_PATH),
            "prove",
            "--obf",
            "(x ^ y) + 2 * (x & y)",
            "--out",
            "x + y + 1",
            "--width",
            "64",
        ],
        capture_output=True,
        text=True,
        check=False,
    )
    assert p_ref.returncode == 10
    j_ref = json.loads(p_ref.stdout)
    assert j_ref["verdict"] == "REFUTED"
    assert isinstance(j_ref["counterexample"], dict)

    # 4. `prove` -> UNKNOWN (exit 20) when only uncertified stage or unsupported op applies
    p_unk = subprocess.run(
        [
            sys.executable,
            str(CLI_PATH),
            "prove",
            "--obf",
            "(x >> 3) ^ y",
            "--out",
            "y ^ (x >> 3)",
            "--width",
            "64",
        ],
        capture_output=True,
        text=True,
        check=False,
    )
    assert p_unk.returncode == 20
    j_unk = json.loads(p_unk.stdout)
    assert j_unk["verdict"] == "UNKNOWN"
    assert j_unk["reason"].startswith("uncertified_stage:")

    # 5. `batch` -> processes all 3 verdicts + writes compressed .jsonl.gz certs
    in_jsonl = tmp_path / "in.jsonl"
    out_jsonl = tmp_path / "out.jsonl"
    certs_gz = tmp_path / "certs.jsonl.gz"
    in_jsonl.write_text(
        "\n".join(
            [
                json.dumps({"qid": "q_eq", "obf": "x + y", "out": "(x | y) + (x & y)", "width": 64}),
                json.dumps({"qid": "q_neq", "obf": "x + y", "out": "x + y + 5", "width": 64}),
                json.dumps({"qid": "q_unk", "obf": "x << (-1)", "out": "0", "width": 64}),
            ]
        )
        + "\n",
        encoding="utf-8",
    )
    p_bat = subprocess.run(
        [
            sys.executable,
            str(CLI_PATH),
            "batch",
            "--input",
            str(in_jsonl),
            "--output",
            str(out_jsonl),
            "--workers",
            "2",
            "--cert-jsonl-gz",
            str(certs_gz),
        ],
        capture_output=True,
        text=True,
        check=False,
    )
    assert p_bat.returncode == 0, p_bat.stderr
    rows = [json.loads(ln) for ln in out_jsonl.read_text(encoding="utf-8").splitlines() if ln.strip()]
    assert [r["verdict"] for r in rows] == ["PROVED_EQUAL", "REFUTED", "UNKNOWN"]
    assert rows[0]["cert_verified"] is True
    assert rows[0]["cert_path"].endswith("#1")
    assert isinstance(rows[1]["counterexample"], dict)
    assert rows[2]["reason"] == "negative_shift"

    # Check streaming --batch-jsonl on TCB
    cert_lines = gzip.decompress(certs_gz.read_bytes()).decode("utf-8").splitlines()
    assert len(cert_lines) == 1
    batch_ver_in = tmp_path / "ver_batch.jsonl.gz"
    with gzip.open(batch_ver_in, "wt", encoding="utf-8") as gf:
        gf.write(
            json.dumps(
                {
                    "id": "b1",
                    "obf": "x + y",
                    "out": "(x | y) + (x & y)",
                    "width": 64,
                    "cert_json": cert_lines[0],
                }
            )
            + "\n"
        )
        gf.write(
            json.dumps(
                {
                    "id": "b2",
                    "obf": "x + y + 1",
                    "out": "(x | y) + (x & y)",
                    "width": 64,
                    "cert_json": cert_lines[0],
                }
            )
            + "\n"
        )
    pv = subprocess.run(
        [sys.executable, str(TCB_PATH), "--batch-jsonl", str(batch_ver_in)],
        capture_output=True,
        text=True,
        check=False,
    )
    assert pv.returncode == 0, pv.stderr
    vrows = [json.loads(ln) for ln in pv.stdout.splitlines() if ln.strip()]
    assert vrows[0] == {"id": "b1", "ok": True, "error": None}
    assert vrows[1]["id"] == "b2" and vrows[1]["ok"] is False


def test_cli_prove_rejects_out_of_range_shift_subexpr_via_checker() -> None:
    """`x << (15 + 1)` vs `0` at w=4 must be blocked by the CLI standalone language gate."""
    p = subprocess.run(
        [
            sys.executable,
            str(CLI_PATH),
            "prove",
            "--obf",
            "x << (15 + 1)",
            "--out",
            "0",
            "--width",
            "4",
        ],
        capture_output=True,
        text=True,
        check=False,
    )
    assert p.returncode == 20, f"Expected exit 20 (UNKNOWN) for out-of-language shift: {p.stdout}"
    j = json.loads(p.stdout)
    assert j["verdict"] == "UNKNOWN", f"Must report UNKNOWN: {j}"
    assert j["cert_verified"] is None
    assert "cert_error" not in j
    assert isinstance(j.get("reason"), str) and j["reason"].startswith("outside_certificate_language:")

