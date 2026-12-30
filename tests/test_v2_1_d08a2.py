"""Unit & Integration Tests for `DIRECTIVE_08A2` (`v2.1-frozen`).

Covers:
  - §0: 4 zero-byte-change forbidden files match `v2-frozen` SHA-256 digests.
  - §2: External DAG commutativity canonicalizer (`src/joint/comm_canon.py` + `src/joint/n1f_heal.py`):
        * `ProofTreeBuilder` literal `(op, lhs, rhs)` interning preserved (`x & y` != `y & x`, no `REFL` shortcut);
        * All 5 commutative operators (`+ * & | ^`) canonicalized across multi-occurrence shared DAG blocks and verified by both `.py` (normal + `-O`) and `.mjs` TCB checkers across widths `4, 8, 64, 256`;
        * Clean fallback to uncanonicalized `v2-frozen` path when `MAX_COMM_CANON_STEPS` is exceeded.
  - §3: `scripts/run_08b_exam.py` input contract & hardening (all 9 items):
        * Full-file dirty-input rejection collecting all invalid lines (`JSON`, non-dict, missing/whitespace/dup `qid`, `null`/whitespace `obf`/`out`, `"out": null` overriding `"gt"`, `null`/`true`/`64.7`/`"64"`/`0`/`4097`/missing `width`, wrong `obf_hash`);
        * `--default-width`, `"out"` over `"gt"` precedence, and whitespace-normalized `obf_hash` deduplication;
        * Width-parametric mutations on `4`-bit OMI (`5` mutations), `8`-bit OMI (`5` mutations), `256`-bit rows, plus non-fatal logging of unmutable slots, `skipped_parse_error`, and `skipped_negative_shift`;
        * `--freeze-manifest` verification (missing / tampered refusal) and `.git`-less directory (`git_head: null`);
        * `MAX_EXAM_START_LOAD_1M = 2.0` load gate & `--ignore-load-gate`;
        * `--smt-workers` `<= 8` guard & accurate exit-code / signal reporting on non-OOM SMT worker exits;
        * 300s SMT review (`sample` and `unsolved` per-solver skip + merged `10s + 300s` comparison table);
        * Default `--disable-entry-probes` mutation pass, `--skip-mutations-no-probes`, and `cli_args` recording.
  - §5: Static AST transitive import closure (`scripts/generate_freeze_manifest.py`) & external `sitecustomize.py` runtime audit hook catching warm `__pycache__/*.pyc` + `SIGKILL` (`scripts/verify_freeze_runtime_trace.py`).
"""

from __future__ import annotations

import gzip
import hashlib
import json
import os
from pathlib import Path
import py_compile
import random
import shutil
import signal
import subprocess
import sys
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

import pytest

ROOT = Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

import scripts.generate_freeze_manifest as gfm
import scripts.run_08b_exam as exam_mod
import scripts.verify_freeze_runtime_trace as rt_trace
import src.joint.comm_canon as cc_mod
from src.joint.dispatcher import prove_joint_pair
from src.joint.n1f_heal import prove_n1d_and_n1f_single_pass
from src.joint.proof_tree import ProofTreeBuilder
from tools.verify_cert_standalone import verify_cert_or_tree

NODE_BIN = shutil.which("node") or "node"
PY_CHECKER = ROOT / "tools" / "verify_cert_standalone.py"
MJS_CHECKER = ROOT / "tools" / "verify_cert_standalone.mjs"

V2_FROZEN_FORBIDDEN_SHA256 = {
    "tools/verify_cert_standalone.py": "cd2c585c17b54d33c633bd349d2c357087e8c4e28475b6f94b41970f505b0314",
    "tools/verify_cert_standalone.mjs": "7ac72ef2b5bcffc23a1c5ee9aa2ccfed41220e07118d97522029d912d4c34afe",
    "docs/CERTIFICATE_FORMAT.md": "fa12094fea6c3129ab825afd4b7b1f0d823b5b0f3b5b33c31f5865fe53eaf9",
    "scripts/mba_equiv_cli.py": "6d856b7235f3ede72155420e58b44777d45e7b07c0258f544bfd9ba6d782de2d",
}


def _sha256_path(p: Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()


def _verify_all_three_checkers(obf: str, out_e: str, width: int, cert_obj: Dict[str, Any], tmp_path: Path) -> None:
    vr = verify_cert_or_tree(obf, out_e, width, cert_obj)
    assert vr.ok, f"Python in-process checker rejected: {vr.reason}"

    batch_p = tmp_path / "chk_batch.jsonl"
    batch_p.write_text(
        json.dumps(
            {
                "id": "t0",
                "obf": obf,
                "out": out_e,
                "width": width,
                "cert_json": json.dumps(cert_obj, separators=(",", ":")),
            }
        )
        + "\n",
        encoding="utf-8",
    )
    p_pyo = subprocess.run(
        [sys.executable, "-O", str(PY_CHECKER), "--batch-jsonl", str(batch_p)],
        capture_output=True,
        text=True,
        check=True,
    )
    assert json.loads(p_pyo.stdout.strip())["ok"] is True

    if Path(NODE_BIN).is_file():
        p_mjs = subprocess.run(
            [NODE_BIN, str(MJS_CHECKER), "--batch-jsonl", str(batch_p)],
            capture_output=True,
            text=True,
            check=True,
        )
        assert json.loads(p_mjs.stdout.strip())["ok"] is True


def _write_mini_manifest(manifest_path: Path, repo_root: Path = ROOT) -> Path:
    targets = [
        "scripts/mba_equiv_cli.py",
        "scripts/run_08b_exam.py",
        "tools/verify_cert_standalone.py",
        "tools/verify_cert_standalone.mjs",
        "docs/CERTIFICATE_FORMAT.md",
    ]
    doc = {
        "tag": "test-manifest",
        "files": [
            {"path": rel, "bytes": (repo_root / rel).stat().st_size, "sha256": _sha256_path(repo_root / rel)}
            for rel in targets
        ],
    }
    manifest_path.parent.mkdir(parents=True, exist_ok=True)
    manifest_path.write_text(json.dumps(doc, indent=2) + "\n", encoding="utf-8")
    return manifest_path


# ---------------------------------------------------------------------------
# §0: Zero-byte change check on the 4 forbidden files
# ---------------------------------------------------------------------------


def test_sec0_four_forbidden_files_untouched() -> None:
    expected = {
        "tools/verify_cert_standalone.py": "cd2c585c17b54d33c633bd349d2c357087e8c4e28475b6f94b41970f505b0314",
        "tools/verify_cert_standalone.mjs": "7ac72ef2b5bcffc23a1c5ee9aa2ccfed41220e07118d97522029d912d4c34afe",
        "docs/CERTIFICATE_FORMAT.md": "fa12094fea6c3129ab825afd4b7b1f0d823b5b0f3b5b33c31f586d65fe53eaf9",
        "scripts/mba_equiv_cli.py": "6d856b7235f3ede72155420e58b44777d45e7b07c0258f544bfd9ba6d782de2d",
    }
    for rel, exp_sha in expected.items():
        assert _sha256_path(ROOT / rel) == exp_sha, f"Forbidden file modified: {rel}"


# ---------------------------------------------------------------------------
# §2: External Commutativity Canonicalizer Tests
# ---------------------------------------------------------------------------


def test_sec2_ptb_literal_interning_preserved_and_no_refl_shortcut() -> None:
    ptb = ProofTreeBuilder(64)
    nx = ptb.var("x")
    ny = ptb.var("y")
    for op in ("ADD", "MUL", "AND", "OR", "XOR"):
        n_xy = ptb.binary(op, nx, ny)
        n_yx = ptb.binary(op, ny, nx)
        assert n_xy != n_yx, f"ProofTreeBuilder must keep literal (op, lhs, rhs) interning for {op}"

    jr = prove_joint_pair("x & y", "y & x", w=64, timeout_s=5.0, emit_cert=True)
    assert jr.verdict == "PROVED_EQUAL"
    assert jr.stage != "REFL"
    assert jr.cert_obj is not None
    assert verify_cert_or_tree("x & y", "y & x", 64, jr.cert_obj).ok


@pytest.mark.parametrize("width", [4, 8, 64, 256])
def test_sec2_comm_canon_all_five_ops_multi_occurrence_collapse(width: int, tmp_path: Path) -> None:
    # Shared nonlinear subblocks written with opposite operand orders across all 5 commutative ops (+ * & | ^)
    b1 = "((x * y) + (z | w))"
    b2 = "((w | z) + (y * x))"
    c1 = "((a & b) ^ (x * z))"
    c2 = "((z * x) ^ (b & a))"
    obf = f"(({b1} ^ {c1}) + 2 * ({c2} & {b2})) | ({b2} & {c1})"
    out_e = f"({c1} + {b1}) | ({c2} & {b1})"

    res = prove_n1d_and_n1f_single_pass(obf, out_e, w=width, timeout_s=8.0, reserve_for_a4x=False)
    assert res.verdict == "PROVED_EQUAL"
    assert res.comm_canon_used is True
    assert res.comm_canon_swaps >= 4
    assert res.tree_obj is not None
    _verify_all_three_checkers(obf, out_e, width, res.tree_obj, tmp_path)


def test_sec2_comm_canon_step_cap_clean_fallback(monkeypatch: pytest.MonkeyPatch, tmp_path: Path) -> None:
    # Force canonicalization to hit step cap immediately; pair is still provable via uncanonicalized fallback
    monkeypatch.setattr(cc_mod, "MAX_COMM_CANON_STEPS", 1)
    # Also patch default argument on canonicalize_ptb_roots via wrapper or module attribute check
    orig_fn = cc_mod.canonicalize_ptb_roots

    def _capped(ctx, roots, deadline, step_cap=1):
        return orig_fn(ctx, roots, deadline, step_cap=1)

    import src.joint.n1f_heal as nh_mod

    monkeypatch.setattr(nh_mod, "canonicalize_ptb_roots", _capped)

    obf = "(((y * x) ^ (z + a)) + (2 * ((a + z) & (y * x))))"
    out_e = "((y * x) + (a + z))"
    res = prove_n1d_and_n1f_single_pass(obf, out_e, w=64, timeout_s=8.0, reserve_for_a4x=False)
    assert res.verdict == "PROVED_EQUAL"
    assert res.comm_canon_fallback_reason is not None
    assert "comm_canon_step_cap" in res.comm_canon_fallback_reason
    assert res.tree_obj is not None
    _verify_all_three_checkers(obf, out_e, 64, res.tree_obj, tmp_path)


# ---------------------------------------------------------------------------
# §3: `scripts/run_08b_exam.py` Input Contract & Hardening Tests
# ---------------------------------------------------------------------------


def test_sec3_dirty_input_rejects_whole_file_listing_all_invalid_lines(tmp_path: Path) -> None:
    dirty_lines = [
        json.dumps({"qid": "q_valid_1", "obf": "x + y", "out": "y + x", "width": 64}),  # line 1: valid
        "{not valid json",  # line 2: invalid JSON
        json.dumps(["not", "an", "object"]),  # line 3: non-dict top-level
        json.dumps({"obf": "x", "out": "x", "width": 64}),  # line 4: missing qid
        json.dumps({"qid": "   \t ", "obf": "x", "out": "x", "width": 64}),  # line 5: whitespace-only qid
        json.dumps({"qid": "q_valid_1", "obf": "x", "out": "x", "width": 64}),  # line 6: duplicate qid
        json.dumps({"qid": "q_null_obf", "obf": None, "out": "x", "width": 64}),  # line 7: null obf
        json.dumps({"qid": "q_ws_obf", "obf": "   ", "out": "x", "width": 64}),  # line 8: whitespace-only obf
        json.dumps({"qid": "q_null_out_with_gt", "obf": "x", "out": None, "gt": "x", "width": 64}),  # line 9: out:null with gt
        json.dumps({"qid": "q_w_null", "obf": "x", "out": "x", "width": None}),  # line 10: null width
        json.dumps({"qid": "q_w_bool", "obf": "x", "out": "x", "width": True}),  # line 11: bool width
        json.dumps({"qid": "q_w_float", "obf": "x", "out": "x", "width": 64.7}),  # line 12: float width
        json.dumps({"qid": "q_w_str", "obf": "x", "out": "x", "width": "64"}),  # line 13: str width
        json.dumps({"qid": "q_w_zero", "obf": "x", "out": "x", "width": 0}),  # line 14: width < 1
        json.dumps({"qid": "q_w_4097", "obf": "x", "out": "x", "width": 4097}),  # line 15: width > 4096
        json.dumps({"qid": "q_w_missing", "obf": "x", "out": "x"}),  # line 16: missing width without --default-width
        json.dumps(
            {
                "qid": "q_bad_hash",
                "obf": "x + y",
                "out": "x + y",
                "width": 64,
                "obf_hash": hashlib.sha256(b"x + y").hexdigest(),  # raw string hash != normalize_whitespace hash!
            }
        ),  # line 17: mismatched obf_hash
    ]
    dirty_p = tmp_path / "dirty_exam.jsonl"
    dirty_p.write_text("\n".join(dirty_lines) + "\n", encoding="utf-8")

    with pytest.raises(exam_mod.ExamInputValidationError) as exc_info:
        exam_mod.validate_and_load_exam_rows(dirty_p, default_width=None)

    bad_line_nos = [ln for ln, _ in exc_info.value.errors]
    assert bad_line_nos == list(range(2, 18)), f"Expected all invalid lines 2..17 reported, got {bad_line_nos}"

    # Verify CLI exits non-zero before creating out_dir or summary.json
    mini_mf = _write_mini_manifest(tmp_path / "mini_manifest.json")
    out_dir = tmp_path / "should_not_run_out"
    proc = subprocess.run(
        [
            sys.executable,
            str(ROOT / "scripts" / "run_08b_exam.py"),
            "--input",
            str(dirty_p),
            "--out-dir",
            str(out_dir),
            "--freeze-manifest",
            str(mini_mf),
            "--ignore-load-gate",
            "--smt-solvers",
            "",
        ],
        cwd=ROOT,
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc.returncode != 0
    for ln in range(2, 18):
        assert f"line {ln}:" in proc.stderr
    assert not (out_dir / "summary.json").exists()


def test_sec3_default_width_out_precedence_and_whitespace_obf_hash(tmp_path: Path) -> None:
    h_xy = exam_mod.compute_obf_hash("x + y")
    rows_in = [
        # Missing width (filled by --default-width 32), both "out" and "gt" ("out" wins!)
        {"qid": "q1", "obf": "x + y", "out": "y + x", "gt": "x - y", "obf_hash": h_xy},
        # Whitespace-differing obf without pre-filled obf_hash -> must deduplicate to same obf_hash group!
        # Also omits "out" and uses "gt" fallback.
        {"qid": "q2", "obf": "  x   +\t y  ", "gt": "(x ^ y) + 2 * (x & y)"},
    ]
    in_p = tmp_path / "valid_opts.jsonl"
    in_p.write_text("\n".join(json.dumps(r) for r in rows_in) + "\n", encoding="utf-8")

    # Without default_width -> rejected!
    with pytest.raises(exam_mod.ExamInputValidationError):
        exam_mod.validate_and_load_exam_rows(in_p, default_width=None)

    rows, meta = exam_mod.validate_and_load_exam_rows(in_p, default_width=32)
    assert len(rows) == 2
    assert meta["default_width_filled_rows"] == 2
    assert meta["both_out_and_gt_rows"] == 1
    assert meta["gt_used_when_out_absent_rows"] == 1
    assert rows[0]["out"] == "y + x"
    assert rows[1]["out"] == "(x ^ y) + 2 * (x & y)"
    assert rows[0]["obf_hash"] == rows[1]["obf_hash"] == h_xy


def test_sec3_4bit_8bit_256bit_mutations_and_nonfatal_unmutable_row(tmp_path: Path) -> None:
    rows_in = [
        # 4-bit OUT_MUL_INSIDE (requires 5 distinct non-equal mutations; previously crashed fallback `(0, 1, 7, 3)`)
        {"qid": "q_w4_omi", "obf": "((x * y) ^ z) + 2 * ((x * y) & z)", "out": "(x * y) + z", "width": 4},
        # 8-bit OUT_MUL_INSIDE (requires 5 distinct non-equal mutations)
        {"qid": "q_w8_omi", "obf": "((y * x) | z) + ((x * y) & z)", "out": "(x * y) + z", "width": 8},
        # 256-bit row (previously crashed `assert 1 <= w <= 64` in `make_probes_w`)
        {"qid": "q_w256", "obf": "(x ^ y) + 2 * (x & y)", "out": "x + y", "width": 256},
        # Unmutable 1-bit constant row when requesting extra slots beyond distinct 1-bit constant candidates
        {"qid": "q_w1_const", "obf": "0", "out": "0", "width": 1},
        # Syntax error row -> skipped_parse_error (must not abort exam!)
        {"qid": "q_parse_err", "obf": "x +", "out": "x", "width": 8},
        # Negative shift row -> skipped_negative_shift (must not abort exam!)
        {"qid": "q_neg_shift", "obf": "x << -1", "out": "0", "width": 8},
    ]
    in_p = tmp_path / "widths_and_edge_muts.jsonl"
    in_p.write_text("\n".join(json.dumps(r) for r in rows_in) + "\n", encoding="utf-8")
    mini_mf = _write_mini_manifest(tmp_path / "mini_manifest.json")
    out_dir = tmp_path / "exam_out"

    proc = subprocess.run(
        [
            sys.executable,
            str(ROOT / "scripts" / "run_08b_exam.py"),
            "--input",
            str(in_p),
            "--out-dir",
            str(out_dir),
            "--freeze-manifest",
            str(mini_mf),
            "--ignore-load-gate",
            "--workers",
            "2",
            "--mutations-per-row",
            "12",
            "--omi-extra-mutations",
            "4",
            "--smt-solvers",
            "",
        ],
        cwd=ROOT,
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc.returncode == 0, f"Exam unexpectedly aborted: {proc.stderr}"
    summary = json.loads((out_dir / "summary.json").read_text(encoding="utf-8"))
    mc = summary["mutations_control"]
    assert mc["mutations_by_width"]["4"] == 16  # 12 base + 4 OMI extra, all 16 distinct 4-bit mutations!
    assert mc["mutations_by_width"]["8"] == 16  # 12 base + 4 OMI extra
    assert mc["mutations_by_width"]["256"] == 12
    assert mc["skipped_parse_error"] == 1
    assert mc["skipped_negative_shift"] == 1
    assert mc["generation_failures_count"] >= 1  # q_w1_const exhausted distinct 1-bit candidates + 2 skipped rows
    assert mc["normal_pass"]["false_equals"] == 0
    assert "no_entry_probes_pass" in mc  # enabled by default!
    assert mc["no_entry_probes_pass"]["false_equals"] == 0
    assert summary["cli_args"]["mutations_per_row"] == 12
    assert summary["skip_mutations_no_probes"] is False


def test_sec3_freeze_manifest_load_gate_worker_caps_and_gitless_dir(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    in_p = tmp_path / "one.jsonl"
    in_p.write_text(json.dumps({"qid": "q1", "obf": "x + y", "out": "y + x", "width": 64}) + "\n", encoding="utf-8")

    # 1. Missing manifest -> refused
    ap = exam_mod.build_arg_parser()
    args_missing_mf = ap.parse_args(
        [
            "--input",
            str(in_p),
            "--out-dir",
            str(tmp_path / "o1"),
            "--freeze-manifest",
            str(tmp_path / "nonexistent.json"),
            "--ignore-load-gate",
            "--smt-solvers",
            "",
        ]
    )
    with pytest.raises(RuntimeError, match="freeze manifest missing"):
        exam_mod.run_exam(args_missing_mf)

    # 2. Tampered manifest SHA-256 -> refused
    bad_mf = tmp_path / "tampered_manifest.json"
    bad_mf.write_text(
        json.dumps({"tag": "bad", "files": [{"path": "scripts/mba_equiv_cli.py", "sha256": "0" * 64}]}) + "\n",
        encoding="utf-8",
    )
    args_bad_mf = ap.parse_args(
        [
            "--input",
            str(in_p),
            "--out-dir",
            str(tmp_path / "o2"),
            "--freeze-manifest",
            str(bad_mf),
            "--ignore-load-gate",
            "--smt-solvers",
            "",
        ]
    )
    with pytest.raises(RuntimeError, match="sha256 mismatch"):
        exam_mod.run_exam(args_bad_mf)

    # 3. Host load gate > MAX_EXAM_START_LOAD_1M (2.0) -> refused unless --ignore-load-gate
    good_mf = _write_mini_manifest(tmp_path / "good_manifest.json")
    monkeypatch.setattr(os, "getloadavg", lambda: (2.75, 2.1, 1.5))
    args_high_load = ap.parse_args(
        [
            "--input",
            str(in_p),
            "--out-dir",
            str(tmp_path / "o3"),
            "--freeze-manifest",
            str(good_mf),
            "--smt-solvers",
            "",
        ]
    )
    with pytest.raises(RuntimeError, match="MAX_EXAM_START_LOAD_1M"):
        exam_mod.run_exam(args_high_load)

    # 4. --smt-workers > 8 without --allow-gt8-workers -> refused
    args_gt8 = ap.parse_args(
        [
            "--input",
            str(in_p),
            "--out-dir",
            str(tmp_path / "o4"),
            "--freeze-manifest",
            str(good_mf),
            "--ignore-load-gate",
            "--workers",
            "4",
            "--smt-workers",
            "9",
            "--smt-solvers",
            "",
        ]
    )
    with pytest.raises(ValueError, match="--smt-workers must be <= 8"):
        exam_mod.run_exam(args_gt8)

    # 5. Directory without `.git`: get_git_metadata_optional returns `(None, None)`
    assert exam_mod.get_git_metadata_optional(tmp_path) == (None, None)

    # Run with `--ignore-load-gate` + `--skip-mutations-no-probes` + simulated `.git`-less ROOT
    monkeypatch.setattr(exam_mod, "get_git_metadata_optional", lambda _root=ROOT: (None, None))
    args_ok = ap.parse_args(
        [
            "--input",
            str(in_p),
            "--out-dir",
            str(tmp_path / "o_ok"),
            "--freeze-manifest",
            str(good_mf),
            "--ignore-load-gate",
            "--workers",
            "1",
            "--smt-workers",
            "1",
            "--skip-mutations-no-probes",
            "--smt-solvers",
            "",
        ]
    )
    summary = exam_mod.run_exam(args_ok)
    assert summary["git_head"] is None
    assert summary["git_dirty"] is None
    assert summary["load_gate"]["ignore_load_gate"] is True
    assert summary["freeze_manifest_sha256"] == _sha256_path(good_mf)
    assert summary["skip_mutations_no_probes"] is True
    assert "no_entry_probes_pass" not in summary["mutations_control"]


def test_sec3_smt_worker_non_oom_exit_code_and_signal_classification(tmp_path: Path) -> None:
    fake_worker = tmp_path / "fake_smt_worker.py"
    fake_worker.write_text(
        "import json, os, signal, sys, time\n"
        "sys.stdout.write(json.dumps({'ready': True, 'pid': os.getpid()}) + '\\n')\n"
        "sys.stdout.flush()\n"
        "for ln in sys.stdin:\n"
        "    req = json.loads(ln)\n"
        "    mode = req['obf']\n"
        "    if mode == 'exit3':\n"
        "        os._exit(3)\n"
        "    elif mode == 'sigterm':\n"
        "        os.kill(os.getpid(), signal.SIGTERM)\n"
        "        time.sleep(1)\n"
        "    elif mode == 'oom':\n"
        "        sys.stdout.write(json.dumps({'oom': True, 'qid': req['qid'], 'solver': req['solver']}) + '\\n')\n"
        "        sys.stdout.flush()\n"
        "        os._exit(0)\n"
        "    elif mode == 'hang':\n"
        "        time.sleep(10)\n",
        encoding="utf-8",
    )
    slot = exam_mod._SmtHardKillSlot(worker_cmd=[sys.executable, str(fake_worker)])
    try:
        r_exit = slot.run_task({"qid": "q1", "solver": "z3", "obf": "exit3", "out": "0", "width": 64, "timeout_s": 2.0})
        assert r_exit["verdict"] == "UNKNOWN"
        assert r_exit["reason"] == "child_exited:3"

        r_sig = slot.run_task({"qid": "q2", "solver": "z3", "obf": "sigterm", "out": "0", "width": 64, "timeout_s": 2.0})
        assert r_sig["verdict"] == "UNKNOWN"
        assert r_sig["reason"] == "child_killed_by_signal:SIGTERM(15)"

        r_oom = slot.run_task({"qid": "q3", "solver": "z3", "obf": "oom", "out": "0", "width": 64, "timeout_s": 2.0})
        assert r_oom["verdict"] == "UNKNOWN"
        assert r_oom["reason"] == "child_oom_killed"

        r_hk = slot.run_task({"qid": "q4", "solver": "z3", "obf": "hang", "out": "0", "width": 64, "timeout_s": 0.2})
        assert r_hk["verdict"] == "UNKNOWN"
        assert r_hk["reason"] == "parent_hard_killed"

        assert slot.abnormal_exits == 2
        assert slot.oom_kills == 1
        assert slot.hard_kills == 1
    finally:
        slot.close()


def test_sec3_smt_300s_sample_skips_already_solved_per_solver_and_merges_table(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    rows_in = [
        {"qid": "q_both_10s", "obf": "x + y", "out": "y + x", "width": 64},
        {"qid": "q_only_bz_10s", "obf": "x ^ y", "out": "y ^ x", "width": 64},
        {"qid": "q_only_z3_10s", "obf": "x & y", "out": "y & x", "width": 64},
        {"qid": "q_neither_10s", "obf": "x | y", "out": "y | x", "width": 64},
    ]
    in_p = tmp_path / "smt300.jsonl"
    in_p.write_text("\n".join(json.dumps(r) for r in rows_in) + "\n", encoding="utf-8")
    good_mf = _write_mini_manifest(tmp_path / "good_mf.json")

    executed_calls: List[Tuple[float, List[Tuple[str, str]]]] = []

    def _mock_run_smt(rows, solvers, timeout_s, workers, out_jsonl, skip_pairs=None):
        pairs = [
            (r["qid"], slv)
            for r in rows
            for slv in solvers
            if skip_pairs is None or (r["qid"], slv) not in skip_pairs
        ]
        executed_calls.append((timeout_s, pairs))
        res_list = []
        for q, slv in pairs:
            if timeout_s < 50.0:
                solved = (
                    q == "q_both_10s"
                    or (q == "q_only_bz_10s" and slv == "bitwuzla")
                    or (q == "q_only_z3_10s" and slv == "z3")
                )
            else:
                # At 300s, z3 newly solves q_only_bz_10s and bitwuzla newly solves q_neither_10s
                solved = (q == "q_only_bz_10s" and slv == "z3") or (q == "q_neither_10s" and slv == "bitwuzla")
            res_list.append(
                {
                    "qid": q,
                    "solver": slv,
                    "verdict": "PROVED_EQUAL" if solved else "UNKNOWN",
                    "reason": None if solved else "timeout",
                    "ms": 12.0,
                }
            )
        out_jsonl.parent.mkdir(parents=True, exist_ok=True)
        out_jsonl.write_text("\n".join(json.dumps(x) for x in res_list) + "\n", encoding="utf-8")
        return {
            "timeout_s": timeout_s,
            "requested_workers": workers,
            "active_workers": 1,
            "tasks_executed": len(pairs),
            "wall_s": 0.01,
            "by_solver": {},
            "vbs_proved_equal_raw": len({x["qid"] for x in res_list if x["verdict"] == "PROVED_EQUAL"}),
            "vbs_proved_equal_obf_hash_groups": len({x["qid"] for x in res_list if x["verdict"] == "PROVED_EQUAL"}),
            "results": res_list,
        }

    monkeypatch.setattr(exam_mod, "run_smt_opponents", _mock_run_smt)
    ap = exam_mod.build_arg_parser()
    args = ap.parse_args(
        [
            "--input",
            str(in_p),
            "--out-dir",
            str(tmp_path / "out_300"),
            "--freeze-manifest",
            str(good_mf),
            "--ignore-load-gate",
            "--workers",
            "1",
            "--smt-workers",
            "1",
            "--skip-mutations",
            "--smt-solvers",
            "bitwuzla,z3",
            "--smt-timeout-s",
            "10.0",
            "--smt-300s-mode",
            "sample",
            "--smt-300s-sample-cap",
            "10",
        ]
    )
    summary = exam_mod.run_exam(args)
    assert len(executed_calls) == 2
    _, pairs_300 = executed_calls[1]
    # q_both_10s excluded completely; (q_only_bz_10s, bitwuzla) and (q_only_z3_10s, z3) skipped!
    assert set(pairs_300) == {
        ("q_only_bz_10s", "z3"),
        ("q_only_z3_10s", "bitwuzla"),
        ("q_neither_10s", "bitwuzla"),
        ("q_neither_10s", "z3"),
    }
    merged_cohort = summary["smt_300s_review"]["merged_10s_plus_300s"]["on_300s_candidate_cohort"]
    assert merged_cohort["total_rows"] == 3
    assert merged_cohort["by_solver"]["bitwuzla"]["proved_10s_raw"] == 1
    assert merged_cohort["by_solver"]["bitwuzla"]["newly_proved_300s_raw"] == 1
    assert merged_cohort["by_solver"]["bitwuzla"]["merged_proved_equal_raw"] == 2
    assert merged_cohort["by_solver"]["z3"]["proved_10s_raw"] == 1
    assert merged_cohort["by_solver"]["z3"]["newly_proved_300s_raw"] == 1
    assert merged_cohort["by_solver"]["z3"]["merged_proved_equal_raw"] == 2
    assert merged_cohort["vbs_merged_10s_300s_proved_equal_raw"] == 3

    merged_full = summary["smt_300s_review"]["merged_10s_plus_300s"]["on_full_exam_dataset"]
    assert merged_full["total_rows"] == 4
    assert merged_full["vbs_merged_10s_300s_proved_equal_raw"] == 4


# ---------------------------------------------------------------------------
# §5: Static Transitive Import Closure & Runtime `.pyc` + `SIGKILL` Audit Hook
# ---------------------------------------------------------------------------


def test_sec5_static_import_closure_and_warm_pyc_sigkill_audit_hook(tmp_path: Path) -> None:
    # 1. Synthetic repo tree testing static AST transitive closure + dynamic importlib detection
    fake_repo = tmp_path / "fake_repo"
    (fake_repo / "scripts").mkdir(parents=True)
    (fake_repo / "pkg").mkdir(parents=True)
    (fake_repo / "snap").mkdir(parents=True)
    (fake_repo / "pkg" / "__init__.py").write_text("", encoding="utf-8")
    (fake_repo / "pkg" / "leaf.py").write_text("X = 1\n", encoding="utf-8")
    (fake_repo / "scripts" / "helper_hidden.py").write_text("from pkg import leaf\n", encoding="utf-8")
    (fake_repo / "snap" / "dyn_target.py").write_text("Y = 2\n", encoding="utf-8")
    ep = fake_repo / "scripts" / "entry.py"
    ep.write_text(
        "import importlib\n"
        "from scripts.helper_hidden import leaf\n"
        "def load():\n"
        "    return importlib.import_module('dyn_target')\n",
        encoding="utf-8",
    )
    closure, dyn_sites = gfm.compute_static_import_closure(
        [ep], repo_root=fake_repo, extra_search_dirs=[fake_repo / "snap"]
    )
    rels = {str(p.relative_to(fake_repo.resolve())) for p in closure}
    assert rels == {
        "scripts/entry.py",
        "scripts/helper_hidden.py",
        "pkg/__init__.py",
        "pkg/leaf.py",
        "snap/dyn_target.py",
    }
    assert len(dyn_sites) == 1
    assert dyn_sites[0]["resolved_repo_files"] == ["snap/dyn_target.py"]

    # 2. Precompile `scripts/helper_hidden.py` to `__pycache__/*.pyc`, DELETE the `.py` source or keep warm `.pyc`,
    #    and kill child with `SIGKILL` immediately after import -> audit hook MUST still log `scripts/helper_hidden.py`!
    pyc_p = Path(py_compile.compile(str(fake_repo / "scripts" / "helper_hidden.py"), doraise=True))
    assert pyc_p.is_file()
    tr = rt_trace.run_traced_subprocess(
        [
            sys.executable,
            "-c",
            f"import os, signal, sys; sys.path.insert(0, {str(fake_repo)!r}); import scripts.helper_hidden; os.kill(os.getpid(), signal.SIGKILL)",
        ],
        repo_root=fake_repo,
        manifest_paths={"scripts/entry.py"},
    )
    assert tr["returncode"] == -int(signal.SIGKILL)
    assert "scripts/helper_hidden.py" in tr["unlisted_repo_files"]
    assert "pkg/leaf.py" in tr["unlisted_repo_files"]
