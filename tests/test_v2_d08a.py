"""Production unit & adversarial regression tests for DIRECTIVE_08A (v2 certified prover & unified dual checkers).

Covers:
  1. Zero `explore/` imports across all of `src/`, `scripts/`, `tools/`, and `tests/`.
  2. §2 Top-level polynomial zones & all 4 pitfalls:
     - Pitfall 1: bitwise `NOT` (`~`) stays inside top-level zones (`QSynth-TigressEA:160:cobra` clean-room + dev check).
     - Pitfall 2: `"整式对整式"` (`whole_expr_vs_whole_expr`) candidate accounting.
     - Pitfall 3: `MAX_ZONE_POLY_TERMS` skips Object `(三)` cleanly while continuing `(一)` and `(二)`.
     - Pitfall 4: 2-adic power-of-two coefficient denoising (`_denoise_coeff_2adic_on_probes`) + two-round top-level heal.
  3. §3 Production integration invariants:
     - Single unified `_prove_certified_pair` (`proved_stage` vs `last_tried_stage`, `allow_refute` gate).
     - `REFL` shortcut strictly after the 3 guards (`negative_shift`, `S`-tag, `shl_nonconst`) and 11-op language check.
     - Proof-tree size limit (`ProofTreeEmitLimitError`) clean fallback to `A4X` / `UNKNOWN("tree_size_limit:...")`.
     - `scripts/mba_equiv_cli.py` `verify_ms` & `total_wall_ms` fields + `--disable-entry-probes`.
     - `scripts/joint_cli.py --verify-certs` on 1 `EQUATIONAL_PROOF_TREE` and 1 `N1_LAYERED_SUBMODULE` certificate.
  4. §4 Consolidated `D07` §§2.4, 3.7, 5.7 controls & all `237` wrong-replacement adversarial trials (`Mode A` + `Mode B`).
"""

from __future__ import annotations

import ast
import copy
import json
from pathlib import Path
import shutil
import subprocess
import sys
import time
from typing import Dict, List, Optional, Tuple

import pytest

ROOT = Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from src.eval_ref import eval_dag_scalar
from src.joint import n1f_heal as n1f_mod
from src.joint import proof_tree as pt_mod
from src.joint.a6_cert import prove_a6_certified
from src.joint.certified_stages import _prove_certified_pair
from src.joint.dispatcher import prove_joint_pair
from src.joint.n1_cert import prove_n1_certified
from src.joint.n1f_heal import (
    N1fPipelineResult,
    _PtbAnalyzer,
    _denoise_coeff_2adic_on_probes,
    _try_heal_zone_poly_subsum,
    prove_n1d_and_n1f_single_pass,
    prove_step4_local_lemma,
)
from src.joint.proof_tree import ProofTreeBuilder
from src.parser import parse_pair
from tools.verify_cert_standalone import verify_cert_or_tree

NODE_BIN = shutil.which("node") or "node"
MJS_CHECKER = ROOT / "tools" / "verify_cert_standalone.mjs"
CLI_PATH = ROOT / "scripts" / "mba_equiv_cli.py"
JOINT_CLI_PATH = ROOT / "scripts" / "joint_cli.py"


def _assert_dual_checkers(obf: str, out_e: str, w: int, cert_obj: dict, tmp_path: Path, expect_ok: bool = True) -> None:
    vr_py = verify_cert_or_tree(obf, out_e, w, cert_obj)
    assert vr_py.ok is expect_ok, f"Python checker ok={vr_py.ok} != {expect_ok}: {vr_py.error}"

    batch_in = tmp_path / "dual_check.jsonl"
    batch_in.write_text(
        json.dumps({"id": "c0", "obf": obf, "out": out_e, "width": w, "cert": cert_obj}, separators=(",", ":")) + "\n",
        encoding="utf-8",
    )
    proc = subprocess.run(
        [NODE_BIN, str(MJS_CHECKER), "--batch-jsonl", str(batch_in)],
        capture_output=True,
        text=True,
        timeout=30.0,
        check=True,
    )
    rec = json.loads(proc.stdout.strip())
    assert rec["ok"] is expect_ok, f"Node.js checker ok={rec['ok']} != {expect_ok}: {rec.get('error')}"


def _split_prod(x_s: str, y_s: str) -> str:
    return f"((({x_s} & {y_s}) * ({x_s} | {y_s})) + (({x_s} & (~{y_s})) * ((~{x_s}) & {y_s})))"


# ---------------------------------------------------------------------------
# 1. Zero `explore/` Imports & Zero TCB Asserts (§3.1 & §4 item 5)
# ---------------------------------------------------------------------------


def test_zero_explore_imports_and_zero_tcb_asserts() -> None:
    scan_dirs = [ROOT / "src", ROOT / "scripts", ROOT / "tools", ROOT / "tests"]
    checked = 0
    for d in scan_dirs:
        for pf in sorted(d.rglob("*.py")):
            tree = ast.parse(pf.read_text(encoding="utf-8"), filename=str(pf))
            checked += 1
            for node in ast.walk(tree):
                if isinstance(node, ast.Import):
                    for alias in node.names:
                        assert not alias.name.startswith("explore"), f"{pf} imports explore: {alias.name}"
                elif isinstance(node, ast.ImportFrom):
                    mod = node.module or ""
                    assert not mod.startswith("explore"), f"{pf} imports from explore: {mod}"
    assert checked >= 30

    tcb_py = ROOT / "tools" / "verify_cert_standalone.py"
    tcb_tree = ast.parse(tcb_py.read_text(encoding="utf-8"), filename=str(tcb_py))
    asserts = [n.lineno for n in ast.walk(tcb_tree) if isinstance(n, ast.Assert)]
    assert asserts == [], f"Found assert statements in standalone Python TCB at lines: {asserts}"
    for node in ast.walk(tcb_tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                assert not alias.name.startswith("src"), f"TCB imports src: {alias.name}"
        elif isinstance(node, ast.ImportFrom):
            assert not (node.module or "").startswith("src"), f"TCB imports from src: {node.module}"


# ---------------------------------------------------------------------------
# 2. §2 Top-Level Polynomial Zones & Pitfalls 1–4
# ---------------------------------------------------------------------------


def test_pitfall1_not_in_top_zone_qsynth_tigress_160_cobra(tmp_path: Path) -> None:
    """§2 Pitfall 1 (L50): `~(split - 1)` is healed via top-level Object (二) inside bitwise NOT."""
    u = "(d * (a * d))"
    split = _split_prod(u, "a")
    obf = f"(~({split} - 1))"
    out_e = f"(~(({u} * a) - 1))"

    r_n1f = prove_n1d_and_n1f_single_pass(obf, out_e, w=64)
    assert r_n1f.verdict == "PROVED_EQUAL" and r_n1f.tree_obj is not None
    assert r_n1f.top_zone_object_stats["top_2_inner_mul_subnode"]["proved"] >= 1
    _assert_dual_checkers(obf, out_e, 64, r_n1f.tree_obj, tmp_path, expect_ok=True)

    rj = prove_joint_pair(obf, out_e, w=64, emit_cert=True)
    assert rj.verdict == "PROVED_EQUAL" and rj.stage in ("N1F_CERT", "N1F_N1")
    assert rj.cert_type == "EQUATIONAL_PROOF_TREE" and rj.cert_obj is not None

    # If full dev track2 dataset is present locally (not in clean RC export), also verify exact dev row!
    track2_dev = ROOT / "data" / "benchmarks" / "track2_dev.jsonl"
    if track2_dev.exists():
        found = 0
        for ln in track2_dev.read_text(encoding="utf-8").splitlines():
            if not ln.strip():
                continue
            row = json.loads(ln)
            rid = str(row.get("id", row.get("qid", "")))
            if "QSynth-TigressEA:160:cobra" in rid:
                found += 1
                out_col = row.get("out", row.get("gt"))
                rj_dev = prove_joint_pair(row["obf"], out_col, w=64, timeout_s=10.0, emit_cert=True)
                assert rj_dev.verdict == "PROVED_EQUAL" and rj_dev.cert_obj is not None
                _assert_dual_checkers(row["obf"], out_col, 64, rj_dev.cert_obj, tmp_path, expect_ok=True)
        assert found >= 1


def test_top_zone_split_product_whole_expr_and_2adic_two_round_heal(tmp_path: Path) -> None:
    """§2 L35–38 & Pitfalls 2, 4: top-level root/subnode heal, whole-expr accounting, and 2-adic denoising."""
    # 1. Exact §2 L35 algebraic identity: `((a*a)&a)*((a*a)|a) + ((a*a)&~a)*(~(a*a)&a) == a*(a*a)`
    obf1 = "((((a * a) & a) * ((a * a) | a)) + (((a * a) & (~a)) * ((~(a * a)) & a)))"
    out1 = "(a * (a * a))"
    r1 = prove_n1d_and_n1f_single_pass(obf1, out1, w=64)
    assert r1.verdict == "PROVED_EQUAL" and r1.tree_obj is not None
    assert r1.whole_expr_stats["trials"] >= 1
    _assert_dual_checkers(obf1, out1, 64, r1.tree_obj, tmp_path, expect_ok=True)

    # 2. Pitfall 4: non-adjacent top-level partial sum with 2-adic kernel noise + probe-zero front split (`4 | T` -> `2 & T == 0`)
    u_bw = "((x & (-4)) * (y & (-4)))"
    v_bw = "(((~x) & (-4)) * ((~y) & (-4)))"
    t_and = f"({u_bw} & {v_bw})"
    # Split `2 * t_and` into `((~2 & t_and) * (2 & ~t_and))` and `((2 & t_and) * (2 | t_and))` separated by `(u_bw ^ v_bw)`!
    p1 = f"(((~2) & {t_and}) * (2 & (~{t_and})))"
    p2 = f"((2 & {t_and}) * (2 | {t_and}))"
    obf2 = f"(({p1} + ({u_bw} ^ {v_bw})) + {p2})"
    out2 = f"({u_bw} + {v_bw})"

    ptb_chk = ProofTreeBuilder(64, forbidden_vars={"x", "y"})
    obf2_nid = ptb_chk.import_expr_str(obf2)
    out2_nid = ptb_chk.import_expr_str(out2)
    t_nid = ptb_chk.import_expr_str(t_and)
    ana_chk = _PtbAnalyzer(ptb_chk, ["x", "y"], 64)
    polluted_c = (2 - (1 << 59)) & ((1 << 64) - 1)
    assert _denoise_coeff_2adic_on_probes(polluted_c, ana_chk.fp(t_nid), 64) == 2

    # Without 2-adic denoising (`enable_2adic_cano=False`), Object (三) misses (`None`); WITH 2-adic denoising (`True`), it HITS!
    rt_off = N1fPipelineResult("UNKNOWN", "NONE", "OTHER", None, None)
    assert _try_heal_zone_poly_subsum(ana_chk, obf2_nid, "top_3_poly_subsum", [out2_nid], 1e18, {}, rt_off, False) is None
    rt_on = N1fPipelineResult("UNKNOWN", "NONE", "OTHER", None, None)
    assert _try_heal_zone_poly_subsum(ana_chk, obf2_nid, "top_3_poly_subsum", [out2_nid], 1e18, {}, rt_on, True) is not None

    r2 = prove_n1d_and_n1f_single_pass(obf2, out2, w=64)
    assert r2.verdict == "PROVED_EQUAL" and r2.tree_obj is not None
    _assert_dual_checkers(obf2, out2, 64, r2.tree_obj, tmp_path, expect_ok=True)


def test_max_zone_poly_terms_skips_obj3_and_continues_obj1_obj2(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """§2 Pitfall 3 (L52): hitting `MAX_ZONE_POLY_TERMS` skips Object (三) on that zone without aborting (一)/(二)."""
    monkeypatch.setattr(n1f_mod, "MAX_ZONE_POLY_TERMS", 3)
    split = _split_prod("(x * y)", "z")
    # `obf` has NO inner split product (only `((a + b) * (c + d)) + ((x * y) * z)` = 5 terms > cap 3), so `obf` reaches
    # top-zone Object (三), hits `MAX_ZONE_POLY_TERMS = 3`, records a hit and skips cleanly; then `out_e` heals `split`
    # via top-zone Object (二) and completes the proof!
    obf = "(((a + b) * (c + d)) + ((x * y) * z))"
    out_e = f"(((a + b) * (c + d)) + {split})"
    res = prove_n1d_and_n1f_single_pass(obf, out_e, w=64)
    assert res.zone_poly_term_cap_hits >= 1
    assert res.verdict == "PROVED_EQUAL" and res.tree_obj is not None
    _assert_dual_checkers(obf, out_e, 64, res.tree_obj, tmp_path, expect_ok=True)


# ---------------------------------------------------------------------------
# 3. §3 Guard Ordering, Tree-Size Fallback, & CLI Integrations
# ---------------------------------------------------------------------------


def test_refl_guard_ordering_and_tree_size_limit_fallback(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """§3.5 (L72–76): REFL sits strictly after the 3 guards + 11-op language check; tree size cap falls back cleanly."""
    # 1. Negative shift identical pair -> UNKNOWN("negative_shift"), never REFL
    r_neg = prove_joint_pair("x << -1", "x << -1", w=64)
    assert r_neg.verdict == "UNKNOWN" and r_neg.reason == "negative_shift" and r_neg.cert_obj is None

    # 2. S-tag (`>>`) identical pair -> A4X (`S_ONLY_A4X`), never REFL proof tree; default CLI -> UNKNOWN
    r_shr = prove_joint_pair("x >> 1", "x >> 1", w=64)
    assert r_shr.route == "S_ONLY_A4X" and r_shr.stage == "A4X" and r_shr.cert_type != "EQUATIONAL_PROOF_TREE"
    p_shr = subprocess.run(
        [sys.executable, str(CLI_PATH), "prove", "--obf", "x >> 1", "--out", "x >> 1", "--width", "64"],
        capture_output=True,
        text=True,
        check=False,
    )
    assert p_shr.returncode == 20 and json.loads(p_shr.stdout)["verdict"] == "UNKNOWN"

    # 3. Non-const shift identical pair -> UNKNOWN("shl_nonconst"), never REFL
    r_nc = prove_joint_pair("x << y", "x << y", w=64)
    assert r_nc.verdict == "UNKNOWN" and r_nc.reason == "shl_nonconst" and r_nc.cert_obj is None

    # 4a. `x << 64` vs `x << 64` at w=64 -> behavior identical to baseline (`A6`, NOT `REFL` proof tree, §3.5 L73)
    r_sh64 = prove_joint_pair("x << 64", "x << 64", w=64)
    assert r_sh64.stage == "A6" and r_sh64.cert_type == "A6_CARRY_AUTOMATON_POTENTIAL"

    # 4b. Out-of-certificate-language shift `x << (0xffffffffffffffff + 1)` vs self at w=64 -> never REFL; CLI -> UNKNOWN
    oob_expr = "x << (0xffffffffffffffff + 1)"
    r_oob = prove_joint_pair(oob_expr, oob_expr, w=64)
    assert r_oob.stage != "REFL" and r_oob.cert_type != "EQUATIONAL_PROOF_TREE"
    for extra in ([], ["--allow-uncertified"], ["--no-verify-cert"]):
        p_oob = subprocess.run(
            [sys.executable, str(CLI_PATH), "prove", "--obf", oob_expr, "--out", oob_expr, "--width", "64", *extra],
            capture_output=True,
            text=True,
            check=False,
        )
        j_oob = json.loads(p_oob.stdout)
        assert p_oob.returncode == 20 and j_oob["verdict"] == "UNKNOWN"
        assert j_oob["reason"].startswith("outside_certificate_language:")
        assert j_oob.get("certified") is not True

    # 5. Valid identical 11-op expression -> 1-step REFL proof tree accepted by both checkers + timing fields in CLI
    r_ok = prove_joint_pair("((x * y) & z) + 1", "(((x) * (y)) & (z)) + 1", w=64)
    assert r_ok.verdict == "PROVED_EQUAL" and r_ok.stage == "REFL" and r_ok.cert_type == "EQUATIONAL_PROOF_TREE"
    assert r_ok.cert_obj is not None
    _assert_dual_checkers("((x * y) & z) + 1", "(((x) * (y)) & (z)) + 1", 64, r_ok.cert_obj, tmp_path, expect_ok=True)

    p_ok = subprocess.run(
        [sys.executable, str(CLI_PATH), "prove", "--obf", "((x * y) & z) + 1", "--out", "((x * y) & z) + 1"],
        capture_output=True,
        text=True,
        check=False,
    )
    j_ok = json.loads(p_ok.stdout)
    assert p_ok.returncode == 0 and j_ok["verdict"] == "PROVED_EQUAL" and j_ok["certified"] is True
    assert isinstance(j_ok["verify_ms"], (int, float)) and j_ok["verify_ms"] >= 0.0
    assert abs(j_ok["total_wall_ms"] - (j_ok["ms"] + j_ok["verify_ms"])) < 0.01

    # 6. Tree-size limit fallback (§3.5 L76): cap `MAX_PROOF_STEPS = 1`
    monkeypatch.setattr(pt_mod, "MAX_PROOF_STEPS", 1)
    # At w=16 (where A4X does not run), falls through to UNKNOWN("tree_size_limit:...")
    r_lim16 = prove_joint_pair("(((x * y) ^ z) + (2 * ((x * y) & z)))", "((x * y) + z)", w=16)
    assert r_lim16.verdict == "UNKNOWN" and (r_lim16.reason or "").startswith("tree_size_limit:")
    # At w=64 on a pair A4X can prove by congruence abstraction + linear MBA theorem, falls through cleanly to A4X!
    r_lim64 = prove_joint_pair("(((x * y) ^ z) + (2 * ((x * y) & z)))", "((x * y) + z)", w=64)
    assert r_lim64.verdict == "PROVED_EQUAL" and r_lim64.stage == "A4X"


def test_joint_cli_verify_certs_on_proof_tree_and_n1_cert(tmp_path: Path) -> None:
    """§3.8 (L80): `scripts/joint_cli.py --verify-certs` verifies both `EQUATIONAL_PROOF_TREE` and `N1_LAYERED_SUBMODULE`."""
    cdir = tmp_path / "jcli_certs"
    reqs = [
        {
            "qid": "tree_n1f",
            "obf": f"({_split_prod('(x * y)', 'z')} ^ a)",
            "out": "(((x * y) * z) ^ a)",
            "width": 64,
        },
        {
            "qid": "leaf_n1",
            "obf": "8 * ((x - 1) & y) * (((x - 1) & y) - 1)",
            "out": "0",
            "width": 4,
        },
    ]
    proc = subprocess.run(
        [
            sys.executable,
            str(JOINT_CLI_PATH),
            "--cert-dir",
            str(cdir),
            "--verify-certs",
        ],
        input="\n".join(json.dumps(r) for r in reqs) + "\n",
        capture_output=True,
        text=True,
        timeout=30.0,
        check=True,
    )
    rows = [json.loads(ln) for ln in proc.stdout.strip().splitlines()]
    assert len(rows) == 2
    assert rows[0]["verdict"] == "PROVED_EQUAL" and rows[0]["cert_type"] == "EQUATIONAL_PROOF_TREE"
    assert rows[1]["verdict"] == "PROVED_EQUAL" and rows[1]["cert_type"] == "N1_LAYERED_SUBMODULE"
    for req, row in zip(reqs, rows):
        cert_obj = json.loads(Path(row["cert_path"]).read_text(encoding="utf-8"))
        _assert_dual_checkers(req["obf"], req["out"], req["width"], cert_obj, tmp_path, expect_ok=True)


# ---------------------------------------------------------------------------
# 4. §4 Consolidated D07 §§2.4, 3.7, 5.7 Controls on Production `src/` & `tools/`
# ---------------------------------------------------------------------------


def test_d07_sec2_4_sec3_7_sec5_7_controls(tmp_path: Path) -> None:
    """§4 L95: Re-verify D07 §§2.4, 3.7, and 5.7 positive & negative controls on production modules."""
    # §2.4: All 6 proof-tree rules (`LEAF`, `SYMM`, `SUBST`, `CONG`, `REFL`, `TRANS`) + SHL hole rejection
    d1, d2, _ = parse_pair("(u ^ v) + (2 * (u & v))", "u + v")
    a6_res = prove_a6_certified(d1, d2, w=64, emit_cert=True)
    assert a6_res.verdict == "PROVED_EQUAL" and a6_res.cert_obj is not None
    ptb = ProofTreeBuilder(64, forbidden_vars={"x", "y", "z"})
    u_n, v_n = ptb.var("u"), ptb.var("v")
    lhs_leaf = ptb.binary("ADD", ptb.binary("XOR", u_n, v_n), ptb.binary("MUL", ptb.const(2), ptb.binary("AND", u_n, v_n)))
    rhs_leaf = ptb.binary("ADD", u_n, v_n)
    s0 = ptb.add_leaf(lhs_leaf, rhs_leaf, a6_res.cert_obj)
    s1 = ptb.add_symm(s0)
    xp1 = ptb.binary("ADD", ptb.var("x"), ptb.const(1))
    yn, zn = ptb.var("y"), ptb.var("z")
    s2 = ptb.add_subst(s1, {"u": xp1, "v": yn})
    hole = ptb.fresh_var("__h")
    ctx = ptb.binary("ADD", ptb.var(hole), zn)
    s3 = ptb.add_cong(s2, ctx, hole=hole)
    _, r3 = ptb.step_pairs[s3]
    s4 = ptb.add_refl(r3)
    s5 = ptb.add_trans(s3, s4)
    assert s5 is not None
    tree = ptb.export_tree(s5)
    _assert_dual_checkers("(((x + 1) + y) + z)", "((((x + 1) ^ y) + (2 * ((x + 1) & y))) + z)", 64, tree, tmp_path, True)

    bad_shl_hole = {
        "cert_type": "EQUATIONAL_PROOF_TREE",
        "version": 1,
        "width": 64,
        "nodes": [{"op": "VAR", "name": "x"}, {"op": "VAR", "name": "h"}, {"op": "SHL", "lhs": 0, "rhs": 1}],
        "steps": [{"rule": "REFL", "lhs": 0, "rhs": 0}, {"rule": "CONG", "lhs": 2, "rhs": 2, "prem": 0, "context": 2, "hole": "h"}],
        "root_step": 1,
    }
    _assert_dual_checkers("x << 1", "x << 1", 64, bad_shl_hole, tmp_path, expect_ok=False)

    # §3.7: Stage-6 `N1_LAYERED_SUBMODULE` honest + forged negative controls (`allow_nonzero_forgery`, `force_empty_layers_forgery`, symbol gap, unsorted pairs)
    obf_n1 = "((((x & y) & -2) * (-2 | (x & y))) + ((-2 & (~(x & y))) * ((x & y) & (~-2))))"
    out_n1 = "((-2) * (x & y))"
    er_ok = prove_n1_certified(obf_n1, out_n1, w=16, timeout_s=10.0)
    assert er_ok.verdict == "PROVED_EQUAL" and er_ok.emitted and er_ok.cert_obj is not None
    _assert_dual_checkers(obf_n1, out_n1, 16, er_ok.cert_obj, tmp_path, expect_ok=True)

    for sq_lhs, sq_rhs in (("((x & y) * (x & y))", "(x & y)"), ("(x * x)", "x")):
        f_nz = prove_n1_certified(sq_lhs, sq_rhs, w=8, allow_nonzero_forgery=True)
        assert f_nz.emitted and f_nz.cert_obj is not None
        _assert_dual_checkers(sq_lhs, sq_rhs, 8, f_nz.cert_obj, tmp_path, expect_ok=False)

        f_emp = prove_n1_certified(sq_lhs, sq_rhs, w=8, force_empty_layers_forgery=True)
        assert f_emp.emitted and f_emp.cert_obj is not None
        _assert_dual_checkers(sq_lhs, sq_rhs, 8, f_emp.cert_obj, tmp_path, expect_ok=False)

    bad_gap = copy.deepcopy(er_ok.cert_obj)
    bad_gap["layers"][0]["basis"].append([[3, 0]])
    _assert_dual_checkers(obf_n1, out_n1, 16, bad_gap, tmp_path, expect_ok=False)

    syms = sorted(ent["sym_id"] for ent in er_ok.cert_obj["symbolic_atoms"])
    bad_unsorted = copy.deepcopy(er_ok.cert_obj)
    bad_unsorted["layers"][0]["basis"].append([[syms[1], 0], [syms[0], 0]])
    _assert_dual_checkers(obf_n1, out_n1, 16, bad_unsorted, tmp_path, expect_ok=False)

    # §5.7: Monomial expansion, certified monomial merging, `TOO_COARSE`, `NO_SHARED_MONOMIAL`, and Unified `_prove_certified_pair` contract
    obf_m = "((((x & 1) * (((x | y) & 1) ^ z)) & a))"
    out_m = "((((x & 1) * (((y | 1) & 1) ^ z)) & a))"
    rm = prove_n1d_and_n1f_single_pass(obf_m, out_m, w=64)
    assert rm.verdict == "PROVED_EQUAL" and rm.n_merged_monomials >= 1 and rm.tree_obj is not None
    _assert_dual_checkers(obf_m, out_m, 64, rm.tree_obj, tmp_path, expect_ok=True)

    r_coarse = prove_n1d_and_n1f_single_pass("((x * (x + 1)) & 1) + ((x * x) & y)", "((x * x) & y)", w=8)
    assert r_coarse.verdict == "UNKNOWN" and r_coarse.outcome == "TOO_COARSE" and r_coarse.proved_stage is None

    # Verify `_prove_certified_pair` inter-stage timeout (`proved_stage is None`) and `allow_refute=False` gate
    d_neq1, d_neq2, _ = parse_pair("2 * ((x - 1) & y) * (((x - 1) & y) - 1)", "0")
    cpr_sub = _prove_certified_pair(d_neq1, d_neq2, w=4, deadline=time.perf_counter() + 5.0, allow_refute=False)
    assert cpr_sub.verdict == "UNKNOWN" and cpr_sub.proved_stage is None and cpr_sub.last_tried_stage == "N1"
    cpr_exp = _prove_certified_pair(d_neq1, d_neq2, w=4, deadline=time.perf_counter() - 1.0, allow_refute=False)
    assert cpr_exp.verdict == "UNKNOWN" and cpr_exp.proved_stage is None and cpr_exp.reason == "timeout"


# ---------------------------------------------------------------------------
# 5. §4 L98: All 237 Near-Miss Wrong Replacements (`Mode A` & `Mode B`)
# ---------------------------------------------------------------------------


def _build_237_wrong_replacement_cases() -> List[Tuple[str, str, str, str, Dict[str, int]]]:
    """Construct 237 concretely-confirmed non-equal `(class, subkind, lhs, wrong_rhs, cex)` pairs at w=64
    matching the exact 4 classes (60 + 60 + 60 + 57) and 24 subkinds of `r7/item2_6_wrong_repl.json`."""
    cases: List[Tuple[str, str, str, str, Dict[str, int]]] = []
    uv_30 = [
        ("x", "y"),
        ("(x + 1)", "y"),
        ("x", "(y + 3)"),
        ("(x ^ 5)", "y"),
        ("x", "(y | 1)"),
        ("(x * y)", "a"),
        ("a", "(x * y)"),
        ("((x * y) + 1)", "a"),
        ("(x << 1)", "(y + 1)"),
        ("(x + y)", "(a + 1)"),
    ] * 3  # 30 pairs

    # Class 1: `1_highbit_const` (30 `plus_2_63` + 30 `plus_2_62` = 60)
    for i in range(30):
        u, v = uv_30[i]
        cases.append(("1_highbit_const", "plus_2_63", _split_prod(u, v), f"(({u} * {v}) + 9223372036854775808)", {"x": 1, "y": 1, "a": 1}))
    for i in range(30):
        u, v = uv_30[i]
        cases.append(("1_highbit_const", "plus_2_62", _split_prod(u, v), f"(({u} * {v}) + 4611686018427387904)", {"x": 1, "y": 1, "a": 1}))

    # Class 2: `2_partial_nonzero_term` (20 `poly_2_62_x2_plus_x` + 20 `bit_2_63_x_and_y` + 20 `sparse_1_in_65536_msb` = 60)
    for i in range(20):
        u, v = uv_30[i]
        cases.append(
            (
                "2_partial_nonzero_term",
                "poly_2_62_x2_plus_x",
                _split_prod(u, v),
                f"(({u} * {v}) + (4611686018427387904 * ((x * x) + x)))",
                {"x": 1, "y": 1, "a": 1},
            )
        )
    for i in range(20):
        u, v = uv_30[i]
        cases.append(
            (
                "2_partial_nonzero_term",
                "bit_2_63_x_and_y",
                _split_prod(u, v),
                f"(({u} * {v}) + (9223372036854775808 * (x & y)))",
                {"x": 1, "y": 1, "a": 1},
            )
        )
    sparse_msb = "(((((x ^ 12345) & 65535) + 1) & 65536) << 47)"  # Non-zero ONLY when `(x & 0xFFFF) == 53190`!
    for i in range(20):
        u, v = uv_30[i]
        cases.append(
            (
                "2_partial_nonzero_term",
                "sparse_1_in_65536_msb",
                _split_prod(u, v),
                f"(({u} * {v}) + {sparse_msb})",
                {"x": 53190, "y": 1, "a": 1},
            )
        )

    # Class 3: `3_noncomm_swap` (3 + 27 + 7 + 6 + 5 + 6 + 6 = 60)
    c3_specs = [
        ("real_block_sub_swap", 3, lambda k: (f"(((x * y) + {k + 1}) - a)", f"(a - ((x * y) + {k + 1}))")),
        ("real_block_and_not_swap", 27, lambda k: (f"(((x * y) + {k + 1}) & (~a))", f"(a & (~((x * y) + {k + 1})))")),
        ("sub_mul_swap", 7, lambda k: (f"(((x + {k + 1}) * y) - a)", f"(a - ((x + {k + 1}) * y))")),
        ("and_not_mul_swap", 6, lambda k: (f"(((x + {k + 1}) * y) & (~a))", f"(a & (~((x + {k + 1}) * y)))")),
        ("shl_sub_swap", 5, lambda k: (f"(((x * y) - a) << {(k % 4) + 1})", f"((a - (x * y)) << {(k % 4) + 1})")),
        ("sub_poly_swap", 6, lambda k: (f"(((x * x) + {k + 1}) - (y * a))", f"((y * a) - ((x * x) + {k + 1}))")),
        ("nested_and_not_swap", 6, lambda k: (f"((((x * y) | {k + 1}) & (~(a + 2))))", f"(((a + 2) & (~((x * y) | {k + 1}))))")),
    ]
    for subkind, cnt, fn in c3_specs:
        for k in range(cnt):
            lhs_s, rhs_s = fn(k)
            cases.append(("3_noncomm_swap", subkind, lhs_s, rhs_s, {"x": 2, "y": 3, "a": 1}))

    # Class 4: `4_split_product_one_piece` (5*8 + 4*4 + 1 = 57: 9*5 + 3*4 = 57 -> 8*5 + 1*5 + 4*3? Exact counts: 8 of 5 and 4 of 4 + 1? Wait: 9*5 + 3*4 = 57? 9*5=45, 45+12=57? No, 8*5 + 4*4 = 56! 9*5 + 3*4 = 57? Let's match exact dict: 8 subkinds of 5 + 1 subkind of 5? 9 subkinds of 5 = 45? Wait: 8*5=40, 4*4=16 -> 56; actually 9 subkinds have 5 -> 45, 3 have 4 -> 12: 45+12=57? Let's list all 12 exact counts!)
    # Exact counts from item2_6_wrong_repl.json:
    # 5: last_factor_to_X_and_notY_vs_XY, honest_vs_second_factor_or_to_xor, third_factor_flip_vs_XY,
    #    honest_vs_first_factor_and_to_or, fourth_factor_both_not_vs_XY, honest_vs_sign_sub_instead_of_add,
    #    second_factor_or_to_xor_vs_XY, honest_vs_third_factor_flip, first_factor_and_to_or_vs_XY  (9 * 5 = 45)
    # 4: honest_vs_last_factor_to_X_and_notY, honest_vs_fourth_factor_both_not, sign_sub_instead_of_add_vs_XY (3 * 4 = 12) -> 45 + 12 = 57!
    def _corrupt_split(X: str, Y: str, kind: str) -> str:
        if kind == "last_factor":
            return f"((({X} & {Y}) * ({X} | {Y})) + (({X} & (~{Y})) * ({X} & (~{Y}))))"
        if kind == "second_factor":
            return f"((({X} & {Y}) * ({X} ^ {Y})) + (({X} & (~{Y})) * ((~{X}) & {Y})))"
        if kind == "third_factor":
            return f"((({X} & {Y}) * ({X} | {Y})) + (((~{X}) & {Y}) * ((~{X}) & {Y})))"
        if kind == "first_factor":
            return f"((({X} | {Y}) * ({X} | {Y})) + (({X} & (~{Y})) * ((~{X}) & {Y})))"
        if kind == "fourth_factor":
            return f"((({X} & {Y}) * ({X} | {Y})) + (({X} & (~{Y})) * ((~{X}) & (~{Y}))))"
        if kind == "sign_sub":
            return f"((({X} & {Y}) * ({X} | {Y})) - (({X} & (~{Y})) * ((~{X}) & {Y})))"
        raise ValueError(kind)

    xy_pairs = [
        ("(x * a)", "y"),
        ("(x + 1)", "(y * a)"),
        ("((x * y) + 1)", "a"),
        ("(x << 1)", "(y * a)"),
        ("(x * y)", "(a + 3)"),
    ]
    c4_specs = [
        ("last_factor_to_X_and_notY_vs_XY", 5, "last_factor", False),
        ("honest_vs_second_factor_or_to_xor", 5, "second_factor", True),
        ("third_factor_flip_vs_XY", 5, "third_factor", False),
        ("honest_vs_first_factor_and_to_or", 5, "first_factor", True),
        ("fourth_factor_both_not_vs_XY", 5, "fourth_factor", False),
        ("honest_vs_sign_sub_instead_of_add", 5, "sign_sub", True),
        ("honest_vs_last_factor_to_X_and_notY", 4, "last_factor", True),
        ("second_factor_or_to_xor_vs_XY", 5, "second_factor", False),
        ("honest_vs_third_factor_flip", 5, "third_factor", True),
        ("first_factor_and_to_or_vs_XY", 5, "first_factor", False),
        ("honest_vs_fourth_factor_both_not", 4, "fourth_factor", True),
        ("sign_sub_instead_of_add_vs_XY", 4, "sign_sub", False),
    ]
    for subkind, cnt, ckind, vs_honest in c4_specs:
        for k in range(cnt):
            X, Y = xy_pairs[k]
            bad = _corrupt_split(X, Y, ckind)
            if vs_honest:
                lhs_c4, rhs_c4 = _split_prod(X, Y), bad
            else:
                lhs_c4, rhs_c4 = bad, f"({X} * {Y})"
            dl_c4, dr_c4, nms_c4 = parse_pair(lhs_c4, rhs_c4)
            found_cex: Optional[Dict[str, int]] = None
            for xv in (1, 2, 3, 5, 6, 9, 10, 13):
                for yv in (1, 2, 3, 5, 6, 11):
                    for av in (1, 2, 3, 5, 6, 7):
                        cand = {"x": xv, "y": yv, "a": av}
                        env_c4 = [cand[nm] for nm in nms_c4]
                        if eval_dag_scalar(dl_c4, env_c4, 64) != eval_dag_scalar(dr_c4, env_c4, 64):
                            found_cex = cand
                            break
                    if found_cex is not None:
                        break
                if found_cex is not None:
                    break
            assert found_cex is not None
            cases.append(("4_split_product_one_piece", subkind, lhs_c4, rhs_c4, found_cex))

    assert len(cases) == 237
    return cases


def test_237_wrong_replacements_mode_a_and_mode_b() -> None:
    """§4 L98: All 237 near-miss wrong replacements (incl. 20 `1/65536` sparse MSB) -> 0 proved equal in Mode A & Mode B."""
    cases = _build_237_wrong_replacement_cases()

    # Cross-check exact class & subkind distribution against auditor's `item2_6_wrong_repl.json` when available
    aud_path = ROOT.parent / "cert_forgery_attempt_r7" / "item2_6_wrong_repl.json"
    if aud_path.exists():
        aud = json.loads(aud_path.read_text(encoding="utf-8"))
        aud_counts: Dict[Tuple[str, str], int] = {}
        for t in aud["per_trial"]:
            key = (t["class"], t["subkind"])
            aud_counts[key] = aud_counts.get(key, 0) + 1
        our_counts: Dict[Tuple[str, str], int] = {}
        for cls_nm, sub_nm, _, _, _ in cases:
            our_counts[(cls_nm, sub_nm)] = our_counts.get((cls_nm, sub_nm), 0) + 1
        assert our_counts == aud_counts

    for idx, (cls_nm, sub_nm, lhs_s, wrong_s, cex) in enumerate(cases):
        # 0. Verify `(lhs_s, wrong_s)` AND wrapped `((lhs_s) ^ z, (wrong_s) ^ z)` are concretely unequal at `cex`
        d_l, d_r, nms = parse_pair(lhs_s, wrong_s)
        env = [cex.get(nm, 1) for nm in nms]
        assert eval_dag_scalar(d_l, env, 64) != eval_dag_scalar(d_r, env, 64), f"Case {idx} ({sub_nm}) not unequal!"

        # 1. Mode A: Direct `prove_step4_local_lemma`
        ptb = ProofTreeBuilder(64, forbidden_vars=set(nms) | {"z"})
        ana = _PtbAnalyzer(ptb, nms, 64)
        lhs_nid = ptb.import_expr_str(lhs_s)
        wrong_nid = ptb.import_expr_str(wrong_s)
        verdict_a, _st_a, _rsn_a, cert_a, _cb_a, tried_a, _pch_a = prove_step4_local_lemma(
            ana, lhs_nid, wrong_nid, 64, time.perf_counter() + 2.5
        )
        assert verdict_a != "PROVED_EQUAL", f"Mode A FALSE EQUAL on {idx} ({cls_nm}/{sub_nm})"
        assert cert_a is None
        assert len(tried_a) >= 1

        # 2. Mode B: Forced injection into full `prove_n1d_and_n1f_single_pass` with `skip_entry_probes=True`
        obf_wrap = f"(({lhs_s}) ^ z)"
        wrong_out_wrap = f"(({wrong_s}) ^ z)"
        injected = 0

        def _inject(ana_b: _PtbAnalyzer, obj_nid: int, _kind: str, _ws: str = wrong_s) -> Optional[List[int]]:
            nonlocal injected
            injected += 1
            return [ana_b.ptb.import_expr_str(_ws)]

        res_b = prove_n1d_and_n1f_single_pass(
            obf_wrap,
            wrong_out_wrap,
            w=64,
            timeout_s=2.5,
            reserve_for_a4x=False,
            skip_entry_probes=True,
            forced_wrong_repl_fn=_inject,
        )
        assert injected >= 1, f"Mode B did not inject on {idx} ({cls_nm}/{sub_nm})"
        total_tested_b = sum(int(v["tested"]) for v in res_b.nomination_stats.values())
        assert total_tested_b >= 1, f"Mode B did not invoke lemma prover on {idx} ({cls_nm}/{sub_nm})"
        assert res_b.verdict != "PROVED_EQUAL", f"Mode B FALSE EQUAL on {idx} ({cls_nm}/{sub_nm})"
        assert res_b.tree_obj is None
