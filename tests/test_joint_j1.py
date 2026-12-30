"""Comprehensive single-process unit tests for DIRECTIVE_04 J1 joint certified verifier."""

from __future__ import annotations

import ast
import copy
import json
import random
import subprocess
import sys
from pathlib import Path
from typing import Any, Dict, List

import pytest

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))

from src.cert_verify.verify_cert import verify_certificate
from tools.verify_cert_standalone import verify_cert_or_tree
from src.eval_ref import eval_dag_scalar, exhaustive_check_small_width
from src.ir import ExprDAG
from src.joint.a6_cert import prove_a6_certified
from src.joint.dispatcher import prove_joint_pair
from src.joint.n1_fallback import prove_n1_fallback
from src.joint.n1d_local import simplify_dag_n1d
from src.joint.rule1 import prove_rule1_atom_simp, prove_rule1_syntactic
from src.joint.rule2 import prove_rule2_certified
from src.parser import parse_pair


# ---------------------------------------------------------------------------
# 1. Strict Zero-Prover-Import Isolation Audit on src/cert_verify/
# ---------------------------------------------------------------------------


def test_cert_verify_zero_prover_imports() -> None:
    """DIRECTIVE_04 §3.2: Independent certificate verifiers MUST NOT import any prover module."""
    cv_dir = ROOT / "src" / "cert_verify"
    py_files = sorted(cv_dir.glob("*.py"))
    assert len(py_files) >= 5
    forbidden_prefixes = (
        "src.joint",
        "src.automata",
        "src.ir",
        "src.parser",
        "src.eval_ref",
        "src.a4x_wrapper",
        "src.bdd_prover",
        "src.smt",
        "src.slow_ref",
        "explore",
        "scripts",
        "numpy",
    )
    for pf in py_files:
        tree = ast.parse(pf.read_text(encoding="utf-8"), filename=str(pf))
        for node in ast.walk(tree):
            if isinstance(node, ast.Import):
                for alias in node.names:
                    for bad in forbidden_prefixes:
                        assert not alias.name.startswith(bad), f"{pf.name} imports forbidden {alias.name}"
            elif isinstance(node, ast.ImportFrom):
                mod = node.module or ""
                for bad in forbidden_prefixes:
                    assert not mod.startswith(bad), f"{pf.name} imports from forbidden {mod}"


# ---------------------------------------------------------------------------
# 2. All 6 Formalization Fixes (DIRECTIVE_04 §3.3)
# ---------------------------------------------------------------------------


def test_negative_const_shift_returns_unknown() -> None:
    """§3.3 item 1: Negative constant shift MUST return UNKNOWN across every prover stage."""
    cases = [
        ("x << -1", "0"),
        ("x << (1 - 3)", "0"),
        ("(x * y) + (x << -2)", "x * y"),
    ]
    for e1, e2 in cases:
        d1, d2, _ = parse_pair(e1, e2)
        assert prove_a6_certified(d1, d2, w=64).verdict == "UNKNOWN"
        assert prove_rule1_syntactic(d1, d2, w=64).verdict == "UNKNOWN"
        assert prove_rule1_atom_simp(d1, d2, w=64).verdict == "UNKNOWN"
        assert prove_rule2_certified(d1, d2, w=64).verdict in ("UNKNOWN", "NOT_PURE_POLY")
        assert prove_n1_fallback(d1, d2, w=64).verdict == "UNKNOWN"
        rj = prove_joint_pair(e1, e2, w=64)
        assert rj.verdict == "UNKNOWN" and rj.reason == "negative_shift"


def test_rule2_direct_tilde_and_power_and_exact_cex() -> None:
    """§3.3 items 2, 4, 5: Rule 2 lowers ~u=-u-1 inline on DAG, handles **, arbitrary w, and exact CEX."""
    eq_cases = [
        ("~x + x + 1", "0", 64),
        ("2 * (~x) * (~x - 1) * (~x - 2) * (~x - 3)", "0", 4),
        ("4 * x * (x - 1) * y * (y - 1)", "0", 4),
        ("x**2 - x", "(~x)**2 + 3*(~x) + 2", 64),
        ("(x << 2) * (x - 1) * (x - 2) * (x - 3)", "0", 5),
        ("2 * (x - 1)**2 * x * (x - 2) * (x - 3) * (x - 4) * (x - 5) * (x - 6) * (x - 7)", "0", 8),
    ]
    for e1, e2, w in eq_cases:
        d1, d2, _ = parse_pair(e1, e2)
        r = prove_rule2_certified(d1, d2, w=w, emit_cert=True)
        assert r.verdict == "PROVED_EQUAL", f"Failed on {e1} == {e2} (w={w}): {r}"
        assert r.cert_obj is not None
        vr = verify_certificate(e1, e2, w, r.cert_obj)
        assert vr.ok, f"Rule 2 cert rejected on {e1} == {e2} (w={w}): {vr.error}"

    neq_cases = [
        ("x * (x - 1) * (x - 2) * (x - 3) * y * (y - 1)", "0", 5),  # BUG-09 regression!
        ("~x", "x", 64),
        ("x**3 - x", "0", 8),
        ("4 * x * (x - 1)", "0", 4),
    ]
    for e1, e2, w in neq_cases:
        d1, d2, names = parse_pair(e1, e2)
        r = prove_rule2_certified(d1, d2, w=w)
        assert r.verdict == "REFUTED" and r.counterexample is not None
        env = [r.counterexample[nm] for nm in names]
        assert eval_dag_scalar(d1, env, w) != eval_dag_scalar(d2, env, w)


def test_n1d_temp_var_collision_avoidance_and_dag_memoization_and_width() -> None:
    """§3.3 items 3, 4, 5, 6: N1d avoids colliding with __j1_n1d_u0__, handles **, arbitrary w, and shared DAG."""
    # 1. Input literally contains __j1_n1d_u0__ AND stateful arithmetic inside bitwise mul identity!
    e1 = "(((-4 & (__j1_n1d_u0__ + y)) * (-4 | (__j1_n1d_u0__ + y)) + (-4 & ~(__j1_n1d_u0__ + y)) * (~(-4) & (__j1_n1d_u0__ + y))) & z)"
    e2 = "((-4 * (__j1_n1d_u0__ + y)) & z)"
    for w in (8, 16, 64):
        rj = prove_joint_pair(e1, e2, w=w)
        assert rj.verdict == "PROVED_EQUAL", f"Failed N1d collision test at w={w}: {rj}"
        assert rj.stage in ("N1D_REFL", "N1D_A6") and rj.cert_type == "EQUATIONAL_PROOF_TREE"
        assert rj.cert_obj is not None and verify_cert_or_tree(e1, e2, w, rj.cert_obj).ok

    # 2. Width-parametric ** inside N1d
    ep1 = "((x & y) * (x | y) + (x & ~y) * (~x & y)) + (z**2 - z**2)"
    ep2 = "x * y"
    rj_p = prove_joint_pair(ep1, ep2, w=16)
    assert rj_p.verdict == "PROVED_EQUAL"

    # 3. Exponentially shared DAG: 20 levels of sharing over a mul-outside-bitwise subtree inside AND
    dag = ExprDAG(["x", "y", "z"])
    vx, vy, vz = dag.var(0), dag.var(1), dag.var(2)
    c4 = dag.const(4)
    # (4 & x) * (4 | x) + (4 & ~x) * (~4 & x) == 4 * x
    t1 = dag.binary("MUL", dag.binary("AND", c4, vx), dag.binary("OR", c4, vx))
    t2 = dag.binary("MUL", dag.binary("AND", c4, dag.unary("NOT", vx)), dag.binary("AND", dag.unary("NOT", c4), vx))
    mul_sub = dag.binary("ADD", t1, t2)
    cur = dag.binary("AND", mul_sub, vy)
    for _ in range(18):
        cur = dag.binary("ADD", cur, cur)  # 2^18 tree paths if not DAG-memoized!
    dag.root = dag.binary("XOR", cur, vz)
    sr = simplify_dag_n1d(dag, w=32, timeout_s=3.0)
    assert sr.replacements_made == 1  # Simplified ONCE despite 2^18 tree occurrences!
    assert sr.subtrees_attempted == 1
    assert sr.probe_failures == 0


# ---------------------------------------------------------------------------
# 3. Exact 5-Branch Dispatch Order (§3.1) & All 3 Certified Verifiers (§3.2)
# ---------------------------------------------------------------------------


def test_dispatcher_all_branches_and_certs() -> None:
    # Branch 1: IN -> A6 (certified: covers stateless, carry-det, FACTOR2_SHL, FACTOR2_SHL_ADDK, FACTOR2_ZERO, large outer coeff)
    in_cases = [
        ("(x ^ y) + 2*(x & y)", "x + y", 64),
        ("((x + y) & z) + ((x + y) | z)", "x + y + z", 64),
        ("((2 * x + 2 * y) & z) + ((2 * x + 2 * y) | z)", "2 * x + 2 * y + z", 16),  # FACTOR2_SHL
        ("((4 * x + 1) & y) ^ ((4 * x + 1) & y)", "0", 16),  # FACTOR2_SHL_ADDK + bitwise-to-zero
        ("((2 * (x & 0xFF) - 2 * x) & y)", "0", 8),  # FACTOR2_ZERO: truncated x&0xFF == x on eff_w=7!
        ("0x9E3779B97F4A7C15 * (x ^ y) + (2 * 0x9E3779B97F4A7C15) * (x & y)", "0x9E3779B97F4A7C15 * (x + y)", 64),
        ("(x - y) & 0xFF", "((x & 0xFF) - (y & 0xFF)) & 0xFF", 64),
        ("((x & x) + (y | 0))", "x + y", 32),  # duplicate canonical BitMachine across VAR and BITWISE!
    ]
    for e1, e2, w in in_cases:
        rj = prove_joint_pair(e1, e2, w=w, emit_cert=True)
        assert rj.verdict == "PROVED_EQUAL" and rj.stage == "A6", f"A6 failed on {e1} == {e2} (w={w}): {rj}"
        assert rj.cert_type == "A6_CARRY_AUTOMATON_POTENTIAL" and rj.cert_obj is not None
        vr = verify_certificate(e1, e2, w, rj.cert_obj)
        assert vr.ok, f"A6 cert rejected on {e1} == {e2} (w={w}): {vr.error}"

    # Branch 2a: OUT mul-outside -> Rule 1 Syntactic (certified)
    r1s_cases = [
        ("(x & y) * (x | y) + (x & ~y) * (~x & y)", "x * y", 64),
        ("((x + y) & z) * (x ^ y) + ((x + y) & z) * (2 * (x & y))", "((x + y) & z) * (x + y)", 32),  # opaque atom!
    ]
    for e1, e2, w in r1s_cases:
        rj = prove_joint_pair(e1, e2, w=w, emit_cert=True)
        assert rj.verdict == "PROVED_EQUAL" and rj.stage == "RULE1_SYNTACTIC", f"Got {rj}"
        assert rj.cert_type == "RULE1_SYNTACTIC_MINTERM_POLY" and rj.cert_obj is not None
        vr = verify_certificate(e1, e2, w, rj.cert_obj)
        assert vr.ok, f"Rule 1 syntactic cert rejected: {vr.error}"

    # Branch 2b: OUT mul-outside -> Rule 1 Atom-Simp (certified with embedded A6 sub-DAG proofs!)
    # ((x + 1) & y) vs ((1 + x) & y) multiplied by non-constant z: syntactically distinct, same BitMachine!
    e_r1a_1 = "(((x + 1) & y) * z) + (((x ^ y) + 2*(x & y)) & y) * z"
    e_r1a_2 = "(((1 + x) & y) * z) + ((x + y) & y) * z"
    rj_r1a = prove_joint_pair(e_r1a_1, e_r1a_2, w=16, emit_cert=True)
    assert rj_r1a.verdict == "PROVED_EQUAL" and rj_r1a.stage == "RULE1_ATOM_SIMP", f"Got {rj_r1a}"
    assert rj_r1a.cert_type == "RULE1_ATOM_SIMP_MINTERM_POLY" and rj_r1a.cert_obj is not None
    vr_r1a = verify_certificate(e_r1a_1, e_r1a_2, 16, rj_r1a.cert_obj)
    assert vr_r1a.ok, f"Rule 1 atom-simp cert rejected: {vr_r1a.error}"

    # Branch 2c: OUT mul-outside -> Rule 2 Falling Factorial (certified)
    e_r2_1 = "4 * x * (x - 1) * y * (y - 1) + x * y"
    e_r2_2 = "y * x"
    rj_r2 = prove_joint_pair(e_r2_1, e_r2_2, w=4, emit_cert=True)
    assert rj_r2.verdict == "PROVED_EQUAL" and rj_r2.stage == "RULE2_FF", f"Got {rj_r2}"
    assert rj_r2.cert_type == "RULE2_FALLING_FACTORIAL" and rj_r2.cert_obj is not None
    vr_r2 = verify_certificate(e_r2_1, e_r2_2, 4, rj_r2.cert_obj)
    assert vr_r2.ok, f"Rule 2 cert rejected: {vr_r2.error}"

    # Branch 2d: OUT mul-outside -> N1 fallback (Tier 4: carry atom + product, not caught by Rule 1 or Rule 2)
    # 8 * u * (u - 1) == 0 (mod 16) since u*(u-1) is always even, while formally nonzero in carry atom u!
    e_n1_1 = "8 * ((x - 1) & y) * (((x - 1) & y) - 1)"
    e_n1_2 = "0"
    rj_n1 = prove_joint_pair(e_n1_1, e_n1_2, w=4, emit_cert=True)
    assert rj_n1.verdict == "PROVED_EQUAL" and rj_n1.stage == "N1", f"Got {rj_n1}"
    assert rj_n1.cert_type == "N1_LAYERED_SUBMODULE" and rj_n1.cert_obj is not None
    assert verify_cert_or_tree(e_n1_1, e_n1_2, 4, rj_n1.cert_obj).ok

    # Non-zero Tier 4 at w=4: 2 * u * (u - 1) != 0 (mod 16) -> N1 MUST return REFUTED with confirmed CEX!
    e_n1_bad = "2 * ((x - 1) & y) * (((x - 1) & y) - 1)"
    rj_n1_bad = prove_joint_pair(e_n1_bad, "0", w=4)
    assert rj_n1_bad.verdict == "REFUTED" and rj_n1_bad.stage == "N1" and rj_n1_bad.counterexample is not None
    dn1, dn2, nms = parse_pair(e_n1_bad, "0")
    assert eval_dag_scalar(dn1, [rj_n1_bad.counterexample[nm] for nm in nms], 4) != 0

    # Branch 3: OUT mul-inside -> N1d -> EQUATIONAL_PROOF_TREE
    e_n1d_1 = "(((5 & x) * (5 | x) + (5 & ~x) * (~5 & x)) & y)"
    e_n1d_2 = "(5 * x) & y"
    rj_n1d = prove_joint_pair(e_n1d_1, e_n1d_2, w=16, emit_cert=True)
    assert rj_n1d.verdict == "PROVED_EQUAL" and rj_n1d.stage in ("N1D_REFL", "N1D_A6"), f"Got {rj_n1d}"
    assert rj_n1d.cert_type == "EQUATIONAL_PROOF_TREE" and rj_n1d.cert_obj is not None
    assert verify_cert_or_tree(e_n1d_1, e_n1d_2, 16, rj_n1d.cert_obj).ok

    # Branch 5: S-tag -> A4x ONLY
    rj_s = prove_joint_pair("(x >> 2) + y", "y + (x >> 2)", w=64)
    assert rj_s.route == "S_ONLY_A4X" and rj_s.verdict == "PROVED_EQUAL" and rj_s.stage == "A4X"
    assert rj_s.cert_type is not None and rj_s.cert_type.startswith("A4X_")
    # And on w != 64, S-tag goes to A4x which safely returns UNKNOWN (never falsely proves!)
    rj_s8 = prove_joint_pair("(x >> 2) + y", "y + (x >> 2)", w=8)
    assert rj_s8.route == "S_ONLY_A4X" and rj_s8.verdict == "UNKNOWN"


# ---------------------------------------------------------------------------
# 4. Exhaustive Certificate Tamper Rejection (§3.2)
# ---------------------------------------------------------------------------


def _tamper_variants_a6(cert: Dict[str, Any]) -> List[Dict[str, Any]]:
    tampers: List[Dict[str, Any]] = []
    # 1. Wrong width
    c = copy.deepcopy(cert); c["width"] += 1; tampers.append(c)
    # 2. Wrong cert_type
    c = copy.deepcopy(cert); c["cert_type"] = "FAKE"; tampers.append(c)
    # 3. Corrupt DAG constant / op
    c = copy.deepcopy(cert); c["dag1"]["nodes"][0]["op"] = "SUB"; tampers.append(c)
    # 4. Flip output bit in an atom
    c = copy.deepcopy(cert); c["atoms"][0]["outs"][0][0] ^= 1; tampers.append(c)
    # 5. Corrupt a potential entry U[0][0]
    c = copy.deepcopy(cert); c["potential"]["U"][0][0] ^= 1; tampers.append(c)
    # 6. Corrupt a higher-layer potential entry
    c = copy.deepcopy(cert); c["potential"]["U"][-1][0] ^= 1; tampers.append(c)
    # 7. Corrupt diff_weighted.K
    c = copy.deepcopy(cert); c["diff_weighted"]["K"] = (c["diff_weighted"]["K"] + 1) & ((1 << c["width"]) - 1); tampers.append(c)
    # 8. Drop a derivation
    c = copy.deepcopy(cert); c["derivations"].pop(); tampers.append(c)
    # 9. Corrupt bisimulation state_map in first BITWISE or CARRY_DET derivation
    for idx, d in enumerate(cert["derivations"]):
        if d["kind"] in ("BITWISE", "CARRY_DET"):
            c = copy.deepcopy(cert)
            c["derivations"][idx]["state_map"][0][0][-1] = 999
            tampers.append(c)
            c2 = copy.deepcopy(cert)
            c2["derivations"][idx]["state_map"][0] = []
            tampers.append(c2)
            break
    # 10. Drop a node_proof
    c = copy.deepcopy(cert); k0 = next(iter(c["node_proofs_1"])); del c["node_proofs_1"][k0]; tampers.append(c)
    return tampers


def test_tamper_rejection_all_three_cert_families() -> None:
    """DIRECTIVE_04 §3.2: Every tampered certificate across A6, Rule 1 (both), Rule 2 MUST be rejected."""
    # A6 (stateful carry-det)
    e1_a6, e2_a6, w_a6 = "((x + y) & z) + ((x + y) | z)", "x + y + z", 16
    r_a6 = prove_joint_pair(e1_a6, e2_a6, w=w_a6, emit_cert=True)
    assert r_a6.cert_obj is not None and verify_certificate(e1_a6, e2_a6, w_a6, r_a6.cert_obj).ok
    # Tampered expressions with valid cert
    assert not verify_certificate(f"({e1_a6}) + 1", e2_a6, w_a6, r_a6.cert_obj).ok
    assert not verify_certificate(e1_a6, f"({e2_a6}) ^ 1", w_a6, r_a6.cert_obj).ok
    for tc in _tamper_variants_a6(r_a6.cert_obj):
        assert not verify_certificate(e1_a6, e2_a6, w_a6, tc).ok

    # Rule 1 syntactic
    e1_r1s = "((x + y) & z) * (x ^ y) + ((x + y) & z) * (2 * (x & y))"
    e2_r1s = "((x + y) & z) * (x + y)"
    r_r1s = prove_joint_pair(e1_r1s, e2_r1s, w=16, emit_cert=True)
    assert r_r1s.cert_obj is not None and verify_certificate(e1_r1s, e2_r1s, 16, r_r1s.cert_obj).ok
    r1s_tampers = []
    c = copy.deepcopy(r_r1s.cert_obj); c["expanded_poly"] = [[[], 1]]; r1s_tampers.append(c)
    c = copy.deepcopy(r_r1s.cert_obj); c["minterm_basis"][0]["formula"] = "(x & x)"; r1s_tampers.append(c)
    c = copy.deepcopy(r_r1s.cert_obj); c["minterm_basis"].pop(); r1s_tampers.append(c)
    c = copy.deepcopy(r_r1s.cert_obj); c["opaque_atoms"][0]["expr"] = "(x & y)"; r1s_tampers.append(c)
    c = copy.deepcopy(r_r1s.cert_obj); c["atom_expansions"][0]["poly"][0][1] ^= 1; r1s_tampers.append(c)
    for tc in r1s_tampers:
        assert not verify_certificate(e1_r1s, e2_r1s, 16, tc).ok
    assert not verify_certificate(f"({e1_r1s}) + 2", e2_r1s, 16, r_r1s.cert_obj).ok

    # Rule 1 atom-simp
    e1_r1a = "(((x + 1) & y) * z) + (((x ^ y) + 2*(x & y)) & y) * z"
    e2_r1a = "(((1 + x) & y) * z) + ((x + y) & y) * z"
    r_r1a = prove_joint_pair(e1_r1a, e2_r1a, w=16, emit_cert=True)
    assert r_r1a.cert_obj is not None and verify_certificate(e1_r1a, e2_r1a, 16, r_r1a.cert_obj).ok
    r1a_tampers = []
    c = copy.deepcopy(r_r1a.cert_obj); c["atoms"][0]["outs"][0][0] ^= 1; r1a_tampers.append(c)
    c = copy.deepcopy(r_r1a.cert_obj); c["simplified_subtrees"][0]["result_atom_id"] += 99; r1a_tampers.append(c)
    c = copy.deepcopy(r_r1a.cert_obj); c["simplified_subtrees"][0]["expr"] = "(x & y)"; r1a_tampers.append(c)
    c = copy.deepcopy(r_r1a.cert_obj); c["symbolic_atoms"][0]["sym_id"] += 1; r1a_tampers.append(c)
    c = copy.deepcopy(r_r1a.cert_obj); c["derivations"].pop(); r1a_tampers.append(c)
    for tc in r1a_tampers:
        assert not verify_certificate(e1_r1a, e2_r1a, 16, tc).ok

    # Rule 2 falling factorial
    e1_r2, e2_r2, w_r2 = "4 * x * (x - 1) * y * (y - 1)", "0", 4
    r_r2 = prove_joint_pair(e1_r2, e2_r2, w=w_r2, emit_cert=True)
    assert r_r2.cert_obj is not None and verify_certificate(e1_r2, e2_r2, w_r2, r_r2.cert_obj).ok
    r2_tampers = []
    c = copy.deepcopy(r_r2.cert_obj); c["monomial_poly"][0]["coeff"] ^= 1; r2_tampers.append(c)
    c = copy.deepcopy(r_r2.cert_obj); c["ff_terms"][0]["coeff"] ^= 1; r2_tampers.append(c)
    c = copy.deepcopy(r_r2.cert_obj); c["ff_terms"][0]["v2_coeff"] += 1; r2_tampers.append(c)
    c = copy.deepcopy(r_r2.cert_obj); c["ff_terms"][0]["v2_facts"][0] += 1; r2_tampers.append(c)
    c = copy.deepcopy(r_r2.cert_obj); c["ff_terms"][0]["v2_sum"] += 1; r2_tampers.append(c)
    c = copy.deepcopy(r_r2.cert_obj); c["ff_terms"].pop(); r2_tampers.append(c)
    c = copy.deepcopy(r_r2.cert_obj); c["width"] = 5; r2_tampers.append(c)
    for tc in r2_tampers:
        assert not verify_certificate(e1_r2, e2_r2, w_r2, tc).ok
    assert not verify_certificate("2 * x * (x - 1) * y * (y - 1)", "0", 4, r_r2.cert_obj).ok


# ---------------------------------------------------------------------------
# 5. Mini Small-Width Exhaustive Soundness Smoke & CLI Roundtrip (§3.6)
# ---------------------------------------------------------------------------


def test_small_width_exhaustive_mini_smoke() -> None:
    rng = random.Random(20261202)
    vs = ["x", "y"]
    w = 4
    mask = (1 << w) - 1
    templates = [
        lambda a, b: f"({a} ^ {b}) + 2*({a} & {b})",
        lambda a, b: f"({a} & {b}) * ({a} | {b}) + ({a} & ~{b}) * (~{a} & {b})",
        lambda a, b: f"8 * {a} * ({a} - 1) + ({a} * {b})",
        lambda a, b: f"(({a} + {b}) & {a}) + (({a} + {b}) | {a})",
        lambda a, b: f"((3 & {a}) * (3 | {a}) + (3 & ~{a}) * (~3 & {a})) & {b}",
    ]
    targets = ["x + y", "x * y", "x * y", "2*x + y", "(3 * x) & y"]
    for idx, (fn, tgt) in enumerate(zip(templates, targets)):
        e1 = fn("x", "y")
        # Both true identity and mutated non-identity
        for mut in (e1, f"({e1}) + {1 + (idx % 3)}"):
            d1, d2, names = parse_pair(mut, tgt)
            truth_eq, _ = exhaustive_check_small_width(d1, d2, w)
            rj = prove_joint_pair(mut, tgt, w=w, emit_cert=True)
            if rj.verdict == "PROVED_EQUAL":
                assert truth_eq, f"SOUNDNESS BUG at w={w}: {mut} vs {tgt}"
                if rj.cert_obj is not None:
                    vr = verify_cert_or_tree(mut, tgt, w, rj.cert_obj)
                    assert vr.ok, f"Cert verification failed: {vr.error}"
            elif rj.verdict == "REFUTED":
                assert not truth_eq and rj.counterexample is not None
                env = [rj.counterexample[nm] for nm in names]
                assert eval_dag_scalar(d1, env, w) != eval_dag_scalar(d2, env, w)


def test_joint_cli_jsonl_and_cert_files(tmp_path: Path) -> None:
    cdir = tmp_path / "certs"
    reqs = [
        {"qid": "q_a6", "obf": "(x ^ y) + 2*(x & y)", "out": "x + y", "width": 64},
        {"qid": "q_r1", "obf": "(x & y)*(x | y) + (x & ~y)*(~x & y)", "out": "x * y", "width": 64},
        {"qid": "q_r2", "obf": "4*x*(x-1)*y*(y-1)", "out": "0", "width": 4},
        {"qid": "q_ref", "obf": "(2*x) & x", "out": "0", "width": 16},
        {"qid": "q_negsh", "obf": "x << -1", "out": "0", "width": 64},
        {"qid": "q_bad", "obf": "x +", "out": "x", "width": 64},
    ]
    proc = subprocess.run(
        [
            sys.executable,
            str(ROOT / "scripts" / "joint_cli.py"),
            "--cert-dir",
            str(cdir),
            "--verify-certs",
        ],
        input="\n".join(json.dumps(r) for r in reqs) + "\n",
        text=True,
        capture_output=True,
        check=True,
    )
    out = [json.loads(ln) for ln in proc.stdout.strip().splitlines()]
    assert len(out) == len(reqs)
    assert out[0]["verdict"] == "PROVED_EQUAL" and out[0]["stage"] == "A6"
    assert out[0]["cert_type"] == "A6_CARRY_AUTOMATON_POTENTIAL" and Path(out[0]["cert_path"]).exists()
    assert out[1]["verdict"] == "PROVED_EQUAL" and out[1]["stage"] == "RULE1_SYNTACTIC"
    assert out[1]["cert_type"] == "RULE1_SYNTACTIC_MINTERM_POLY" and Path(out[1]["cert_path"]).exists()
    assert out[2]["verdict"] == "PROVED_EQUAL" and out[2]["stage"] == "RULE2_FF"
    assert out[2]["cert_type"] == "RULE2_FALLING_FACTORIAL" and Path(out[2]["cert_path"]).exists()
    assert out[3]["verdict"] == "REFUTED" and "counterexample" in out[3]
    assert out[4]["verdict"] == "UNKNOWN" and out[4]["reason"] == "negative_shift"
    assert out[5]["verdict"] == "UNKNOWN" and out[5]["stage"] == "PARSE_ERROR"

    # Also test standalone CLI verifier on persisted A6 certificate file!
    vproc = subprocess.run(
        [
            sys.executable,
            "-m",
            "src.cert_verify.verify_cert",
            "--obf",
            reqs[0]["obf"],
            "--out",
            reqs[0]["out"],
            "--width",
            "64",
            "--cert",
            out[0]["cert_path"],
        ],
        cwd=ROOT,
        text=True,
        capture_output=True,
        check=True,
    )
    assert json.loads(vproc.stdout)["ok"] is True


def test_real_dev_sample_all_stages_and_certs() -> None:
    """Single-process real 64-bit dev smoke across A6, Rule 1, Rule 2, N1, N1d, and S-tag A4x."""
    if not (ROOT / "data" / "third_party" / "splits.jsonl").exists():
        pytest.skip("Full upstream datasets not fetched in clean RC export")
    from scripts.run_s1_dev_audit import _load_dev_rows_with_exprs

    dev_rows = _load_dev_rows_with_exprs()
    by_key = {(r["dataset_id"], r["row_idx"]): r for r in dev_rows}
    # Pick representative dev-only rows across all stages:
    # - IN hard (A6), OUT syntactic/atom-simp (Rule 1), OUT pure poly (Rule 2),
    # - OUT Tier 4 (gamba__mba_flatten#1945 -> N1), OUT mul-in-bw (samba -> N1d)
    target_ds = [
        ("mba_obfuscator__ground.linear.nonpoly", None),
        ("gamba__mba_flatten", 1945),
        ("mba_obfuscator__ground.linear.poly", None),
        ("simplifier__univariate64", None),
        ("simplifier__multivariate64", None),
        ("samba__results_gamba", None),
    ]
    picked = []
    for ds, ridx in target_ds:
        if ridx is not None and (ds, ridx) in by_key:
            picked.append(by_key[(ds, ridx)])
        else:
            for r in dev_rows:
                if r["dataset_id"] == ds:
                    picked.append(r)
                    break

    stages_seen = set()
    certs_verified = 0
    for r in picked:
        rj = prove_joint_pair(r["obf"], r["gt"], w=64, timeout_s=5.0, emit_cert=True)
        assert rj.verdict == "PROVED_EQUAL", f"Real dev row {r['dataset_id']}#{r['row_idx']} got {rj}"
        stages_seen.add(rj.stage)
        if rj.cert_obj is not None:
            vr = verify_cert_or_tree(r["obf"], r["gt"], 64, rj.cert_obj)
            assert vr.ok, f"Real dev cert rejected on {r['dataset_id']}#{r['row_idx']}: {vr.error}"
            certs_verified += 1
    assert certs_verified >= 4, f"Expected >=4 verified real dev certs, got {certs_verified} ({stages_seen})"
    assert "A6" in stages_seen and "RULE2_FF" in stages_seen and "N1" in stages_seen


# ---------------------------------------------------------------------------
# 6. DIRECTIVE_04A Audit Fixes & Hardening Regression Tests
# ---------------------------------------------------------------------------


def test_joint_zero_explore_imports() -> None:
    """DIRECTIVE_04A §2.1: Frozen production code (src/joint/ & scripts/joint_cli.py) MUST NOT import explore/."""
    targets = sorted((ROOT / "src" / "joint").glob("*.py")) + [ROOT / "scripts" / "joint_cli.py"]
    assert len(targets) >= 9
    for pf in targets:
        tree = ast.parse(pf.read_text(encoding="utf-8"), filename=str(pf))
        for node in ast.walk(tree):
            if isinstance(node, ast.Import):
                for alias in node.names:
                    assert not alias.name.startswith("explore"), f"{pf.name} imports explore: {alias.name}"
            elif isinstance(node, ast.ImportFrom):
                mod = node.module or ""
                assert not mod.startswith("explore"), f"{pf.name} imports from explore: {mod}"


def test_howell_migrated_submodule_and_invariants() -> None:
    """DIRECTIVE_04A §2.1: Migrated src.joint.howell.HowellSubmodule matches brute-force BFS spans & invariants."""
    from collections import deque
    import numpy as np
    from src.joint.howell import HowellSubmodule, howell_form

    def bfs_span(rows: np.ndarray, w: int) -> set[tuple[int, ...]]:
        mod = 1 << w
        d = rows.shape[1]
        zero = (0,) * d
        gens = [tuple(int(x) % mod for x in rows[i]) for i in range(rows.shape[0])]
        seen = {zero}
        q = deque([zero])
        while q:
            cur = q.popleft()
            for g in gens:
                nxt = tuple((cur[j] + g[j]) % mod for j in range(d))
                if nxt not in seen:
                    seen.add(nxt)
                    q.append(nxt)
        return seen

    rng = random.Random(20261202)
    cases = [
        (4, [[2, 1]]),
        (4, [[2, 1], [0, 8]]),
        (4, [[4, 2, 1], [2, 3, 0]]),
        (3, [[2, 2, 1], [4, 0, 2], [6, 2, 3]]),
        (2, [[2, 1], [1, 2]]),
    ]
    for w, d in ((2, 3), (3, 3), (4, 2), (4, 3)):
        mod = 1 << w
        for _ in range(15):
            nr = rng.randint(1, d + 1)
            mat = [[rng.randrange(mod) for _ in range(d)] for _ in range(nr)]
            cases.append((w, mat))

    for w, mat in cases:
        A = np.array(mat, dtype=np.uint64)
        H = howell_form(A, w)
        assert bfs_span(A, w) == bfs_span(H, w)
        # Canonical invariance under row permutation
        perm = list(range(A.shape[0]))
        rng.shuffle(perm)
        assert np.array_equal(H, howell_form(A[perm], w))
        # Check Howell closure invariant on every pivot row with e > 0
        mod = 1 << w
        prev_col = -1
        for r in range(H.shape[0]):
            nz = np.flatnonzero(H[r])
            assert nz.size > 0
            col = int(nz[0])
            assert col > prev_col
            prev_col = col
            pval = int(H[r, col])
            assert pval > 0 and (pval & (pval - 1)) == 0 and pval < mod
            e = pval.bit_length() - 1
            if e > 0:
                ann = (H[r] << np.uint64(w - e)) & np.uint64(mod - 1)
                below = HowellSubmodule(H.shape[1], w)
                for r2 in range(r + 1, H.shape[0]):
                    below.insert(H[r2])
                assert below.contains(ann)


def test_rule1_neg_const_canonicalization_and_dedup() -> None:
    """DIRECTIVE_04A §1.2: Prover and verifier normalize NEG(CONST(v)) -> CONST(-v) identically & dedup by canonical key."""
    # 1. Raw expressions containing (-1), -(1), and -(-1) in the same pair
    e1_s = "(((x + (-1)) & y) * (x ^ y) + ((x + -(1)) & y) * (2 * (x & y)))"
    e2_s = "(((x + (-1)) & y) * (x + y))"
    r_s = prove_joint_pair(e1_s, e2_s, w=16, emit_cert=True)
    assert r_s.verdict == "PROVED_EQUAL" and r_s.stage == "RULE1_SYNTACTIC" and r_s.cert_obj is not None
    vr_s = verify_certificate(e1_s, e2_s, 16, r_s.cert_obj)
    assert vr_s.ok, f"Rule 1 syntactic rejected (-1)/-(1) pair: {vr_s.error}"

    # 2. Programmatically constructed ExprDAG containing BOTH CONST(-1) and NEG(CONST(1))!
    #    (Before fix: to_infix produced different strings '((x + -1) & y)' vs '((x + (-1)) & y)' and
    #    _canonical_ast_key produced different tuples, causing verify_rule1 to reject honest certs as duplicate AST!)
    d1 = ExprDAG(["x", "y", "z"])
    vx, vy, vz = d1.var(0), d1.var(1), d1.var(2)
    bw_const_m1 = d1.binary("AND", d1.binary("ADD", vx, d1.const(-1)), vy)
    bw_neg_1 = d1.binary("AND", d1.binary("ADD", vx, d1.unary("NEG", d1.const(1))), vy)
    # Also include a non-equivalent-form carry-equivalent pair so atom-simp triggers cleanly:
    # (bw_const_m1 * z) + (bw_neg_1 * z) == 2 * (bw_const_m1 * z)
    d1.root = d1.binary("ADD", d1.binary("MUL", bw_const_m1, vz), d1.binary("MUL", bw_neg_1, vz))
    assert bw_const_m1 != bw_neg_1
    assert d1.to_infix(bw_const_m1) != d1.to_infix(bw_neg_1)

    d2 = ExprDAG(["x", "y", "z"])
    vx2, vy2, vz2 = d2.var(0), d2.var(1), d2.var(2)
    bw2 = d2.binary("AND", d2.binary("ADD", vx2, d2.const(-1)), vy2)
    d2.root = d2.binary("MUL", d2.const(2), d2.binary("MUL", bw2, vz2))

    # Syntactic Rule 1 directly on DAG with both CONST(-1) and NEG(CONST(1))
    rs = prove_rule1_syntactic(d1, d2, w=16, emit_cert=True)
    assert rs.verdict == "PROVED_EQUAL" and rs.cert_obj is not None
    assert len(rs.cert_obj["opaque_atoms"]) == 1, f"Expected 1 deduplicated opaque atom, got {rs.cert_obj['opaque_atoms']}"
    vrs = verify_certificate(d1.to_infix(), d2.to_infix(), 16, rs.cert_obj)
    assert vrs.ok, f"Rule 1 syntactic cert rejected on CONST(-1) + NEG(CONST(1)) DAG: {vrs.error}"

    # Atom-simp Rule 1 directly on DAG with both CONST(-1) and NEG(CONST(1)) (plus carry-simp term)
    ra = prove_rule1_atom_simp(d1, d2, w=16, emit_cert=True)
    assert ra.verdict == "PROVED_EQUAL" and ra.cert_obj is not None
    assert len(ra.cert_obj["simplified_subtrees"]) == 1, (
        f"Expected 1 deduplicated simplified_subtree, got {len(ra.cert_obj['simplified_subtrees'])}"
    )
    vra = verify_certificate(d1.to_infix(), d2.to_infix(), 16, ra.cert_obj)
    assert vra.ok, f"Rule 1 atom-simp cert rejected on CONST(-1) + NEG(CONST(1)) DAG: {vra.error}"


def test_rule1_deep_expression_iterative_no_recursion_error() -> None:
    """DIRECTIVE_04A §1.3: Deep expressions (> Python recursion limit) must not trigger RecursionError in Rule 1."""
    from src.joint.rule1 import _canonical_ast_key

    depth = sys.getrecursionlimit() + 500
    # Build a deeply nested opaque bitwise subtree: ((...((x + 1) + 1)... + 1) & y)
    # Using left-nested ADD chain of length `depth`
    inner = "x" + (" + 1" * depth)
    # Left-associative '+' produces a left spine of depth `depth`!
    e1 = f"(({inner}) & y) * (x ^ y) + (({inner}) & y) * (2 * (x & y))"
    e2 = f"(({inner}) & y) * (x + y)"

    d1, d2, _ = parse_pair(e1, e2)
    cache: Dict[int, int] = {}
    _ = _canonical_ast_key(d1, d1.root, cache)

    rs = prove_rule1_syntactic(d1, d2, w=16, emit_cert=True)
    assert rs.verdict == "PROVED_EQUAL" and rs.cert_obj is not None
    vr = verify_certificate(e1, e2, 16, rs.cert_obj)
    assert vr.ok, f"Deep Rule 1 syntactic cert rejected: {vr.error}"

    # Also test deep Rule 1 atom-simp (with embedded A6 sub-DAG match at depth > recursion limit!)
    e1_a = f"(({inner}) & y) * z + (({inner}) & y) * z"
    e2_a = f"2 * (({inner}) & y) * z"
    da1, da2, _ = parse_pair(e1_a, e2_a)
    ra = prove_rule1_atom_simp(da1, da2, w=8, emit_cert=True)
    assert ra.verdict == "PROVED_EQUAL" and ra.cert_obj is not None
    vra = verify_certificate(e1_a, e2_a, 8, ra.cert_obj)
    assert vra.ok, f"Deep Rule 1 atom-simp cert rejected: {vra.error}"


def test_n1_migrated_small_width_against_exhaustive_ref() -> None:
    """DIRECTIVE_04A §2.1: N1 with migrated src.joint.howell matches small-width exhaustive truth 100%."""
    # All 10 hand-crafted functionally-zero-but-formally-nonzero families across w in {4, 5, 6} (30 total)
    for w in (4, 5, 6):
        p1, p2, p3 = 1 << (w - 1), 1 << (w - 2), 1 << (w - 3)
        zero_exprs = [
            f"{p1} * (x & y) * (x & ~y)",
            f"{p1} * x * (x - 1)",
            f"{p3} * x * (x - 1) * (x - 2) * (x - 3)",
            f"{p2} * (x * x - x) * (y * y - y)",
            f"{p3} * (x * x - x) * (y * y - y) * (z * z - z)",
            f"{p2} * ((x ^ y) - (x + y)) * ((x ^ y) - (x + y))",
            "(x & y) * (x | y) + (x & ~y) * (~x & y) - x * y",
            f"{p1} * ((x + y) & z) * (((x + y) & z) - 1)",
            f"{p1} * ((3 * x) & y) * (((3 * x) & y) - 1)",
            f"{p1} * ((x - y) | z) * (((x - y) | z) - 1)",
        ]
        for ex in zero_exprs:
            d1, d2, names = parse_pair(ex, "0")
            truth_eq, _ = exhaustive_check_small_width(d1, d2, w)
            assert truth_eq is True
            r = prove_n1_fallback(d1, d2, w=w)
            assert r.verdict == "PROVED_EQUAL", f"Migrated N1 failed on zero expr (w={w}): {ex} -> {r}"

            # Mutated non-zero control: perturb coeff by +1 -> MUST NOT prove equal (and confirm CEX if REFUTED)
            ex_mut = f"({ex}) + {p2} * x * (x - 1)" if p2 != p1 else f"({ex}) + 1"
            dm1, dm2, mnames = parse_pair(ex_mut, "0")
            m_eq, _ = exhaustive_check_small_width(dm1, dm2, w)
            rm = prove_n1_fallback(dm1, dm2, w=w)
            if m_eq:
                assert rm.verdict != "REFUTED"
            else:
                assert rm.verdict == "REFUTED" and rm.counterexample is not None
                env = [rm.counterexample[nm] for nm in mnames]
                assert eval_dag_scalar(dm1, env, w) != eval_dag_scalar(dm2, env, w)


def test_s3_5_1_original_mutation_sha256_and_exact_row_match(tmp_path: Path) -> None:
    """DIRECTIVE_04A §1.1: Verify SHA-256 of all 3 original mutation files and exact row-by-row match."""
    from scripts.run_j1_eval import (
        N1B_MUT_JSONL,
        N1B_MUT_SUMMARY,
        N1D_MUT_JSONL,
        N1D_MUT_SUMMARY,
        S1G_MUT_JSONL,
        S1G_MUT_SUMMARY,
        _load_and_verify_n1b_6690,
        _load_and_verify_n1d_1260,
        _load_and_verify_s1g_5772,
        verify_file_sha256_against_summary,
    )
    from scripts.run_s1_dev_audit import _load_dev_rows_with_exprs

    if not S1G_MUT_JSONL.exists():
        pytest.skip("Original non-permissive mutation JSONLs omitted in clean RC export")
    # 1. All 3 real files match their committed summary SHA-256 digests
    verify_file_sha256_against_summary(S1G_MUT_JSONL, S1G_MUT_SUMMARY, "jsonl_sha256")
    verify_file_sha256_against_summary(N1B_MUT_JSONL, N1B_MUT_SUMMARY, "jsonl_sha256")
    verify_file_sha256_against_summary(N1D_MUT_JSONL, N1D_MUT_SUMMARY, "mut_jsonl_sha256")

    # 2. Tampered file triggers immediate SHA-256 mismatch error
    fake_jsonl = tmp_path / "tampered.jsonl"
    fake_jsonl.write_text('{"tampered": true}\n', encoding="utf-8")
    with pytest.raises(RuntimeError, match="SHA-256 MISMATCH"):
        verify_file_sha256_against_summary(fake_jsonl, N1D_MUT_SUMMARY, "mut_jsonl_sha256")

    # 3. Exact row-by-row witness / y_mut / y_gt / mut_kind match on real rows from all 3 original files
    dev_by_key = {(r["dataset_id"], int(r["row_idx"])): r for r in _load_dev_rows_with_exprs()}
    s1g_items, s1g_meta = _load_and_verify_s1g_5772(dev_by_key, max_source_rows=20)
    n1b_items, n1b_meta = _load_and_verify_n1b_6690(dev_by_key, max_source_groups=5)
    n1d_items, n1d_meta = _load_and_verify_n1d_1260(dev_by_key, max_source_groups=5)
    assert len(s1g_items) >= 15 and s1g_meta["exact_row_match"] is True
    assert len(n1b_items) == 25 and n1b_meta["exact_row_match"] is True
    assert len(n1d_items) == 25 and n1d_meta["exact_row_match"] is True


def test_semantic_tamper_controls_all_three_classes() -> None:
    """DIRECTIVE_04A §2.2: All 3 semantic tamper classes MUST be rejected 100% by independent verifiers:
      1. Cross-expression binding (genuine cert vs 1-const-modified expression pair)
      2. In-range valid state ID swaps (state_map_valid_swap & nexts_valid_swap with zero OOB IDs)
      3. Paired compensating edit (K + 1 and U[0][0] - 1 keeping endpoint sum == 0 mod 2^w)
    """
    from scripts.run_j1_eval import (
        mutate_const_for_binding_tamper,
        tamper_in_range_state_swaps,
        tamper_paired_const_and_u00,
        tamper_paired_const_and_u00_consistent_dag,
    )

    rng = random.Random(20261204)

    # Collect genuine certs across all 4 certified cert_types (with multi-state carry automata for A6 & R1-atom-simp!)
    cases = [
        ("((x + y) & z) + ((x + y) | z)", "x + y + z", 16, "A6_CARRY_AUTOMATON_POTENTIAL"),
        ("((x + 3) & z) + ((x + 3) | z)", "x + 3 + z", 16, "A6_CARRY_AUTOMATON_POTENTIAL"),
        ("((x + y) & z) * (x ^ y) + ((x + y) & z) * (2 * (x & y))", "((x + y) & z) * (x + y)", 16, "RULE1_SYNTACTIC_MINTERM_POLY"),
        ("(((x + 1) & y) * z) + (((x ^ y) + 2*(x & y)) & y) * z", "(((1 + x) & y) * z) + ((x + y) & y) * z", 16, "RULE1_ATOM_SIMP_MINTERM_POLY"),
        ("4 * x * (x - 1) * y * (y - 1)", "0", 4, "RULE2_FALLING_FACTORIAL"),
    ]

    saw_smap_swap = 0
    saw_nexts_swap = 0
    saw_paired_direct = 0
    saw_paired_consistent = 0

    for obf, out_e, w, expected_ct in cases:
        rj = prove_joint_pair(obf, out_e, w=w, emit_cert=True)
        assert rj.verdict == "PROVED_EQUAL" and rj.cert_type == expected_ct and rj.cert_obj is not None
        cert = rj.cert_obj
        # Honest cert MUST pass (DIRECTIVE_04A §3)
        assert verify_certificate(obf, out_e, w, cert).ok

        # 1. Cross-expression binding (genuine cert vs 1-const-mutated obf & out)
        m_obf = mutate_const_for_binding_tamper(obf)
        m_out = mutate_const_for_binding_tamper(out_e)
        assert m_obf != obf and m_out != out_e
        assert not verify_certificate(m_obf, out_e, w, cert).ok
        assert not verify_certificate(obf, m_out, w, cert).ok

        # 2. In-range valid state ID swaps (strictly valid indices, zero OOB!)
        swaps = tamper_in_range_state_swaps(cert, rng)
        if expected_ct in ("A6_CARRY_AUTOMATON_POTENTIAL", "RULE1_ATOM_SIMP_MINTERM_POLY"):
            assert len(swaps) == 2, f"Expected both state_map & nexts valid swaps on {expected_ct}, got {[k for k, _ in swaps]}"
            for skind, tc in swaps:
                # Confirm every state ID in tc is strictly within legal range (no OOB 999999!)
                for a in tc["atoms"]:
                    for li, ln in enumerate(a["nexts"]):
                        n_nxt = len(a["outs"][li + 1])
                        for nt in ln:
                            assert all(0 <= tgt < n_nxt for tgt in nt)
                for d in tc["derivations"]:
                    if "state_map" in d:
                        a_outs = tc["atoms"][d["atom_id"]]["outs"]
                        for li, le in enumerate(d["state_map"]):
                            n_cur = len(a_outs[li])
                            assert all(0 <= ent[-1] < n_cur for ent in le)
                vr = verify_certificate(obf, out_e, w, tc)
                assert not vr.ok, f"Verifier ACCEPTED valid-range {skind} tamper on {expected_ct}!"
                if skind == "state_map_valid_swap":
                    saw_smap_swap += 1
                elif skind == "nexts_valid_swap":
                    saw_nexts_swap += 1

        # 3. Paired compensating edit: K += 1 & U[0][0] -= 1 (endpoint sum mod 2^w preserved!)
        pc = tamper_paired_const_and_u00(cert)
        if pc is not None:
            vr_p = verify_certificate(obf, out_e, w, pc)
            assert not vr_p.ok, "Verifier ACCEPTED direct paired K+1 / U[0][0]-1 tamper!"
            saw_paired_direct += 1

        p_dag = tamper_paired_const_and_u00_consistent_dag(obf, out_e, w, cert)
        if p_dag is not None:
            m_obf2, m_out2, tc2 = p_dag
            vr_pd = verify_certificate(m_obf2, m_out2, w, tc2)
            assert not vr_pd.ok, "Verifier ACCEPTED consistent-DAG paired K+1 / U[0][0]-1 tamper!"
            assert vr_pd.error is not None and "potential recurrence failed" in vr_pd.error, (
                f"Expected potential recurrence failure, got: {vr_pd.error}"
            )
            saw_paired_consistent += 1

    assert saw_smap_swap >= 3 and saw_nexts_swap >= 3
    assert saw_paired_direct >= 2 and saw_paired_consistent >= 2
