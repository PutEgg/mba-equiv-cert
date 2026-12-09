"""Core unit tests for parser, IR, evaluator, carry automata, slow_ref, BDD, A4x, and SMT."""

from __future__ import annotations

import ast
import random
import sys
from pathlib import Path

import numpy as np
import pytest

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))

from src.a4x_wrapper import prove_a4x
from src.automata import make_arm_config, prove_equiv
from src.bdd_prover import BDDConfig, prove_bdd
from src.eval_ref import eval_dag_batch64, eval_dag_scalar
from src.ir import classify_pair, compute_tags, has_outer_large_coeff
from src.parser import ParseError, parse_expr, parse_pair
from src.slow_ref import prove_equiv_slow_ref
from src.smt import prove_bitwuzla, prove_cvc5, prove_z3


def test_parser_precedence_matches_python_ast() -> None:
    exprs = [
        "-x**2 + 3*y",
        "~x & y ^ z | (x + y) << 2",
        "1 - 2 - 3 + 4 * 5",
        "+1*~x - -2*(x & ~y)",
        "0x9E3779B97F4A7C15 * (x ^ y) + 0xFF",
        "(x | y)**3 + x**0 + y**1",
        "((x + y) >> 3) & 0xFFFF",
    ]
    env_py = {"x": 17, "y": 42, "z": 123}
    for s in exprs:
        dag = parse_expr(s)
        env = [env_py[nm] for nm in dag.var_names]
        # Verify on 64-bit unsigned where no negative intermediate shifts occur
        v_dag = eval_dag_scalar(dag, env, 64)
        # Check Python AST parses identically (modulo unsigned masking at 64 bits for ops without >> on neg)
        if ">>" not in s:
            v_py = eval(s, {"__builtins__": {}}, env_py) & ((1 << 64) - 1)
            assert v_dag == v_py, f"Precedence mismatch on {s}: dag={v_dag}, py={v_py}"


def test_parser_rejects_malformed() -> None:
    for bad in ["", "x +", "(x + y", "x + y)", "x ** -1", "x @ y"]:
        with pytest.raises(ParseError):
            parse_expr(bad)


def test_classifier_in_out() -> None:
    for e1, e2, exp in [
        ("((x + y) & z) + 0x9E3779B97F4A7C15 * x", "(x << 3) + ~y - (-5 * z)", "IN"),
        ("(x * y) + z", "z + (y * x)", "OUT"),
        ("(x >> 2) + y", "y + (x >> 2)", "OUT"),
        ("(x << y) + 1", "1 + (x << y)", "OUT"),
        ("(x // 3) + y", "y", "OUT"),
        ("(-5) * x + (1 + 2) * y", "y * 3 - 5 * x", "IN"),
    ]:
        d1, d2, _ = parse_pair(e1, e2)
        cls, _ = classify_pair(d1, d2)
        assert cls == exp, f"{e1} vs {e2}: expected {exp}, got {cls}"


def test_carry_automata_vs_slow_ref_and_bdd() -> None:
    pairs = [
        ("((x + y) & z) + ((x + y) | z)", "x + y + z", "PROVED_EQUAL"),
        ("(x - y) & 0xFF", "((x & 0xFF) - (y & 0xFF)) & 0xFF", "PROVED_EQUAL"),
        ("((x ^ y) + 2*(x & y)) & z", "(x + y) & z", "PROVED_EQUAL"),
        ("(x + 1) & 1", "~x & 1", "PROVED_EQUAL"),
        ("(2*x) & x", "0", "REFUTED"),
        ("(x + y) ^ x", "y", "REFUTED"),
    ]
    for e1, e2, exp in pairs:
        d1, d2, _ = parse_pair(e1, e2)
        r6 = prove_equiv(d1, d2, make_arm_config("A6", w=64))
        rs, _ = prove_equiv_slow_ref(d1, d2, w=64)
        rb = prove_bdd(d1, d2, BDDConfig(w=64, bit_order="msb_desc", reordering=False))
        assert r6.verdict == exp
        assert rs == exp
        assert rb.verdict == exp


def test_abstraction_dedup_commutative_mul() -> None:
    d1, d2, _ = parse_pair("((x + y) * z) + ((z * ((x ^ y) + 2*(x & y))) ^ (z * (x + y)))", "z * (x + y)")
    r6 = prove_equiv(d1, d2, make_arm_config("A6", w=64))
    r4 = prove_equiv(d1, d2, make_arm_config("A4", w=64))
    assert r6.verdict == "PROVED_EQUAL"
    assert r4.verdict == "PROVED_EQUAL"


def test_a4x_forbids_smt_and_proves_linear() -> None:
    d1, d2, _ = parse_pair("(x ^ y) + 2*(x & y)", "x + y")
    rx = prove_a4x(d1, d2)
    assert rx.verdict == "PROVED_EQUAL"
    assert rx.cert_rule == "STRICT_2LAYER_LINEAR_MBA"


def test_smt_alt_configs_smoke() -> None:
    d1, d2, _ = parse_pair("(x ^ y) + 2*(x & y)", "x + y")
    for fn, cfgs in [
        (prove_bitwuzla, ["default", "no_abstraction", "abstraction_eager"]),
        (prove_z3, ["default", "intblast"]),
        (prove_cvc5, ["default", "intblast_iand", "intblast_bv"]),
    ]:
        for c in cfgs:
            r = fn(d1, d2, w=64, timeout_ms=3000, config=c)
            assert r.verdict == "PROVED_EQUAL", f"{fn.__name__}({c}) got {r}"
    # Verify intblast actually activates on 64-bit large-const MBA (default bit-blasting times out)
    dl1, dl2, _ = parse_pair(
        "11400714819323198485 * (x ^ y) + (2 * 11400714819323198485) * (x & y)",
        "11400714819323198485 * (x + y)",
    )
    assert prove_z3(dl1, dl2, w=64, timeout_ms=3000, config="intblast").verdict == "PROVED_EQUAL"
    assert prove_cvc5(dl1, dl2, w=64, timeout_ms=3000, config="intblast_iand").verdict == "PROVED_EQUAL"


def test_problem_tags_and_outer_large_coeff() -> None:
    for e1, e2, exp_tags, exp_lc in [
        ("(x ^ y) + 2*(x & y)", "x + y", [], False),
        ("((x + y) & z) + ((x + y) | z)", "x + y + z", ["N"], False),
        ("(x & 0xFF) + (x & ~0xFF)", "x", ["M"], False),
        ("(x & 0) + (x & -1)", "x", [], False),
        ("((2 * x) & y)", "0", ["M", "N"], False),
        ("x * y + (x >> 3)", "y * x", ["P", "S"], False),
        ("0x9E3779B97F4A7C15 * (x ^ y)", "0", [], True),
        ("x & 0x9E3779B97F4A7C15", "0", ["M"], False),
    ]:
        d1, d2, _ = parse_pair(e1, e2)
        assert compute_tags(d1, d2, w=64) == exp_tags, f"{e1} vs {e2}: got {compute_tags(d1, d2)}"
        assert has_outer_large_coeff(d1, d2, w=64) == exp_lc, f"{e1} vs {e2}: lc mismatch"


def test_prove_cli_jsonl_roundtrip() -> None:
    import json
    import subprocess

    lines = [
        json.dumps({"qid": "q_eq", "obf": "(x ^ y) + 2*(x & y)", "out": "x + y", "width": 64}),
        json.dumps({"qid": "q_ref", "obf": "(2*x) & x", "out": "0", "width": 16}),
        json.dumps({"qid": "q_unk", "obf": "(x & y)*(x | y) + (x & ~y)*(~x & y)", "out": "x * y", "width": 64}),
        json.dumps({"qid": "q_bad", "obf": "x +", "out": "x", "width": 64}),
    ]
    proc = subprocess.run(
        [sys.executable, str(ROOT / "scripts" / "prove_cli.py")],
        input="\n".join(lines) + "\n",
        text=True,
        capture_output=True,
        check=True,
    )
    out = [json.loads(ln) for ln in proc.stdout.strip().splitlines()]
    assert len(out) == 4
    assert out[0]["qid"] == "q_eq" and out[0]["verdict"] == "PROVED_EQUAL" and out[0]["reason"] is None
    assert out[1]["qid"] == "q_ref" and out[1]["verdict"] == "REFUTED" and "counterexample" in out[1]
    x_cex = out[1]["counterexample"]["x"]
    assert (((2 * x_cex) & x_cex) & 0xFFFF) != 0
    assert out[2]["qid"] == "q_unk" and out[2]["verdict"] == "UNKNOWN" and out[2]["reason"] == "abstract_conflict"
    assert out[3]["qid"] == "q_bad" and out[3]["verdict"] == "UNKNOWN" and out[3]["reason"].startswith("parse_error")
