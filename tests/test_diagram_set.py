"""The inputs and the word dictionary are bound at replay time."""
from copy import deepcopy
import json
from pathlib import Path
import shutil
import subprocess
import sys

import pytest

from experiments.programs.audit_barrel import example
from experiments.programs.audit_diagram import challenge, explicit, verify_claim
from experiments.programs.diagram_sets import affine, diagram
from experiments.programs.typed import lean_body
from tools.verify_diagram_set import upper_bound, verify, generators
from tools.verify_domain import verify as check_domain

ROOT = Path(__file__).resolve().parents[1]


def replay(kind, cases):
    tool = str(ROOT/"tools"/("verify_"+kind))
    data = "".join(line+"\n" for line, _ in cases)
    expected = ["VERIFIED" if ok else "REJECTED" for _, ok in cases]
    for cmd in ([[sys.executable, "-B", "-O", tool+".py"]]+
                ([["node", tool+".mjs"]] if shutil.which("node") else [])):
        p = subprocess.run(cmd, input=data, text=True, capture_output=True, timeout=60, check=True)
        assert p.stdout.splitlines() == expected


@pytest.mark.parametrize("op", ["add", "lshr", "ashr", "shl", "fshl", "smax", "sext", "trunc"])
def test_small_traces(op):
    p = example(2, op, ["exact"] if op == "lshr" else [])
    truth = explicit(p)
    stats = {}
    c = diagram(p, stats)
    assert verify_claim(truth, p, c, stats) > 0 and verify(p, c)
    replay("diagram_set", list(challenge(p, c)))


def test_must_keep_nonunit_point_and_verify_coverage():
    p = dict(widths=[4], ops=[["and", 4, ["%a0", "3"], [], 0]], ret=[4, "%t0"])
    s = dict(bound=upper_bound(p))
    shortcut = affine(p, s)
    assert s["bound"] == 10 and (s["rank"], s["k"]) == (2, 3)
    assert verify(p, shortcut)
    full = diagram(p, {})
    assert verify(p, full)
    assert generators([[2, 4], [0, 6]], 4)[1] == 6
    replay("diagram_set", [*challenge(p, shortcut), *challenge(p, full)])


def test_two_counts_not_tied_together():
    p = dict(widths=[2, 2, 2], ops=[["lshr", 2, ["%a0", "%a1"], [], 0],
                                     ["ashr", 2, ["%a0", "%a2"], [], 0]], ret=[2, "%t0"])
    stats = {}
    c = diagram(p, stats)
    assert verify_claim(explicit(p), p, c, stats) > 0
    q = deepcopy(p)
    q["ops"][1][2][1] = "%a1"
    bad = deepcopy(c)
    bad["points"][0][2] = "2"
    assert not verify(p, bad)
    replay("diagram_set", [(json.dumps(dict(program=p, certificate=c)), True),
                           (json.dumps(dict(program=p, certificate=bad)), False)])
    assert len(explicit(q)) > len(explicit(p))


def test_direct_count_requirement_and_target_overshift():
    p = example(5, "lshr")
    order = [[i, j] for i in (1, 0) for j in range(5)]
    proof = dict(split=3, site=0, order=order)
    same = dict(left=p, right=p, proof=proof)
    t = deepcopy(p)
    t["ops"][0][2][1] = "5"
    masked = dict(widths=[5, 5], ops=[["and", 5, ["%a1", "3"], [], 0],
                                    ["lshr", 5, ["%a0", "%t0"], [], 0]], ret=[5, "%t1"])
    bad_alias = dict(left=masked, right=masked, proof=dict(proof, site=1))
    changed = deepcopy(p)
    changed["ops"][0][0] = "ashr"
    tests = [(same, True), (dict(same, right=t), False), (dict(same, left=t), False),
             (dict(same, right=changed), False), (bad_alias, False),
             (dict(same, left=masked), False), (dict(same, proof=dict(proof, site=False)), False)]
    for q, ok in tests:
        assert check_domain(**q) == ok
    replay("domain", [(json.dumps(q), ok) for q, ok in tests])


def test_zero_extension_and_malformed_site():
    p = dict(widths=[9, 6], ops=[["zext", 6, ["%a1"], [], 9],
                                 ["lshr", 9, ["%a0", "%t0"], [], 0]], ret=[9, "%t1"])
    o = [[i, b] for i in [1, 0] for b in range(p["widths"][i])]
    c = dict(site=1, split=4, order=o)
    a = deepcopy(p)
    a["ops"][0][0] = "sext"
    cases = [(p, c, True), (a, c, False), (p, dict(c, site=0), False)]
    replay("domain", [(json.dumps(dict(left=z, right=z, proof=m)), ok) for z, m, ok in cases])


@pytest.mark.parametrize("op", ["smin", "smax", "umin", "umax"])
def test_lean_minmax_predicate_and_selected_operand(op):
    p = dict(inputs=[8, 8], ops=[(op, 8, [("x", 0, 8), ("x", 1, 8)], [])],
             result=("v", 0, 8))
    statements, result, conditions = lean_body(p, "r")
    arms = "x1 else x0" if op.endswith("max") else "x0 else x1"
    assert result == "r0" and conditions == []
    assert statements[0].endswith("if BitVec."+op[0]+"lt x0 x1 then "+arms)
