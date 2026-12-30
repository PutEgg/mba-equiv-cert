"""After-D rules. The verifier must enforce every substituted equality."""
import json
from pathlib import Path
import shutil
import subprocess
import sys

import pytest

from experiments.programs.ir import Body, Inst
from experiments.programs.lower import lower
from shiftcert.terms import parse
from shiftcert.substitution import proposal
from tools.verify_residual import verify


def replay(tests):
    for a, b, c, ok in tests:
        assert verify(a, b, 8, c) == ok
    data = "".join(json.dumps(dict(left=a, right=b, width=8, certificate=c))+"\n"
                   for a, b, c, _ in tests)
    tools = Path(__file__).resolve().parents[1]/"tools"
    for cmd in ([[sys.executable, "-B", "-O", str(tools/"verify_residual.py")]]+
                ([["node", str(tools/"verify_residual.mjs")]] if shutil.which("node") else [])):
        result = subprocess.run(cmd, input=data, text=True, capture_output=True, timeout=60, check=True)
        assert result.stdout.splitlines() == ["VERIFIED" if ok else "REJECTED" for *_, ok in tests]


@pytest.mark.parametrize("flag", ["nsw", "nuw"])
def test_range(flag):
    ops = [("%t0", Inst("and", 8, ("%a0", "31"))), ("%t1", Inst("and", 8, ("%a1", "31"))),
           ("%t2", Inst("add", 8, ("%t0", "%t1"), (flag,)))]
    _, checks = lower(Body([("%a0", 8), ("%a1", 8)], ops, (8, "%t2")), 8)
    a = checks[0][1]
    c = proposal(a, "0", 8)
    assert c["rule"] == "range" and c["signed"] == (flag == "nsw")
    overflow = a.replace("31", "255")
    replay([(a, "0", c, True), (a, "0", dict(c, signed=not c["signed"]), False),
            (overflow, "0", dict(c, left=overflow), False), (a, "0", dict(c, n=7), False)])


def test_equal_occurrences_and_complements():
    a, b = "(x*y)+(y*x)", "2*(x*y)"
    u, v = parse("x*y", 8), parse("y*x", 8)
    c = proposal(a, b, 8, u, v)
    assert c["rule"] == "substitute"
    d = proposal("(x*y)^(~(x*y))", "255", 8, u, parse("~(x*y)", 8), True)
    assert d["flip"]
    replay([(a, b, c, True), (a, b, dict(c, match=None), False),
            (a, b, dict(c, flip=True), False), (a, "0", dict(c, right="0"), False),
            (d["left"], d["right"], d, True)])


def test_elimination():
    a = "((x*y)&1)"
    b = "((x&1)*(y&1))"
    c = proposal(a, b, 8)
    assert c["rule"] == "eliminate" and c["parity"]
    replay([(a, b, c, True), (a, "0", dict(c, right="0"), False),
            (a, b, dict(c, parity=1), False)])
