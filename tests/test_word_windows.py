"""Regression tests for precision reduction, evidence binding and overflow guards."""
from copy import deepcopy
from pathlib import Path
import json
import shutil
import subprocess
import sys

import pytest

from shiftcert.extended import prove
from shiftcert.prove import prove as base
from shiftcert.terms import parse
from tools.verify_words import verify, counterexample

X = "(((x*y)<<4)+(z&7)+8)>>8"
Y = "(((x*y)>>4)&16777215)"
ROOT = Path(__file__).resolve().parents[1]


def isolated(x=X, y=Y, w=32):
    return prove(x, y, w, fallback_only=True)["certificate"]


def test_residue_boundary():
    c = isolated()
    assert c["rule"] == "window" and len(c["links"]) == 24
    assert verify(X, Y, 32, c)
    e = X.replace("+8)", "+9)")
    assert counterexample(e, Y, 32, {"x": "15", "y": "1", "z": "7"})
    assert not verify(e, Y, 32, c | dict(left=e))
    assert prove(e, Y, 32, fallback_only=True)["status"] == "UNKNOWN"


def test_new_coverage():
    x = "((x*y+((z<<13)*x))>>5)&255"
    y = "((x*y)>>5)&255"
    assert base(x, y, 32)["status"] == "UNKNOWN"
    result = prove(x, y, 32)
    assert result["status"] == "PROVED" and result["certificate"]["rule"] == "window"
    assert verify(x, y, 32, result["certificate"])


def test_alias_checks():
    p = isolated()
    u, v = p["links"][0]
    for links in ([[u, v], [u, v]], [[u, True]], [[u, u]], [[u, v], [v, u]], [[-1, v]],
                  [[u, v+1]], [[v, u]], [[u, 123456789]], [], [*p["links"], [64, v]]):
        assert not verify(X, Y, 32, p | dict(links=links))
    for kwargs in (dict(extra=[]), dict(mode="guess"), dict(width=31), dict(rule="cover")):
        assert not verify(X, Y, 32, p | kwargs)
    assert not verify(Y, X, 32, p)
    x, y = "(x+y)>>1", "(y+x)>>1"
    c = isolated(x, y, 8)
    for z in ("(y-x)>>1", "(y*x)>>1", "(y+x)>>2"):
        assert not verify(x, z, 8, c | dict(right=z))


def test_guard():
    expr = "(((x&63)*(y&3))>>8)"
    p = isolated(expr, "0", 16)
    assert p["rule"] == "bound" and p["kind"] == "mul.nuw"
    assert verify(expr, "0", 16, p)
    for kwargs in (dict(a=0), dict(n=True), dict(kind="mul.nsw"), dict(n=7), dict(b=-1)):
        assert not verify(expr, "0", 16, p | kwargs)
    for s in ("(((x&127)*(y&3))>>8)", "(((x&63)+(y&3))>>8)"):
        assert not verify(s, "0", 16, p | dict(left=s))


@pytest.mark.parametrize("w", [1, 2, 4, 16, 32, 64])
def test_shifts_and_constants(w):
    mask = (1 << w)-1
    e = f"((x*{mask}+y)>>{w})"
    assert verify(e, "0", w, isolated(e, "0", w))
    e = f"((x**2)^{mask})"
    assert verify(e, "~(x*x)", w, isolated(e, "~(x*x)", w))
    with pytest.raises(ValueError):
        parse("x>>y", w)


def test_both_command_lines(tmp_path):
    exes = [[sys.executable, "-O", "tools/verify_words.py"]]
    if shutil.which("node"):
        exes.append(["node", "tools/verify_words.mjs"])
    path = tmp_path/"test.json"
    p = isolated()
    e = deepcopy(p)
    e["links"][0][1] += 1
    for cmd in exes:
        for value, code in ((p, 0), (e, 1)):
            path.write_text(json.dumps(value))
            r = subprocess.run([*cmd, "--width", "32", "--left", X, "--right", Y, "--cert", str(path)],
                               cwd=ROOT, capture_output=True)
            assert r.returncode == code
        d = dict(left=X, right=Y, width=32, certificate=p)
        queries = [d, d | {"assignment": {}}, d | {"certificate": e}]
        result = subprocess.run([*cmd, "--jsonl"], cwd=ROOT,
                                input="\n".join(map(json.dumps, queries))+"\n",
                                capture_output=True, text=True, check=True)
        assert result.stdout.splitlines() == ["VERIFIED", "REJECTED", "REJECTED"]
