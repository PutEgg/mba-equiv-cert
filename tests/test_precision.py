"""Unit and command-line checks for the two post-B proof methods."""
from pathlib import Path
import json
import shutil
import subprocess
import sys

import pytest

from shiftcert.precision import active, prove
from shiftcert.terms import parse
from tools.verify_precision import verify, counterexample

ROOT = Path(__file__).resolve().parents[1]


def candidate(x, y, n, **fields):
    return dict(format="word-precision-1", left=x, right=y, width=n, **fields)


def test_quotient_with_carry_and_wrapping():
    x, y = "(((a*b)+(t<<7))>>7)&255", "(((a*b)>>7)+t)&255"
    proof = prove(x, y, 32, fallback_only=True)["certificate"]
    assert proof["rule"] == "projection" and proof["precision"] == 8
    assert verify(x, y, 32, proof)
    for n in [1, 7, True, 33]:
        assert not verify(x, y, 32, proof | dict(precision=n))
    a, b = "((a*b)+(t<<7))>>7", "((a*b)>>7)+t"
    assert not verify(a, b, 32, proof | dict(left=a, right=b, precision=32))
    assert counterexample(a, b, 32, {"a": "0", "b": "1", "t": str(1 << 25)})


def test_precise_unsigned_lift():
    x = "(((x&15)*17)*((255-((y&15)*17))&65535))>>16"
    c = candidate(x, "0", 32, rule="projection", precision=32)
    assert verify(x, "0", 32, c)
    bad = x.replace("255-", "254-")
    assert counterexample(bad, "0", 32, {"x": "1", "y": "15"})
    assert not verify(bad, "0", 32, c | dict(left=bad))


def test_active_mask():
    a = "((x>>19)+(x>>20))&31"
    b = "((x>>19)+((x>>19)>>1))&31"
    chosen = active((parse(a, 32), parse(b, 32)), 32)
    assert chosen == {"x": 63 << 19}
    c = candidate(a, b, 32, rule="domain", active={"x": str(63 << 19)})
    assert verify(a, b, 32, c)
    for weak in ["0", str(31 << 19), str(2**32-1), str(1 << 34), True, 23]:
        assert not verify(a, b, 32, c | {"active": {"x": weak}})
    s = b.replace(">>1)", ">>2)")
    assert not verify(a, s, 32, c | {"right": s})


@pytest.mark.parametrize("w", [1, 2, 8, 16, 32, 64])
def test_saturating_shift(w):
    lhs = f"((x**2)>>{w})"
    c = candidate(lhs, "0", w, rule="domain", active={"x": "0"})
    assert verify(lhs, "0", w, c)
    assert verify(lhs, "0", w, candidate(lhs, "0", w, rule="projection", precision=w))


def test_power_literal_not_a_word():
    c = candidate("x**16", "x&1", 2, rule="domain", active={"x": "3"})
    assert verify(c["left"], c["right"], 2, c)
    assert not verify(c["left"], "1", 2, c | dict(right="1"))


def test_cli(tmp_path):
    x, y = "((x+(y<<4))>>4)&255", "((x>>4)+y)&255"
    d = candidate(x, y, 16, rule="projection", precision=8)
    path = tmp_path/"evidence.json"
    commands = [[sys.executable, "-B", "-O", "tools/verify_precision.py"]]
    if shutil.which("node"):
        commands.append(["node", "tools/verify_precision.mjs"])
    for command in commands:
        for v, rc in ((d, 0), (d | dict(precision=7), 1)):
            path.write_text(json.dumps(v))
            args = [*command, "--cert", str(path), "--width", "16", "--left", x, "--right", y]
            result = subprocess.run(args, cwd=ROOT, capture_output=True)
            assert result.returncode == rc
        lines = [candidate("x**16", k, 2, rule="domain", active={"x": "3"}) for k in ("x&1", "1")]
        raw = "".join(json.dumps(dict(width=2, left=d["left"], right=d["right"], certificate=d))+"\n"
                      for d in lines)
        result = subprocess.run([*command, "--jsonl"], cwd=ROOT, capture_output=True, text=True,
                                input=raw, check=True)
        assert result.stdout.splitlines() == ["VERIFIED", "REJECTED"]
