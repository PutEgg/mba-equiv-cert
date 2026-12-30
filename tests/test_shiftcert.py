"""Public regressions for the shift extension and independent checkers."""
import copy
import json
from pathlib import Path
import shutil
import subprocess

import pytest

from shiftcert.prove import prove
from shiftcert.minimum import obtain, validate
from shiftcert.terms import parse
from tools.verify_shift import verify, counterexample

ROOT = Path(__file__).resolve().parents[1]


def run_js(seq):
    run = subprocess.run(["node", str(ROOT/"tools"/"verify_shift.mjs"), "--jsonl"],
                         input="".join(json.dumps(x)+"\n" for x in seq),
                         text=True, capture_output=True, check=True, timeout=30)
    return run.stdout.splitlines()


CASES = [
    ("((x+y)>>3)", "(((x>>3)+(y>>3)+(((x&7)+(y&7))>>3))&31)", 8),
    ("(~(x+y)>>13)&z", "((~x-y)>>13)&z", 64),
    ("(x>>63)<<63", "x&0x8000000000000000", 64),
    ("(x&0xff00)>>8", "(x>>8)&255", 16),
    ("(~0)>>18446744073709551615", "0", 64),
    ("(-x**2)>>1", "(-x*x)>>1", 8),
    ("((x*y)+7)<<12", "4096*(7+y*x)", 32),
    ("(((x<<7)|33)>>3)", "(((x<<7)+33)>>3)", 32),
    ("(((x&255)*(y&255))>>16)", "0", 32),
    ("((x+(y*3))>>1)&127", "(((3*y+x)^32768)>>1)&127", 16),
    ("((x*3+256)&65280)", "((3*x)&65280)+256", 16),
    ("(((a<<3)|2)>>2)", "(((a<<3)^2)>>2)", 8),
    ("(((x*5)>>2)<<2)", "(x*5)&252", 8),
    ("x>>1", "0", 1), ("(x>>0)^y", "x^y", 1),
    ("(a|b)&~(a&b)", "a^b", 32), ("x**0", "1", 32)
]


def test_valid_and_false_queries():
    seq = []
    for x, y, w in CASES:
        r = prove(x, y, w)
        assert r["status"] == "PROVED", (x, y, w)
        seq.append(dict(left=x, right=y, width=w, **r))
        assert verify(x, y, w, r["certificate"])
        assert not verify(y+"+1", y, w, r["certificate"])
        assert not verify(x, y, max(2, w)-1 if w > 1 else 2, r["certificate"])
    for x, y, w in [("x>>7", "x>>6", 8), ("x>>13", "x>>14", 64),
                    ("((x+y)>>1)", "(x>>1)+(y>>1)", 4),
                    ("((x>>1)<<1)", "x", 8), ("(~x)>>1", "~(x>>1)", 16)]:
        r = prove(x, y, w, no_probes=True)
        assert r["status"] == "REFUTED"
        assert counterexample(x, y, w, r["assignment"])
        seq.append(dict(left=x, right=y, width=w, **r))
    if shutil.which("node"):
        assert run_js(seq) == ["VERIFIED"]*len(seq)


def test_reject_bad_proofs():
    bad = []
    for a, b, w, rule in [("x>>1", "(x&254)>>1", 8, "cover"),
                          ("((x+y)>>1)", "((y+x)>>1)", 8, "plain"),
                          ("((x*3+2)>>1)&127", "(((3*x+2)^32768)>>1)&127", 16, "diagram")]:
        p = prove(a, b, w, only=rule)["certificate"]
        assert verify(a, b, w, p)
        for key, v in [("cut", 0), ("width", True), ("left", a+"+1"), ("junk", None)]:
            bad.append(dict(left=a, right=b, width=w, certificate={**p, key: v}))
        if p["rule"] == "cover":
            q = copy.deepcopy(p)
            q["basis"][0][1][0] = "00"
            bad.append(dict(left=a, right=b, width=w, certificate=q))
            bad.append(dict(left=a, right=b, width=w, certificate={**p, "basis": []}))
        else:
            q = copy.deepcopy(p)
            q["roots"][0] = 1 if q["roots"][0] != 1 else 0
            bad.append(dict(left=a, right=b, width=w, certificate=q))
            q = copy.deepcopy(p)
            q["nodes"][0][1] = 2
            bad.append(dict(left=a, right=b, width=w, certificate=q))
            if q["rule"] == "factor":
                for group in ([[0, 1]], [[0, 0]], [[False]], [[99999]]):
                    bad.append(dict(left=a, right=b, width=w, certificate={**p, "groups": group}))
    for item in bad:
        assert not verify(**item)
    if shutil.which("node"):
        assert run_js(bad) == ["REJECTED"]*len(bad)


def test_true_proof_cannot_be_rebound_to_false_pair():
    a = "(((x&255)*(y&255))>>16)"
    cert = prove(a, "0", 32)["certificate"]
    assert cert["rule"] == "factor"
    fake = a.replace("255", "65535")
    swapped = {**cert, "left": fake}
    assert not verify(fake, "0", 32, swapped)
    if shutil.which("node"):
        assert run_js([dict(left=fake, right="0", width=32, certificate=swapped)]) == ["REJECTED"]


@pytest.mark.parametrize("bad", ["x>>y", "x>>-1", "x>>256", "x>>(1+2)", "x//2", "x**17",
                                 "__import__('sys')", "x.y", "1_000", "x>1", "x>>>2", "0xgg"])
def test_parse_rejection(bad):
    with pytest.raises(ValueError):
        parse(bad, 8)


def test_sparse_points():
    words = ["x>>13", "(x>>13)&y", "(x>>13)&~y", "(x&536870912)>>13"]
    data = obtain(words, 64)
    assert data["candidates"] == 103 and data["valuations"] == [0, 0, 0, 16]
    pts, witness = data["points"], data["separators"]
    checks = validate(words, 64, pts, witness)
    assert len(pts) == 4 and len(checks) == 2
    if shutil.which("node"):
        seq = [dict(left=p["left"], right=p["right"], width=64, certificate=p) for p in checks]
        assert run_js(seq) == ["VERIFIED"]*2
    with pytest.raises(ValueError):
        validate(words, 64, pts[:-1], [r[:-1] for r in witness])
    with pytest.raises(ValueError):
        obtain(["(x+y)>>1"], 64)
