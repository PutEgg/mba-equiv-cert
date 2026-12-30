"""End-to-end affine, arithmetic and variable-count regressions."""
from collections import Counter
from copy import deepcopy
import json
from pathlib import Path
import shutil
import subprocess

import pytest

from shiftcert.minimum import obtain, validate
from shiftcert.sampling import refine, package
from tools.verify_minimum import verify
from experiments.programs.ir import complete, functions, Skip
from experiments.programs.runtime import wire, read, candidate, cones, parameter
from experiments.programs.runtime_check import queries, specialize
from experiments.programs.runtime_z3 import solve

ROOT = Path(__file__).resolve().parents[1]


def check(words, w, c):
    assert verify(words, w, c)
    wrong = [dict(c, width=0), dict(c, proofs=[{}, *c["proofs"]]), dict(c, separators=[])]
    for field in ("p", "q", "mix"):
        if field in c:
            fake = deepcopy(c)
            fake[field][0] = ["0"] * len(c[field][0])
            wrong.append(fake)
    for field in ("points", "p", "separators", "q"):
        if c[field][0]:
            fake = deepcopy(c)
            fake[field][0][0] = "00"
            wrong.append(fake)
    assert not any(verify(words, w, x) for x in wrong)
    assert not verify(["0", *words[1:]], w, c)
    if shutil.which("node"):
        cases = [dict(words=words, width=w, certificate=t) for t in [c, *wrong]]
        p = subprocess.run(["node", str(ROOT/"tools"/"verify_minimum.mjs"), "--jsonl"],
                           input="".join(json.dumps(t)+"\n" for t in cases),
                           text=True, capture_output=True, check=True, timeout=90)
        assert p.stdout.splitlines() == ["VERIFIED"]+["REJECTED"]*len(wrong)


def test_negative_polarity():
    words = ["x"]
    for s in (1, 2, 4, 8, 16):
        word = words[-1]
        words.append(f"({word}>>{s})")
        words.append(f"({word}|{words[-1]})")
    sol = obtain(words, 32, negative=True)
    assert sol["candidates"] == 162 and len(sol["points"]) == 12
    proofs = validate(words, 32, sol["points"], sol["separators"])
    check(words, 32, package(sol, proofs))


@pytest.mark.parametrize("words,w", [
    (["x", "y", "x+y", "(x+y)>>2", "(x+y)&3"], 16),
    (["x", "(x*34+1)>>1", "((x*34+1)>>1)&1023"], 32),
    (["x>>1", "x", "x>>1", "x<<5"], 64),
    (["x", "x*(x+1)", "(x*(x+1))>>1"], 32),
    (["x", "x**3", "x-1", "x**0"], 4),
    (["x", "x<<1", "x>>1"], 1),
    (["2", "3", "5"], 7),
    (["x", "(-x)", "~x", "65535^x", "x**4"], 16),
])
def test_refine(words, w):
    r = refine(words, w, eliminate=True)
    assert r["status"] == "PROVED"
    assert all(a < b for a, b in zip(r["logsize"], r["logsize"][1:]))
    check(words, w, r["certificate"])


def test_forced_refinement():
    words = ["x", "y", "x+y", "(x+y)>>2", "(x+y)&3"]
    r = refine(words, 16, zero=True)
    assert r["status"] == "PROVED" and r["minimum"] == 4
    assert r["refinements"] == 3 and r["logsize"] == [16, 32, 48, 64]
    check(words, 16, r["certificate"])


def test_reject_fake_gate_identity():
    words = ["x", "y", "x+y"]
    r = refine(words, 8, eliminate=True)
    c = r["certificate"]
    assert c["proofs"][0]["format"] == "gate-elimination-1"
    # Same values as x+y on the three chosen points, changed elsewhere.
    hit = next(i for i in range(256) if str(i) not in {p[0] for p in c["points"]})
    other = ["x", "y", f"(x+y)+((~((x^{hit})|(-(x^{hit}))))>>7)"]
    fake = dict(c, words=other)
    assert not verify(other, 8, fake)
    if shutil.which("node"):
        p = subprocess.run(["node", str(ROOT/"tools/verify_minimum.mjs"), "--jsonl"],
                           input=json.dumps(dict(words=other, width=8, certificate=fake))+"\n",
                           text=True, capture_output=True, check=True)
        assert p.stdout.strip() == "REJECTED"


def example(text):
    ir = "define i8 @rotate(i8 %x, i8 %n) {\nentry:\n"+text+"\n  ret i8 %ret\n}\n"
    return functions(ir)["rotate"]


def test_variable_count():
    f = example("  %t = lshr i8 %x, %n\n  %ret = and i8 %t, 255")
    g = example("  %ret = lshr i8 %x, %n")
    with pytest.raises(Skip):
        complete(f)
    x, y = complete(f, runtime=True), complete(g, runtime=True)
    r = candidate({"kind": "whole"}, x, y)
    assert wire(read(wire(x))) == wire(x)
    assert read(wire(x)).canonical() == x.canonical()
    assert parameter(x) == 1
    assert len(queries(r)[1]) == 8
    assert solve(r)["value"] == 1 and solve(r)["mutant"] == -1
    h = example("  %q = add i8 %n, 1\n  %ret = lshr i8 %x, %q")
    z = complete(h, runtime=True)
    assert specialize(z, 1, 0).ops[-1][1].args[-1] == "1"
    with pytest.raises(Skip):
        specialize(z, 1, 7)
    with pytest.raises(Skip):
        parameter(z)


def test_symbolic_boundaries():
    f = example("  %a = and i8 %n, 7\n  %t = lshr i8 %x, %a\n  %ret = or i8 %t, %a")
    seq = list(cones(f[2], Counter()))
    assert len(seq) == 1 and len(seq[0][2].ops) == 2
    assert seq[0][2].params == [("%x", 8), ("%a", 8)]
    g = example("  %t = lshr i8 %x, %n\n  %ret = lshr i8 %t, %x")
    counts = Counter()
    assert not list(cones(g[2], counts))
    assert counts["several_counts"] == 1
