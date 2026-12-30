"""Acyclic control flow, deferred poison and overflow at small widths."""
from itertools import product

import pytest

from experiments.programs.cfg import parse
from experiments.programs.defined_cfg import lower
from experiments.programs.ir import functions, Skip
from tools.verify_barrel import Diagram, constant, execute


def parse_graph(code, w=3):
    s = (f"define i{w} @f(i{w} %x, i{w} %y) {{\nentry:\n"+code.replace("iW", "i"+str(w))+"\n}\n")
    return parse(functions(s)["f"])


def evaluate(p, point):
    d = Diagram([])
    data = [constant(n, i) for n, i in zip(p["widths"], point, strict=True)]
    result, domain, flags = execute(d, p, data)
    d.ite.cache_clear()
    del d.ite
    assert flags
    return sum(v << i for i, v in enumerate(result)) if domain else None


def test_conditional_overshift():
    src = """  %pred = icmp ult iW %y, 3
  br i1 %pred, label %yes, label %no
yes:
  %v = lshr iW %x, %y
  br label %end
no:
  br label %end
end:
  %result = phi iW [ %x, %no ], [ %v, %yes ]
  ret iW %result"""
    dst = """  %p = icmp ult iW %y, 3
  %a = lshr iW %x, %y
  %b = select i1 %p, iW %a, iW %x
  ret iW %b"""
    for s in (src, dst):
        data = lower(parse_graph(s))
        for x, y in product(range(8), repeat=2):
            assert evaluate(data, [x, y]) == (x >> y if y < 3 else x)


@pytest.mark.parametrize("w", [1, 2, 3, 4])
def test_wrap_conditions(w):
    modulus = 1 << w

    def signed(t):
        return t if t < modulus//2 else t-modulus

    ops = dict(add=lambda x, y: x+y, sub=lambda x, y: x-y,
               mul=lambda x, y: x*y, shl=lambda x, y: x << y)
    for op, action in ops.items():
        for flag in ("nsw", "nuw", "nuw nsw"):
            data = lower(parse_graph(f"  %t = {op} {flag} iW %x, %y\n  ret iW %t", w))
            for x, y in product(range(modulus), repeat=2):
                v = action(x, y)
                s = action(signed(x), y if op == "shl" else signed(y))
                valid = (op != "shl" or y < w)
                valid &= "nsw" not in flag or -modulus//2 <= s < modulus//2
                valid &= "nuw" not in flag or 0 <= v < modulus
                assert evaluate(data, [x, y]) == (v % modulus if valid else None)


@pytest.mark.parametrize("w", [2, 3, 4])
def test_exact_and_disjoint(w):
    for op in ("lshr exact", "ashr exact", "or disjoint"):
        data = lower(parse_graph(f"  %s = {op} iW %x, %y\n  ret iW %s", w))
        for x, y in product(range(1 << w), repeat=2):
            if op == "or disjoint":
                expected = None if x & y else x | y
            elif y >= w or x % (1 << y):
                expected = None
            else:
                arg = x-(1 << w) if op.startswith("a") and x >> (w-1) else x
                expected = (arg >> y) % (1 << w)
            assert evaluate(data, [x, y]) == expected


def test_invalid_branch_and_multiple_returns():
    g = parse_graph("""  %p = lshr exact iW %x, %y
  %cond = icmp eq iW %p, 0
  br i1 %cond, label %zero, label %nonzero
nonzero:
  ret iW %x
zero:
  ret iW %y""")
    data = lower(g)
    for x, y in product(range(8), repeat=2):
        live = y < 3 and x % (1 << y) == 0
        assert evaluate(data, [x, y]) == ((x if x >> y else y) if live else None)


def test_skipped_invalid_condition_and_cast():
    code = """  %skip = icmp eq iW %y, 0
  br i1 %skip, label %out, label %nonzero
nonzero:
  %big = zext nneg iW %x to i8
  %safe = icmp ne i8 %big, 3
  br i1 %safe, label %out, label %bad
bad:
  ret iW 0
out:
  %t = phi iW [ %x, %entry ], [ %y, %nonzero ]
  ret iW %t"""
    data = lower(parse_graph(code))
    for x, y in product(range(8), repeat=2):
        answer = x if not y else None if x >= 4 else 0 if x == 3 else y
        assert evaluate(data, [x, y]) == answer


@pytest.mark.parametrize("body", [
    "  br label %a\na:\n  br label %b\nb:\n  br label %a",
    "  br label %a\na:\n  %z = phi iW [ %x, %a ]\n  ret iW %z",
    "  %p = freeze iW %x\n  ret iW %p",
    "  ret iW poison",
    "  br i1 undef, label %a, label %b\na:\n  ret iW %x\nb:\n  ret iW %y",
    "  %q = udiv iW %x, %y\n  ret iW %q",
])
def test_outside_fragment(body):
    with pytest.raises(Skip):
        parse_graph(body)
