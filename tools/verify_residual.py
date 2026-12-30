#!/usr/bin/env python3
"""Optional post-D rules. Checked directly on the original query."""
from functools import lru_cache
import json
import sys

if __package__:
    from .verify_precision import verify as scalar
    from .verify_shift import prepare, require, nat
    from .verify_bridge import check as bridge
else:
    from verify_precision import verify as scalar
    from verify_shift import prepare, require, nat
    from verify_bridge import check as bridge


def text(t):
    op, a = t[:2]
    if op in ("id", "num"):
        return str(a)
    if op in ("minus", "~"):
        return "("+("-" if op == "minus" else op)+text(a)+")"
    return "("+text(a)+op+text(t[2])+")"


def tight(pair, width, n, signed):
    require(nat(n, width) > 0 and type(signed) is bool)
    unit = 1 << (n-1)

    def num(v):
        return "num", v

    t, zero = pair
    require(zero == num(0))
    core = t[1][1]
    a, b = (core[1][1], core[2][1]) if signed else core[1][1:]
    total = ("+", a, b)
    out = total if n == width else ("&", total, num(2*unit-1))
    fail = (("&", ("^", a, out), ("^", b, out)) if signed else
            ("|", ("&", a, b), ("&", ("|", a, b), ("~", out))))
    require(t == ("&", (">>", fail, num(n-1)), num(1)))

    @lru_cache(None)
    def upper(s, bits):
        op, x = s[:2]
        top = (1 << bits)-1
        if op == "num":
            return x & top
        if op == "&":
            y = s[2]
            if x[0] == "num":
                x, y = y, x
            if y[0] == "num":
                bits = min(bits, (y[1] & top).bit_length())
            return min(upper(x, bits), upper(y, bits))
        if op in ("<<", ">>"):
            k = s[2][1]
            if k >= width:
                return 0
            if op == ">>":
                return upper(x, min(width, bits+k)) >> k
            return 0 if k >= bits else upper(x, bits-k) << k
        if op in ("+", "*"):
            p, q = upper(x, bits), upper(s[2], bits)
            return min(top, p*q if op == "*" else p+q)
        return top

    require(upper(a, width)+upper(b, width) < (unit if signed else 2*unit))


def cut(pair, names, width, c):
    fresh = "mba_local_word"
    require(fresh not in names and type(c["flip"]) is bool)
    (u, v), _, _ = prepare(c["u"], c["v"], width, False)
    require(all(t[0] not in ("id", "num") for t in (u, v)))
    if u == v:
        require(not c["flip"] and c["match"] is None)
    else:
        require(scalar(text(v), text(("~", u) if c["flip"] else u), width, c["match"]))
    used = set()

    def visit(t):
        if t == u or t == v:
            used.add(t)
            a = ("id", fresh)
            return ("~", a) if t == v and c["flip"] else a
        if t[0] in ("id", "num"):
            return t
        return (t[0], *(visit(x) for x in t[1:]))

    x, y = [text(visit(t)) for t in pair]
    require(used == {u, v} and scalar(x, y, width, c["body"]))


def verify(left, right, width, certificate):
    try:
        c = certificate
        require(type(c) is dict)
        if c["format"] != "word-substitution-1":
            return scalar(left, right, width, c)
        require(c["left"] == left and c["right"] == right and type(c["width"]) is int
                and c["width"] == width)
        pair, _, names = prepare(left, right, width, False)
        keys = {"format", "width", "left", "right", "rule"}
        if c["rule"] == "eliminate":
            require(set(c) == keys | {"parity"} and type(c["parity"]) is bool)
            bridge(pair, [0, 1, (1 << width)-1], width, c["parity"])
        elif c["rule"] == "range":
            require(set(c) == keys | {"n", "signed"})
            tight(pair, width, c["n"], c["signed"])
        else:
            require(c["rule"] == "substitute" and set(c) == keys | {"u", "v", "flip", "match", "body"})
            cut(pair, names, width, c)
        return True
    except (ArithmeticError, LookupError, TypeError, ValueError, RuntimeError, StopIteration):
        return False


if __name__ == "__main__":
    for line in sys.stdin:
        try:
            r = json.loads(line)
            ok = verify(r["left"], r["right"], r["width"], r["certificate"])
        except (LookupError, ValueError, TypeError, RecursionError):
            ok = False
        print("VERIFIED" if ok else "REJECTED")
