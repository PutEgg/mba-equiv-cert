#!/usr/bin/env python3
"""Consumer for the word-window-1 extension and word-shift-1, no producer imports."""
from argparse import ArgumentParser
from functools import lru_cache
import json
from pathlib import Path
import sys

if __package__:
    from .verify_shift import verify as basic, prepare, require, nat, parts, counterexample
else:
    from verify_shift import verify as basic, prepare, require, nat, parts, counterexample


def window(trees, width, mode, links):
    maximum = (1 << width)-1
    natural = frozenset()
    nodes = list(dict.fromkeys(node for tree in trees for node in parts(tree)))
    label = {node: i for i, node in enumerate(nodes)}
    require(mode in ("word", "bits") and type(links) is list and len(links) <= 8192)
    reuse = {}
    for p in links:
        require(type(p) is list and len(p) == 2)
        u, v = (nat(i, width*len(nodes)-1) for i in p)
        require(u != v and u not in reuse)
        reuse[u] = v
    require(not (reuse.keys() & set(reuse.values())))
    visited = set()
    opaque = {}
    fuel = 2_000_000

    def put(a, key, v):
        total = (a.get(key, 0) + v) & maximum
        if total:
            a[key] = total
        else:
            a.pop(key, None)

    def lin(*weighted):
        acc = {}
        for c, row in weighted:
            for k, v in row.items():
                put(acc, k, c*v)
            require(len(acc) <= 30_000)
        return acc

    def multiply(p, q):
        nonlocal fuel
        fuel -= len(p)*len(q)
        require(fuel >= 0)
        result = {}
        for x, a in p.items():
            for y, b in q.items():
                put(result, x.union(y), a*b)
                require(len(result) <= 30_000)
        return result

    one = {natural: 1}

    def wire(i):
        return {frozenset([i]): 1}

    @lru_cache(None)
    def column(t, index):
        nonlocal fuel
        if not 0 <= index < width:
            return {}
        op, a = t[:2]
        if op == "id":
            # Negative names are disjoint from auxiliary bit labels.
            return wire(-1-label[t]*width-index)
        if op == "num":
            return one if (a >> index) & 1 else {}
        if op == "~":
            return lin((1, one), (-1, column(a, index)))
        if op == "<<":
            return column(a, index-t[2][1])
        if op == ">>":
            return column(a, index+t[2][1])
        if op in ("&", "^", "|"):
            x, y = column(a, index), column(t[2], index)
            z = multiply(x, y)
            return z if op == "&" else lin((1, x), (1, y), (-2 if op == "^" else -1, z))

        # Reduce every coefficient before extracting bit index. A bound on
        # the sum below a candidate cut prevents any carry across the cut.
        h = 2**index
        p = expand(t)
        fuel -= len(p)
        require(fuel >= 0)
        upper = [m for m, v in p.items() if v % (2*h) >= h]
        total = sum(x % h for x in p.values())
        if total < h and len(upper) <= 6:
            parity = {}
            for m in upper:
                u = {m: 1}
                parity = lin((1, parity), (1, u), (-2, multiply(parity, u)))
            return parity

        # The replayer uses the label solely to propose a class. Each use
        # has to match the same normalized word polynomial, including depth.
        i = label[t]*width+index
        visited.add(i)
        k = index
        if total >= h:
            while k > 0:
                k -= 1
                if sum(x % (1 << k) for x in p.values()) < (1 << k):
                    break
        place = reuse.get(i, i)
        signature = (index-k, frozenset((m, (x % (2*h)) >> k)
                                        for m, x in p.items() if (x % (2*h)) >> k))
        if i in reuse:
            require(opaque[place] == signature)
        else:
            opaque[i] = signature
        return wire(place)

    @lru_cache(None)
    def expand(t):
        op, a = t[:2]
        if op == "num":
            x = a & maximum
            return {natural: x} if x else {}
        if op == "<<":
            return lin((2**min(t[2][1], width), expand(a)))
        if op in ("minus", "~"):
            return lin((-1 if op == "~" else 0, one), (-1, expand(a)))
        if op in ("+", "-"):
            return lin((1, expand(a)), (-1 if op == "-" else 1, expand(t[2])))
        if op == "*":
            return multiply(expand(a), expand(t[2]))
        if op == "**":
            result = one
            for _ in range(t[2][1]):
                result = multiply(result, expand(a))
            return result
        if op == "^":
            for arg, const in (t[1:], t[1:][::-1]):
                if const[0] == "num" and (const[1] & maximum) == maximum:
                    return lin((-1, one), (-1, expand(arg)))
        return lin(*[(1 << i, column(t, i)) for i in range(width)])

    lhs, rhs = trees
    x, y = expand(lhs), expand(rhs)
    if mode == "word":
        require(x == y)
    else:
        for i in range(width):
            require(column(lhs, i) == column(rhs, i))
    require(set(reuse) <= visited and set(reuse.values()) <= visited)


def bound(trees, width, proof):
    """Sufficient range test. The guard shape is checked as part of the proof."""
    terms = list(dict.fromkeys(node for t in trees for node in parts(t)))
    a, b = (terms[nat(proof[s], len(terms)-1)] for s in ("a", "b"))
    n = nat(proof["n"], width)
    require(n > 0)
    hi, unit, mask = (1 << width)-1, 1 << (n-1), (1 << n)-1
    kind = proof["kind"]
    require(kind in ("mul.nsw", "mul.nuw", "add.nuw", "add.nsw"))
    mul = kind.startswith("mul")
    signed = kind.endswith("nsw")

    @lru_cache(None)
    def upper(t):
        op, x = t[:2]
        if op == "num":
            return x & hi
        if op == "&":
            return min(upper(x), upper(t[2]))
        if op in ("|", "^"):
            k = max(upper(x), upper(t[2])).bit_length()
            return (1 << k)-1
        if op in (">>", "<<"):
            k = t[2][1]
            if k >= width:
                return 0
            return upper(x) >> k if op == ">>" else min(hi, upper(x) << k)
        if op in ("+", "*"):
            l, r = upper(x), upper(t[2])
            return min(hi, l*r if op == "*" else l+r)
        return hi

    def combine(l, r, op):
        x, y = l
        u, v = r
        if op == "+":
            return x+u, y+v
        if op == "-":
            return x-v, y-u
        z = (x*u, y*u, x*v, y*v)
        return min(z), max(z)

    def number(x):
        return ("num", x)

    @lru_cache(None)
    def interval(t):
        # Signed interpretation of the low n bits of a width-bit result.
        if t[0] == "num":
            v = (t[1]+unit) % (1 << n)-unit
            return v, v
        u = upper(t)
        if u < unit:
            return 0, u
        if t[0] == "&" and t[2] == number(mask):
            return interval(t[1])
        if t[0] == "-" and t[2][0] == "num":
            c = t[2][1] & hi
            if c <= unit and upper(t[1])-c < unit:
                return -c, upper(t[1])-c
        if t[0] in ("+", "-", "*"):
            lo, top = combine(interval(t[1]), interval(t[2]), t[0])
            if -unit <= lo and top < unit:
                return lo, top
        return -unit, unit-1

    def sx(x):
        return ("-", ("^", x, number(unit)), number(unit))

    require(max(upper(a), upper(b)) <= mask)
    op = "*" if mul else "+"
    raw = (op, a, b)
    out = ("&", raw, number(mask)) if n < width else raw
    if mul:
        require(n*2 <= width)
        test = (("^", ("*", sx(a), sx(b)), sx(out)) if signed
                else (">>", raw, number(n)))
    else:
        bad = (("&", ("^", a, out), ("^", b, out)) if signed
               else ("|", ("&", a, b), ("&", ("|", a, b), ("~", out))))
        test = ("&", (">>", bad, number(n-1)), number(1))
    require(trees == (test, number(0)))
    if signed:
        low, high = combine(interval(a), interval(b), op)
        require(-unit <= low and high < unit)
    else:
        require((upper(a)*upper(b) if mul else upper(a)+upper(b)) <= mask)


def verify(left, right, width, certificate):
    try:
        d = certificate
        require(type(d) is dict)
        if d["format"] == "word-shift-1":
            return basic(left, right, width, d)
        require(d["format"] == "word-window-1" and d["left"] == left and d["right"] == right
                and type(d["width"]) is int and d["width"] == width)
        pair, _, _ = prepare(left, right, width, False)
        keys = {"format", "left", "right", "width", "rule"}
        if d["rule"] == "window":
            require(set(d) == keys | {"links", "mode"})
            window(pair, width, d["mode"], d["links"])
        else:
            require(d["rule"] == "bound" and set(d) == keys | {"a", "b", "n", "kind"})
            bound(pair, width, d)
        return True
    except (ArithmeticError, LookupError, TypeError, ValueError, RuntimeError, StopIteration):
        return False


def stream():
    for line in sys.stdin:
        try:
            r = json.loads(line)
            query = r["left"], r["right"], r["width"]
            ok = (counterexample(*query, r["assignment"]) if "assignment" in r
                  else verify(*query, r["certificate"]))
            if ("assignment" in r) == ("certificate" in r):
                ok = False
        except (KeyError, ValueError, TypeError, RecursionError):
            ok = False
        print("VERIFIED" if ok else "REJECTED", flush=True)


if __name__ == "__main__":
    if sys.argv[1:] == ["--jsonl"]:
        stream()
        sys.exit(0)
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--left", required=True)
    ap.add_argument("--right", required=True)
    ap.add_argument("--width", type=int, required=True)
    ap.add_argument("--cert", type=Path, required=True)
    a = ap.parse_args()
    try:
        valid = verify(a.left, a.right, a.width, json.loads(a.cert.read_text("utf-8")))
    except (OSError, ValueError, RecursionError):
        valid = False
    print("VERIFIED" if valid else "REJECTED")
    sys.exit(0 if valid else 1)
