#!/usr/bin/env python3
"""Solver-free check of an appended arithmetic-shift coordinate.

Consume a complete source proof and at most one extra assignment. The
original legal domain is unchanged. The new column reads the signed
shift at the named site, before any target suffix.
"""
import json
import sys

if __package__:
    from .verify_barrel import numeral, require
    from .verify_diagram_set import at, generators, widths, verify as source
else:
    from verify_barrel import numeral, require
    from verify_diagram_set import at, generators, widths, verify as source


def extend(program, site):
    # Only called on a program whose full syntax was checked by source().
    require(type(site) is int and 0 <= site < len(program["ops"]) < 80)
    op, n, (value, count), _, _ = program["ops"][site]
    require(op == "lshr")
    return dict(program, ops=program["ops"]+[["ashr", n, [value, count], [], 0]])


def high_bound(program, site):
    """An upper bound on log2 of the last-coordinate kernel.

    A mask is a superset of positions which could be set. Every count is
    below its width on the original domain.
    """
    ns, w = widths(program)
    masks = {"%a"+str(i): (1 << n)-1 for i, n in enumerate(ns)}

    def possible(v):
        return masks[v] if v in masks else int(v)

    for i, (op, n, args, _, cast) in enumerate(program["ops"][:site]):
        bs = list(map(possible, args))
        full = (1 << (cast or n))-1
        if op == "and":
            m = bs[0] & bs[1]
        elif op in ("or", "xor"):
            m = bs[0] | bs[1]
        elif op in ("trunc", "zext"):
            m = bs[0]
        elif op == "select":
            m = bs[1] | bs[2]
        elif op in ("shl", "lshr") and not args[1].startswith("%"):
            m = bs[0] >> bs[1] if op == "lshr" else bs[0] << bs[1]
        else:
            m = full
        masks["%t"+str(i)] = m & full

    _, n, (x, c), _, _ = program["ops"][site]
    if not possible(x) & (1 << (n-1)):
        return 0
    if x in (str(1 << (n-1)), str((1 << n)-1)):
        # Signed result is 2^n minus the old logical result, or a constant.
        return 0
    bits = possible(c)
    high = max(r for r in range(n) if r & ~bits == 0)
    return w-n+high if high else 0


def verify(program, site, certificate):
    try:
        c = certificate
        require(type(c) is dict and set(c) == {"base", "extra", "separators"})
        require(source(program, c["base"]))
        p = extend(program, site)
        _, w = widths(p)
        old = c["base"]["points"]
        require(type(c["extra"]) is list and len(c["extra"]) <= 1)
        pts = old+c["extra"]
        b = [at(p, t) for t in pts]
        k = len(b)
        cols = c["separators"]
        require(type(cols) is list and len(cols) == len(b[0]))
        require(all(type(r) is list and len(r) == k for r in cols))
        columns = [[numeral(v, w) for v in r] for r in cols]
        for i, row in enumerate(b):
            for j, col in enumerate(zip(*columns, strict=True)):
                val = sum(x*y for x,y in zip(row, col, strict=True)) % (1 << w)
                require(val == (1 << (w-1) if i == j else 0))
        before = generators([r[:-1] for r in b[:len(old)]], w)[1]
        return generators(b, w)[1] == before+high_bound(program, site)
    except Exception:
        return False


if __name__ == "__main__":
    sys.setrecursionlimit(10000)
    for line in sys.stdin:
        try:
            t = json.loads(line)
            ok = type(t) is dict and set(t) == {"program","site","certificate"} and verify(**t)
        except Exception:
            ok = False
        print("VERIFIED" if ok else "REJECTED", flush=True)
