#!/usr/bin/env python3
"""Specialize high bits only when a source shift proves them zero."""
import json
import re
import sys

if __package__:
    from .verify_barrel import verify as barrel, require
else:
    from verify_barrel import verify as barrel, require


def restriction(source, site):
    """Follow a syntactic chain of zero extensions to its raw count input."""
    require(type(site) is int and 0 <= site < len(source["ops"]) <= 79)
    op, n, args, _, _ = source["ops"][site]
    require(op in ("shl", "ashr", "lshr") and type(n) is int and 1 <= n <= 64)
    v = args[1]
    while v.startswith("%t"):
        require(re.fullmatch(r"%t(0|[1-9][0-9]?)", v))
        index = int(v[2:])
        require(index < site)
        tag, _, (v,), _, _ = source["ops"][index]
        require(tag == "zext")
        site = index
    require(re.fullmatch(r"%a(0|[1-9][0-9]?)", v))
    arg = int(v[2:])
    w = source["widths"][arg]
    require(type(w) is int and 1 <= w <= 64 and (n-1).bit_length() < w)
    return v, w, (1 << (n-1).bit_length())-1


def project(program, replacement):
    require(type(program) is dict and set(program) == {"widths", "ops", "ret"})
    param, width, mask = replacement

    def lift(t):
        require(type(t) is str)
        if t == param:
            return "%t0"
        if t.startswith("%t"):
            require(re.fullmatch(r"%t(0|[1-9][0-9]?)", t))
            return "%t"+str(int(t[2:])+1)
        return t

    ops = [["and", width, [param, str(mask)], [], 0]]
    for z in program["ops"]:
        require(type(z) is list and len(z) == 5 and type(z[2]) is list)
        ops.append([z[0], z[1], list(map(lift, z[2])), z[3], z[4]])
    require(type(program["ops"]) is list and type(program["ret"]) is list)
    n, result = program["ret"]
    return dict(widths=program["widths"], ops=ops, ret=[n, lift(result)])


def verify(left, right, proof):
    try:
        require(type(proof) is dict and set(proof) == {"site", "order", "split"})
        sub = restriction(left, proof["site"])
        return barrel(project(left, sub), project(right, sub),
                      dict(order=proof["order"], split=proof["split"]))
    except (KeyError, ValueError, AttributeError, IndexError, TypeError, OverflowError):
        return False


if __name__ == "__main__":
    sys.setrecursionlimit(10000)
    for line in sys.stdin:
        try:
            m = json.loads(line)
            ok = type(m) is dict and set(m) == {"left", "right", "proof"} and verify(**m)
        except Exception:
            ok = False
        print("VERIFIED" if ok else "REJECTED", flush=True)
