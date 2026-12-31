#!/usr/bin/env python3
"""Exact outcomes under a common product cut. Accept only if no cell
depends on the fresh bits. Neither uniformity nor invertibility is needed.
"""
import json
import sys
from copy import deepcopy

if __package__:
    from .verify_barrel import Diagram, require, constant, numeral
    from .verify_outcomes import classes, census
else:
    from verify_barrel import Diagram, require, constant, numeral
    from verify_outcomes import classes, census


def cut(endpoint, ns):
    require(type(endpoint) is dict and endpoint["program"]["widths"] == ns)
    # Type check the original program, including instructions about to disappear.
    d = Diagram([])
    try:
        classes(d, endpoint, [constant(n, 0) for n in ns])
    finally:
        d.ite.cache_clear()
        del d.ite
    ep = deepcopy(endpoint)
    p = ep["program"]
    ops = p["ops"]
    j = next(i for i, r in enumerate(ops) if r[0] == "mul")
    _, w, args, flags, _ = ops[j]
    require(not flags)
    k = w
    name = "%t"+str(j)
    if ops[j+1][:3] == ["trunc", w, [name]]:
        require(all(name not in t[2] for t in ops[j+2:]) and
                name != p["ret"][1] and name not in ep["returns"])
        k = ops[j+1][-1]
    require(2 <= k <= w)

    def low(x):
        if x.startswith("%t"):
            pos = int(x[2:])
            require(pos < j and ops[pos][0] == "zext" and not ops[pos][3])
            x = ops[pos][2][0]
        if x.startswith("%a"):
            require(x in {"%a"+str(i) for i in range(len(ns))})
            return x
        return str(numeral(x, w) % (1 << k))

    factors = sorted(map(low, args))
    fresh = "%a"+str(len(ns))
    p["widths"] = ns+[k]
    ops[j] = (["add", k, [fresh, "0"], [], 0] if w == k else
              ["zext", k, [fresh], [], w])
    return ep, (k, factors)


def audit(msg):
    require(type(msg) is dict and set(msg) == {"left", "right"})
    ns = msg["left"]["program"]["widths"]
    require(type(ns) is list and 1 <= len(ns) < 12 and
            all(type(n) is int and 1 <= n <= 64 for n in ns))
    a, key = cut(msg["left"], ns)
    b, other = cut(msg["right"], ns)
    require(key == other)
    k = key[0]
    order = [(i, j) for i, n in enumerate(ns+[k]) for j in range(n)]
    d = Diagram(order)
    try:
        xs = [tuple(d.intern(sum(ns[:i])+j, 0, 1) for j in range(n))
              for i, n in enumerate(ns+[k])]
        u, x = classes(d, a, xs)
        v, y = classes(d, b, xs)
        require(len(x) == len(y))
        masks = [d.both(r, s) for r in u for s in v]
        concrete = masks.pop()
        same = d.equal(x, y)
        masks.extend([d.both(concrete, same), d.both(concrete, d.inv(same))])
        todo = set(masks)
        seen = {0, 1}
        while todo:
            i = todo.pop()
            if i in seen:
                continue
            seen.add(i)
            level, lo, hi = d.nodes[i]
            require(level < sum(ns))
            todo.update([lo, hi])
        counts = [census(d, t, 0) >> k for t in masks]
        require(sum(counts) == 1 << sum(ns))
        return dict(counts=list(map(str, counts)), width=k, nodes=len(d.nodes))
    finally:
        d.ite.cache_clear()
        del d.ite


if __name__ == "__main__":
    for line in sys.stdin:
        try:
            print(json.dumps(audit(json.loads(line))), flush=True)
        except Exception:
            print("REJECTED", flush=True)
