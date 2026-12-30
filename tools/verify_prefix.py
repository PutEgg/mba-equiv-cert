#!/usr/bin/env python3
"""Positive-only runtime proof using a common initial instruction sequence."""
import json
import sys

if __package__:
    from .verify_barrel import (Diagram, bits, constant, execute, numeral, require, verify as barrel)
else:
    from verify_barrel import (Diagram, bits, constant, execute, numeral, require, verify as barrel)


def abstract(a, b, k, point):
    ns = a["widths"]
    require(type(ns) is list and type(point) is list and 1 <= len(ns) == len(point) <= 12)
    require(ns == b["widths"] and a["ret"][0] == b["ret"][0])
    require(type(k) is int and 1 <= k <= min(len(a["ops"]), len(b["ops"])))
    # Check the two original input graphs, including a genuinely legal input.
    # A proof on the relaxation alone could have a spurious domain witness.
    for p in a, b:
        xs = [constant(bits(w), numeral(t, w)) for w, t in zip(p["widths"], point, strict=True)]
        m = Diagram([])
        _, legal, guards = execute(m, p, xs)
        m.ite.cache_clear()
        del m.ite
        require(legal == guards == 1)
    prefix = a["ops"][:k]
    require(prefix == b["ops"][:k] and not any(z[3] for z in prefix))
    use = set()
    for p in a, b:
        use.add(p["ret"][1])
        for z in p["ops"][k:]:
            use.update(z[2])
    live = [i for i in range(k) if "%t"+str(i) in use]
    widths = ns+[prefix[i][4] or prefix[i][1] for i in live]
    require(len(widths) <= 12)
    rename = {"%t"+str(v): "%a"+str(j+len(ns)) for j, v in enumerate(live)}
    rename.update({"%t"+str(v): "%t"+str(v-k) for v in range(k, max(len(a["ops"]), len(b["ops"])))})

    def graph(p):
        def lift(t):
            return rename[t] if t.startswith("%t") else t
        ops = [[op, n, [lift(t) for t in xs], guards, d] for op, n, xs, guards, d in p["ops"][k:]]
        return dict(widths=widths, ops=ops, ret=[p["ret"][0], lift(p["ret"][1])])
    return graph(a), graph(b)


def verify(left, right, proof):
    try:
        require(type(proof) is dict and set(proof) == {"prefix", "point", "order", "split"})
        a, b = abstract(left, right, proof["prefix"], proof["point"])
        return barrel(a, b, dict(order=proof["order"], split=proof["split"]))
    except Exception:
        return False


if __name__ == "__main__":
    sys.setrecursionlimit(10000)
    for line in sys.stdin:
        try:
            q = json.loads(line)
            ok = type(q) is dict and set(q) == {"left", "right", "proof"} and verify(**q)
        except Exception:
            ok = False
        print("VERIFIED" if ok else "REJECTED", flush=True)
