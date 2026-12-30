"""Order count inputs before data in the reduced control-flow comparisons."""
from .runtime import read, symbol


def priorities(p):
    deps = {v: {i} for i, (v, _) in enumerate(read(p).params)}
    counts = set()
    for v, op in read(p).ops:
        deps[v] = set().union(*(deps.get(k, set()) for k in op.args))
        if symbol(op) and op.w > 1:
            counts.update(deps[op.args[-1]])
    return counts


def orders(p):
    ns = p["widths"]
    first = priorities(p)
    for desc in (True, False):
        for mix in (False, True):
            def rank(t):
                i, b = t
                bit = -b if desc else b
                return (i not in first, bit, i) if mix else (i not in first, i, bit)
            yield sorted([[i, b] for i, width in enumerate(ns) for b in range(width)], key=rank)
