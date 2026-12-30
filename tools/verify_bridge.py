"""Replay affine statements with low-digit elimination for arithmetic gates."""
from functools import lru_cache
if __package__:
    from .verify_shift import require
else:
    from verify_shift import require


def check(trees, coeffs, w, exact_low=False):
    """Independent input bits and high arithmetic digits, Boolean supports.

    Substitute b_0 = P - sum_(i>0) 2^i b_i modulo 2^w in reverse topological
    order. Each row is a consequence for genuine inputs, even though the
    remaining symbols may in general be correlated.
    """
    mask = (1 << w)-1
    empty = frozenset()
    spent = 0
    budget = 3_000_000
    order = {}
    def visit(t):
        if t in order:
            return
        if t[0] not in ("id", "num"):
            for c in t[1:]:
                visit(c)
        order[t] = len(order)
    for t in trees:
        visit(t)
    require(len(order) <= 900)

    def charge(delta):
        nonlocal spent
        spent += delta
        require(spent <= budget)

    def put(out, m, x):
        v = (out.get(m, 0)+x) & mask
        if v:
            out[m] = v
        else:
            out.pop(m, None)

    def add(*args):
        out = {}
        for c, p in args:
            charge(len(p))
            for m, x in p.items():
                put(out, m, x*c)
            require(len(out) <= 30000)
        return out

    def product(a, b):
        charge(len(a)*len(b))
        out = {}
        for m, x in a.items():
            for n, y in b.items():
                if (x*y) & mask:
                    put(out, m | n, x*y)
                    require(len(out) <= 30000)
        return out

    @lru_cache(None)
    def possible(t):
        op, a = t[:2]
        if op == "num":
            return a & mask
        if op in ("id", "~", "minus", "-", "**"):
            return mask
        x = possible(a)
        if op in ("<<", ">>"):
            s = t[2][1]
            return 0 if s >= w else (x >> s if op == ">>" else (x << s) & mask)
        y = possible(t[2])
        if op == "&":
            return x & y
        if op in ("^", "|"):
            return x | y
        require(op in ("+", "*"))
        return ((1 << (x*y if op == "*" else x+y).bit_length())-1) & mask

    @lru_cache(None)
    def parity(t):
        op, a = t[:2]
        if op == "minus":
            return bit(a, 0, True)
        if op == "**":
            return bit(a, 0, True) if t[2][1] else {empty: 1}
        x, y = bit(a, 0, True), bit(t[2], 0, True)
        xy = product(x, y)
        return xy if op == "*" else add((1, x), (1, y), (-2, xy))

    @lru_cache(None)
    def bit(t, i, force=False):
        if not 0 <= i < w:
            return {}
        op, a = t[:2]
        if op == "num":
            return {empty: 1} if a >> i & 1 else {}
        if op in ("<<", ">>"):
            return bit(a, i+(t[2][1] if op == ">>" else -t[2][1]), force)
        if op == "~":
            return add((1, {empty: 1}), (-1, bit(a, i, force)))
        if op in ("&", "|", "^"):
            x = bit(a, i, force)
            y = bit(t[2], i, force)
            xy = product(x, y)
            return xy if op == "&" else add((1, x), (1, y), (-1 if op == "|" else -2, xy))
        require(op in ("id", "minus", "+", "-", "*", "**"))
        if not (possible(t) >> i & 1):
            return {}
        if i == 0 and op != "id" and (force or (exact_low and op in ("*", "**"))):
            return parity(t)
        return {frozenset((w*order[t]+i,)): 1}

    @lru_cache(None)
    def word(t):
        return add(*((1 << i, bit(t, i)) for i in range(w)))

    def expansion(t):
        op, a = t[:2]
        x = word(a)
        if op == "minus":
            return add((-1, x))
        b = t[2]
        if op == "**":
            r = {empty: 1}
            for _ in range(b[1]):
                r = product(r, x)
            return r
        y = word(b)
        return product(x, y) if op == "*" else add((1, x), (1 if op == "+" else -1, y))

    out = add((coeffs[0], {empty: 1}), *((v, word(t)) for t, v in zip(trees, coeffs[1:], strict=True) if v))
    for t, index in reversed(order.items()):
        if t[0] not in ("minus", "+", "-", "*", "**"):
            continue
        name = index*w
        charge(len(out))
        hits = [m for m in out if name in m]
        if not hits:
            continue
        factor = {m-{name}: out.pop(m) for m in hits}
        rhs = add((1, expansion(t)), *((-(1 << i), bit(t, i)) for i in range(1, w)))
        out = add((1, out), (1, product(factor, rhs)))
    require(not out)
