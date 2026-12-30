"""A finite, externally replayable ROBDD table for exact carry-dependent bits."""
from functools import lru_cache
from .terms import shared, Limit

MAX_NODES = 48_000
MAX_PAIRS = 240_000


def terminals(pair, cuts):
    names = {}

    def scan(t):
        if t[0] == "v" or t in cuts:
            names.setdefault(t, len(names))
        elif t[0] != "n":
            for a in t[1:]:
                scan(a)

    for t in pair:
        scan(t)
    if len(names) > 128:
        raise Limit("inputs")
    return names


class Diagram:
    def __init__(self):
        self.rows = [(-1, 0, 0), (-1, 1, 1)]
        self.unique = {}
        self.memo = {}

    def node(self, label, a, b):
        if a == b:
            return a
        key = label, a, b
        if key not in self.unique:
            if len(self.unique) >= MAX_NODES:
                raise Limit("decision table")
            self.unique[key] = len(self.rows)
            self.rows.append(key)
        return self.unique[key]

    def gate(self, op, a, b):
        if b < a:
            a, b = b, a
        if a == b:
            return 0 if op == "^" else a
        if a == 0:
            return 0 if op == "&" else b
        if a == 1 and op != "^":
            return b if op == "&" else 1
        key = op, a, b
        if key not in self.memo:
            if len(self.memo) >= MAX_PAIRS:
                raise Limit("decision apply")
            i, x, y = self.rows[a]
            j, u, v = self.rows[b]
            if i < j:
                x = y = a
            elif i > j:
                u = v = b
            lo, hi = self.gate(op, x, u), self.gate(op, y, v)
            self.memo[key] = self.node(max(i, j), lo, hi)
        return self.memo[key]

    def point(self, a, b, labels):
        env = {name[1]: 0 for name in labels}
        names = list(labels)
        while max(a, b) > 1:
            i, x, y = self.rows[a]
            j, u, v = self.rows[b]
            if i < j:
                x = y = a
            if j < i:
                u = v = b
            if x != u:
                a, b = x, u
            else:
                bit, col = divmod(max(i, j), len(names))
                env[names[col][1]] |= 1 << bit
                a, b = y, v
        return env


def prove(pair, w, cut=False):
    blocked = shared(pair) if cut else set()
    names = terminals(pair, blocked)
    d = Diagram()
    g = d.gate

    def plus(x, y, c=0):
        result = []
        for i, (a, b) in enumerate(zip(x, y, strict=True)):
            p = g("^", a, b)
            result.append(g("^", p, c))
            if i+1 < len(x):
                c = g("|", g("&", a, b), g("&", c, p))
        return result

    def times(x, y):
        if x.count(0) > y.count(0):
            x, y = y, x
        acc = [0]*len(x)
        for j, b in enumerate(y):
            if b:
                row = [g("&", a, b) for a in x[:len(x)-j]]
                acc[j:] = plus(acc[j:], row)
        return acc

    @lru_cache(None)
    def word(t, n):
        if not n:
            return []
        op = t[0]
        if t in names:
            return [d.node(i*len(names)+names[t], 0, 1) for i in range(n)]
        if op == "n":
            return [(t[1] >> i) & 1 for i in range(n)]
        if op == "<<":
            k = min(t[2][1], n)
            return [0]*k + word(t[1], n-k)
        if op == ">>":
            k = min(t[2][1], w)
            u = word(t[1], min(n+k, w))[k:] if k < w else []
            return u + [0]*(n-len(u))
        x = word(t[1], n)
        if op in ("~", "neg"):
            inv = [g("^", a, 1) for a in x]
            return inv if op == "~" else plus(inv, [0]*n, 1)
        if op == "**":
            out = [1]+[0]*(n-1)
            for _ in range(t[2][1]):
                out = times(out, x)
            return out
        y = word(t[2], n)
        if op in ("&", "|", "^"):
            return [g(op, a, b) for a, b in zip(x, y, strict=True)]
        if op == "+":
            return plus(x, y)
        if op == "-":
            return plus(x, [g("^", a, 1) for a in y], 1)
        if op == "*":
            return times(x, y)
        raise ValueError("bad operator")

    left, right = (word(t, w) for t in pair)
    for a, b in zip(left, right, strict=True):
        if a != b:
            return None if cut else {"point": d.point(a, b, names)}
    return {"rule": "diagram", "cut": cut, "nodes": [list(row) for row in d.rows[2:]],
            "roots": left}
