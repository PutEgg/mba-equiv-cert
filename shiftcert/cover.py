"""Sparse Boolean supports, modular row covers and word-polynomial search."""
from functools import lru_cache
from .terms import Limit, shared

LOGIC = ("&", "|", "^", "<<", ">>")


class Ring:
    """Sparse polynomials over Z/(2^w). OR of bitsets implements idempotence."""
    def __init__(self, w):
        self.mask = (1 << w)-1
        self.fuel = 1_500_000

    def add(self, p, q, factor=1):
        out = p.copy()
        for key, value in q.items():
            z = (out.get(key, 0) + factor*value) & self.mask
            if z:
                out[key] = z
            else:
                out.pop(key, None)
        return out

    def mul(self, p, q, bits=False):
        self.fuel -= len(p)*len(q)
        if self.fuel < 0:
            raise Limit("polynomial products")
        out = {}
        for a, x in p.items():
            for b, y in q.items():
                k = a | b if bits else tuple(sorted(a+b))
                if not bits and len(k) > 64:
                    raise Limit("degree")
                out[k] = (out.get(k, 0) + x*y) & self.mask
                if len(out) > 60_000:
                    raise Limit("polynomial terms")
        return {k: v for k, v in out.items() if v}

    def expand(self, tree, leaf, blocked=frozenset()):
        @lru_cache(None)
        def visit(t):
            op = t[0]
            if op == "n":
                c = t[1] & self.mask
                return {(): c} if c else {}
            if op in LOGIC or op == "v" or t in blocked:
                return leaf(t)
            x = visit(t[1])
            if op in ("~", "neg"):
                return self.add({(): self.mask} if op == "~" else {}, x, -1)
            if op == "**":
                p = {(): 1}
                for _ in range(t[2][1]):
                    p = self.mul(p, x)
                return p
            y = visit(t[2])
            return self.mul(x, y) if op == "*" else self.add(x, y, 1 if op == "+" else -1)
        return visit(tree)


class Projection:
    """Compute word coefficients of square-free monomials in bit variables.

    Boundaries are word polynomials over syntactically identified leaves.
    Complementary polynomials share a boundary with opposite polarity.
    """
    def __init__(self, w, p, blocked):
        self.w, self.p, self.blocked = w, p, blocked
        self.bases = {}
        self.symbols = {}
        self.wires = {}
        self.size = 0

    def leaf(self, z):
        return {(self.symbols.setdefault(z, len(self.symbols)),): 1}

    def wire(self, z):
        a = self.p.expand(z, self.leaf, self.blocked)
        flip = a.get((), 0) & 1
        if flip:
            a = self.p.add({(): self.p.mask}, a, -1)
        if len(a) == int(() in a):
            return ("n", a.get((), 0) ^ (self.p.mask if flip else 0))
        key = tuple(sorted(a.items()))
        i = self.bases.setdefault(key, len(self.bases))
        if i >= 128:
            raise Limit("word boundaries")
        return ("b", i, flip)

    def bit(self, t, i):
        if i < 0 or i >= self.w:
            return {}
        h = (t, i)
        if h not in self.wires:
            out = self._bit(t, i)
            self.size += len(out)
            if self.size > 220_000 or len(self.wires) > 85_000:
                raise Limit("Boolean supports")
            self.wires[h] = out
        return self.wires[h]

    def _bit(self, t, i):
        p = self.p
        op = t[0]
        if op == "n":
            return {0: 1} if (t[1] >> i) & 1 else {}
        if t in self.blocked or op not in (*LOGIC, "~"):
            if (t, None) not in self.wires:
                self.wires[t, None] = self.wire(t)
            a = self.wires[t, None]
            if a[0] == "n":
                return self.bit(a, i)
            b = 1 << (a[1]*self.w+i)
            return {0: 1, b: p.mask} if a[2] else {b: 1}
        if op in ("<<", ">>"):
            return self.bit(t[1], i + (t[2][1] if op == ">>" else -t[2][1]))
        a = self.bit(t[1], i)
        if op == "~":
            return p.add({0: 1}, a, -1)
        b = self.bit(t[2], i)
        c = p.mul(a, b, True)
        return c if op == "&" else p.add(p.add(a, b), c, -1 if op == "|" else -2)

    def rows(self, atoms):
        rows = {0: [0]*len(atoms)}
        for j, t in enumerate(atoms):
            acc = {}
            for i in range(self.w):
                self._accum(acc, t, i)
            for key, v in acc.items():
                if key not in rows:
                    if len(rows) >= 20_000 or len(rows)*len(atoms) >= 500_000:
                        raise Limit("support matrix")
                    rows[key] = [0] * len(atoms)
                rows[key][j] = v
        return rows

    def _accum(self, acc, t, i):
        for key, value in self.bit(t, i).items():
            z = (acc.get(key, 0) + (value << i)) & self.p.mask
            if z:
                acc[key] = z
            else:
                acc.pop(key, None)


def echelon(rows, w):
    """Unit-normalize a pivot of least valuation. It divides the active block."""
    m = (1 << w)-1
    active = [list(r) for r in dict.fromkeys(tuple(r) for r in rows if any(r))]
    result = []
    while active:
        val, index, j = min((x & -x, i, k) for i, r in enumerate(active)
                            for k, x in enumerate(r) if x)
        r = active.pop(index)
        inv = pow(r[j]//val, -1, 1 << w)
        row = [(x * inv) & m for x in r]
        result.append((j, row))
        nxt = []
        for r in active:
            if r[j]:
                f = r[j]//val
                r = [(x-f*y) & m for x, y in zip(r, row, strict=True)]
            if any(r):
                nxt.append(r)
        active = nxt
    return result


def outer(pair, blocked):
    atoms = {}

    def visit(t):
        if t[0] == "n":
            return
        if t in blocked or t[0] in ("v", *LOGIC):
            atoms.setdefault(t, len(atoms))
        else:
            for a in t[1:]:
                visit(a)

    for t in pair:
        visit(t)
    if len(atoms) > 64:
        raise Limit("atoms")
    return atoms


def prove(pair, w, cut=False):
    blocked = shared(pair) if cut else set()
    atoms = outer(pair, blocked)
    p = Ring(w)
    proj = Projection(w, p, blocked)
    rows = proj.rows(atoms)
    offset = rows.pop(0)
    basis = echelon(rows.values(), w)

    def atom(t):
        j = atoms[t]
        v = {(): offset[j]} if offset[j] else {}
        v.update({(i,): r[j] for i, (_, r) in enumerate(basis) if r[j]})
        return v

    if p.expand(pair[0], atom, blocked) != p.expand(pair[1], atom, blocked):
        return None
    return {"rule": "cover", "cut": cut,
            "basis": [[j, [str(x) for x in row]] for j, row in basis]}
