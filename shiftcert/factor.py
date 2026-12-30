"""Search for arithmetic cuts that avoid building large multiplier diagrams."""
from functools import lru_cache
from .cover import Ring
from .terms import Limit


def low_literal(t, w):
    if t[0] in ("^", "|", "&"):
        for a, b in ((t[1], t[2]), (t[2], t[1])):
            if b[0] == "n":
                if a[0] == "<<" and (b[1] % (1 << w)) < (1 << min(a[2][1], w)):
                    return True
                if a[0] == "&" and any(v[0] == "n" and v[1] & b[1] == 0 for v in a[1:]):
                    return True
    return False


def scale(pair, w):
    @lru_cache(None)
    def walk(t):
        if t[0] in ("n", "v"):
            return t
        if t[0] == "<<":
            return ("*", walk(t[1]), ("n", (1 << min(t[2][1], w)) % (1 << w)))
        if low_literal(t, w):
            if t[0] == "&":
                return ("n", 0)
            return ("+", walk(t[1]), walk(t[2]))
        return (t[0], *map(walk, t[1:]))
    return tuple(map(walk, pair))


def envelope(root, w):
    """A mask containing every possible one bit. Failure to refine is safe."""
    m = (1 << w)-1

    @lru_cache(None)
    def bound(t):
        op = t[0]
        if op == "n":
            return t[1] & m
        if op not in ("&", "|", "^", "<<", ">>", "*", "+"):
            return m
        x, y = bound(t[1]), bound(t[2])
        if op == "&":
            return x & y
        if op in ("|", "^"):
            return x | y
        if op == ">>":
            return x >> min(w, y)
        if op == "<<":
            return (x << min(w, y)) & m
        return ((1 << (x*y if op == "*" else x+y).bit_length())-1) & m
    return bound(root)


def signature(root, ring, symbols):
    """Keep masked residues as symbols. Use the identity P & -2^k = P - (P mod 2^k)."""
    def variable(key):
        return {(symbols.setdefault(key, len(symbols)),): 1}

    @lru_cache(None)
    def leaf(t):
        if t[0] == "&":
            for a, c in ((t[1], t[2]), (t[2], t[1])):
                if c[0] != "n":
                    continue
                k = c[1] & ring.mask
                high = bool(k and not (k & 1))
                low = (ring.mask ^ k) if high else k
                if low & (low+1):
                    continue
                v = ring.expand(a, leaf)
                if low == ring.mask:
                    return v
                key = frozenset((u, x & low) for u, x in v.items() if x & low)
                if any(u for u, _ in key):
                    r = variable(("residue", low, key))
                else:
                    r = {(): v[()] & low} if key else {}
                return ring.add(v, r, -1) if high else r
        return variable(("leaf", t))

    return frozenset(ring.expand(root, leaf).items())


def index_pair(pair):
    nodes = {}

    def label(z):
        if z not in nodes:
            nodes[z] = len(nodes)
            if z[0] not in ("n", "v"):
                for k in z[1:]:
                    label(k)
    for t in pair:
        label(t)
    return nodes


def propose(pair, w, policy):
    indices = index_pair(pair)
    ring = Ring(w)
    symbols = {}

    @lru_cache(None)
    def pure(t):
        return t[0] in ("v", "n") or (
            (t[0] in ("+", "-", "neg", "*", "~", "**", "<<") or low_literal(t, w))
            and all(pure(z) for z in t[1:]))

    @lru_cache(None)
    def key(t):
        p = signature(scale((t,), w)[0], ring, symbols)
        return p if any(k for k, _ in p) else None

    buckets = {}
    occurrences = {}

    def collect(t):
        if t[0] not in ("n", "v"):
            arithmetic = t[0] in ("+", "-", "*", "**", "neg", "<<") or low_literal(t, w)
            if arithmetic and (policy == "repeated" or
                               (policy == "maximal" and pure(t)) or
                               (policy == "products" and t[0] == "*")):
                k = key(t)
                if k is not None:
                    buckets.setdefault(k, {})[t] = indices[t]
                    occurrences[k] = occurrences.get(k, 0)+1
                    if policy != "repeated":
                        return
            for u in t[1:]:
                collect(u)

    for root in pair:
        collect(root)
    groups = [list(entries.values()) for k, entries in buckets.items()
              if policy != "repeated" or occurrences[k] > 1]
    if sum(map(len, groups)) > 96:
        raise Limit("cut groups")
    roots = list(indices)
    mapping = {}
    for j, group in enumerate(groups):
        z = ("v", "@"+str(j))
        m = (1 << w)-1
        for i in group:
            m &= envelope(roots[i], w)
        for i in group:
            mapping[roots[i]] = ("&", z, ("n", m))
    return groups, mapping


def replace(pair, cuts):
    @lru_cache(None)
    def rewrite(t):
        if t in cuts:
            return cuts[t]
        if t[0] in ("v", "n"):
            return t
        return (t[0], *map(rewrite, t[1:]))
    return tuple(map(rewrite, pair))
