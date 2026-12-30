#!/usr/bin/env python3
"""Standalone consumer for word-shift-1. No searcher or SMT imports."""
from argparse import ArgumentParser
from functools import lru_cache
import json
from pathlib import Path
import re
import sys

PREC = {"|": 1, "^": 2, "&": 3, "<<": 4, ">>": 4, "+": 5, "-": 5, "*": 6, "**": 8}
TOKEN = re.compile(r"0[xX][a-fA-F0-9]+|[0-9]+|[A-Za-z_][A-Za-z_0-9]*|<<|>>|\*\*|[~^&|*()+-]|[ \t\r\n]+")
WORDOPS = {"+", "-", "*", "**", "~", "minus"}


def require(ok):
    if not ok:
        raise ValueError("invalid proof or expression")


def nat(n, hi):
    require(type(n) is int and 0 <= n <= hi)
    return n


def decimal(x, w):
    require(type(x) is str and re.fullmatch(r"0|[1-9][0-9]{0,19}", x) and int(x) < 1 << w)
    return int(x)


def parse(source, w):
    require(type(source) is str and 0 < len(source) <= 32768 and source.isascii())
    raw = TOKEN.findall(source)
    require("".join(raw) == source and len(raw) <= 16384)
    toks = iter([s for s in raw if s.strip()] + [""])
    token = next(toks)
    seen = 0

    def take():
        nonlocal token
        s = token
        token = next(toks)
        return s

    def expr(least, deep):
        nonlocal seen
        require(deep <= 200 and token)
        s = take()
        if s == "(":
            t = expr(1, deep+1)
            require(take() == ")")
        elif s in ("~", "-"):
            t = (s if s == "~" else "minus", expr(7, deep+1))
        elif s[0].isdigit():
            require(len(s) <= 78 and (s == "0" or not s.startswith("0") or s[1] in "xX"))
            t = ("num", nat(int(s, 0), (1 << 256)-1))
        else:
            require(len(s) <= 64 and (s[0].isalpha() or s[0] == "_"))
            t = ("id", s)
        seen += 1
        while PREC.get(token, -1) >= least:
            op = take()
            b = expr(PREC[op]+int(op != "**"), deep+1)
            if op in ("<<", ">>", "**"):
                require(b[0] == "num" and b[1] <= (16 if op == "**" else (1 << w)-1))
            t = (op, t, b)
            seen += 1
        return t

    root = expr(1, 0)
    require(not token and seen <= 16384)
    return root


def parts(t, depth=0):
    require(depth <= 96)
    yield t
    if t[0] not in ("id", "num"):
        for u in t[1:]:
            yield from parts(u, depth+1)


def prepare(left, right, width, cut):
    require(type(width) is int and 1 <= width <= 64 and type(cut) is bool)
    a, b = parse(left, width), parse(right, width)
    sub, other = list(parts(a)), list(parts(b))
    ids = {u[1] for u in sub+other if u[0] == "id"}
    require(max(len(sub), len(other)) <= 8192 and len(ids) <= 64)
    cuts = {t for t in set(sub).intersection(other) if t[0] not in ("id", "num")} if cut else set()
    return (a, b), cuts, ids


def counterexample(left, right, width, point):
    try:
        (a, b), _, ids = prepare(left, right, width, False)
        require(type(point) is dict and set(point) == ids)
        words = {k: decimal(v, width) for k, v in point.items()}
        mask = (1 << width)-1

        def ev(t):
            op, k = t[:2]
            if op == "id":
                return words[k]
            if op == "num":
                return k & mask
            x = ev(k)
            if op == "~":
                return mask-x
            if op == "minus":
                return (-x) & mask
            if op == "**":
                return pow(x, t[2][1], mask+1)
            y = ev(t[2])
            if op in ("<<", ">>"):
                return 0 if y >= width else (x >> y if op == ">>" else (x << y) & mask)
            return {"+": x+y, "-": x-y, "*": x*y, "^": x ^ y, "|": x | y, "&": x & y}[op] & mask

        return ev(a) != ev(b)
    except (ArithmeticError, LookupError, TypeError, ValueError, RuntimeError, StopIteration):
        return False


def scale(t, w):
    if t[0] in ("num", "id"):
        return t
    op = t[0]
    if op == "<<":
        n = t[2][1]
        return ("*", scale(t[1], w), ("num", 0 if n >= w else 2**n))
    if op in {"&", "^", "|"}:
        a, b = t[1:]
        if a[0] == "num":
            a, b = b, a
        if b[0] == "num" and (
                (a[0] == "<<" and (b[1] % 2**w) >> min(w, a[2][1]) == 0) or
                (a[0] == "&" and any(z[0] == "num" and not (z[1] & b[1]) for z in a[1:]))):
            if op == "&":
                return ("num", 0)
            op = "+"
    return (op, *(scale(child, w) for child in t[1:]))


def check_cover(pair, cuts, w, data, grouping=False):
    """Recompute signatures using explicit sets of indexed wires and word arrays."""
    mask = (1 << w)-1
    budget = 2_000_000
    cells = 0

    def combine(a, b, factor=1):
        ans = dict(a)
        for k, x in b.items():
            v = (factor*x + ans.get(k, 0)) & mask
            if v:
                ans[k] = v
            elif k in ans:
                del ans[k]
        return ans

    def product(a, b, boolean=False):
        nonlocal budget
        budget -= len(a)*len(b)
        require(budget >= 0)
        p = {}
        for u, x in a.items():
            for v, y in b.items():
                if boolean:
                    key = u.union(v)
                else:
                    require(len(u)+len(v) <= 64)
                    key = tuple(sorted(u+v))
                p[key] = (p.get(key, 0)+x*y) & mask
                require(len(p) <= 65_536)
        return {k: x for k, x in p.items() if x}

    def polynomial(root, leaf):
        @lru_cache(None)
        def go(t):
            op = t[0]
            if op == "num":
                return {(): t[1] & mask} if t[1] & mask else {}
            if t in cuts or op not in WORDOPS:
                return leaf(t)
            a = go(t[1])
            if op == "**":
                r = {(): 1}
                for _ in range(t[2][1]):
                    r = product(r, a)
                return r
            if op in ("minus", "~"):
                return combine({(): mask} if op == "~" else {}, a, -1)
            b = go(t[2])
            if op == "*":
                return product(a, b)
            return combine(a, b, 1 if op == "+" else -1)
        return go(root)

    if grouping:
        def possible(t):
            op = t[0]
            if op in ("id", "num"):
                return mask if op == "id" else t[1] & mask
            if op in ("<<", ">>"):
                v, k = possible(t[1]), t[2][1]
                if k >= w:
                    return 0
                return (v << k) & mask if op == "<<" else v >> k
            if op not in ("&", "^", "|", "+", "*"):
                return mask
            x, y = possible(t[1]), possible(t[2])
            if op in ("+", "*"):
                upper = x+y if op == "+" else x*y
                return 2**min(w, upper.bit_length())-1
            return (x & y) if op == "&" else (x | y)

        symbols = {}

        def variable(k):
            return {(symbols.setdefault(k, len(symbols)),): 1}

        @lru_cache(None)
        def field(t):
            if t[0] == "&":
                for x, y in ((t[1], t[2]), (t[2], t[1])):
                    if y[0] != "num":
                        continue
                    c = y[1] & mask
                    if c == 0:
                        return {}
                    if c == mask:
                        return polynomial(x, field)
                    low = c if c & 1 else mask-c
                    if low+1 != 2**low.bit_length():
                        continue
                    a = polynomial(x, field)
                    r = tuple(sorted((v, z % (low+1)) for v, z in a.items() if z % (low+1)))
                    rem = variable(("lo", low, r)) if any(v for v, _ in r) else dict(r)
                    return rem if low == c else combine(a, rem, -1)
            return variable(("atom", t))

        nodes = list(dict.fromkeys(u for t in pair for u in parts(t)))
        mapping = {}
        require(not cuts and type(data) is list and 0 < len(data) <= 96)
        for number, group in enumerate(data):
            require(type(group) is list and group and len(group)+len(mapping) <= 96)
            expected = None
            group_mask = mask
            for ref in group:
                group_mask &= possible(nodes[nat(ref, len(nodes)-1)])
            for ref in group:
                t = nodes[nat(ref, len(nodes)-1)]
                require(t not in mapping and t[0] not in ("num", "id"))
                p = polynomial(scale(t, w), field)
                if expected is not None:
                    require(p == expected)
                expected = p
                mapping[t] = ("&", ("id", "@"+str(number)), ("num", group_mask))

        def project(t):
            if t in mapping:
                return mapping[t]
            if t[0] in ("id", "num"):
                return t
            return (t[0], *map(project, t[1:]))
        return tuple(map(project, pair))

    bases = {}
    one = {frozenset(): 1}

    @lru_cache(None)
    def wires(t):
        nonlocal cells
        op = t[0]
        if op == "num":
            r = [one if (t[1] >> i) & 1 else {} for i in range(w)]
        elif t in cuts or op not in {"&", "|", "^", "~", "<<", ">>"}:
            poly = polynomial(t, lambda u: {(u,): 1})
            neg = bool(poly.get((), 0) % 2)
            if neg:
                poly = combine({(): mask}, poly, -1)
            if not any(k for k in poly):
                c = poly.get((), 0)
                return wires(("num", mask-c if neg else c))
            key = frozenset(poly.items())
            label = bases.setdefault(key, len(bases))
            require(label < 128)
            r = [{frozenset([(label, i)]): 1} for i in range(w)]
            if neg:
                r = [combine(one, p, -1) for p in r]
        elif op in ("<<", ">>"):
            k = min(t[2][1], w)
            x = wires(t[1]) if k < w else [{}]*w
            r = ([{}]*k + x[:w-k]) if op == "<<" else (x[k:] + [{}]*k)
        elif op == "~":
            r = [combine(one, a, -1) for a in wires(t[1])]
        else:
            r = []
            for a, b in zip(wires(t[1]), wires(t[2]), strict=True):
                ab = product(a, b, True)
                r.append(ab if op == "&" else
                         combine(combine(a, b), ab, -2 if op == "^" else -1))
        cells += sum(map(len, r))
        require(cells <= 260_000)
        return r

    atoms = {}

    def collect(t):
        if t[0] != "num":
            if t in cuts or t[0] not in WORDOPS:
                atoms.setdefault(t, len(atoms))
            else:
                for u in t[1:]:
                    collect(u)

    for t in pair:
        collect(t)
    m = len(atoms)
    require(m <= 64 and type(data) is list and len(data) <= m)
    generators = []
    columns = set()
    for item in data:
        require(type(item) is list and len(item) == 2)
        j, vec = item
        nat(j, m-1)
        require(j not in columns and type(vec) is list and len(vec) == m)
        r = [decimal(x, w) for x in vec]
        require(r[j] and (r[j] & (r[j]-1)) == 0 and all(r[k] == 0 for k in columns))
        columns.add(j)
        generators.append((j, r))
    signatures = {frozenset(): [0]*m}
    for t, j in atoms.items():
        for idx, p in enumerate(wires(t)):
            for mon, v in p.items():
                r = signatures.setdefault(mon, [0]*m)
                r[j] = (r[j]+(v << idx)) & mask
                require(len(signatures)*m <= 1_000_000)
    const = signatures.pop(frozenset())
    for r in signatures.values():
        for j, vec in generators:
            f, rem = divmod(r[j], vec[j])
            require(rem == 0)
            if f:
                r = [(x-f*y) & mask for x, y in zip(r, vec, strict=True)]
        require(not any(r))

    def subst(t):
        j = atoms[t]
        p = {(k,): r[j] for k, (_, r) in enumerate(generators) if r[j]}
        if const[j]:
            p[()] = const[j]
        return p

    require(polynomial(pair[0], subst) == polynomial(pair[1], subst))


def check_diagram(pair, cuts, w, nodes, roots):
    labels = {}

    def scan(t):
        if t[0] == "id" or t in cuts:
            labels.setdefault(t, len(labels))
        elif t[0] != "num":
            for c in t[1:]:
                scan(c)

    for u in pair:
        scan(u)
    count = len(labels)
    require(count <= 128 and type(nodes) is list and len(nodes) <= 48_000)
    table = [(-1, 0, 0), (-1, 1, 1)]
    index = {}
    for row in nodes:
        require(type(row) is list and len(row) == 3)
        label, lo, hi = row
        nat(label, count*w-1)
        nat(lo, len(table)-1)
        nat(hi, len(table)-1)
        require(lo != hi and table[lo][0] < label and table[hi][0] < label)
        key = tuple(row)
        require(key not in index)
        index[key] = len(table)
        table.append(key)
    require(type(roots) is list and len(roots) == w)
    for n in roots:
        nat(n, len(table)-1)

    @lru_cache(None)
    def gate(op, a, b):
        require(gate.cache_info().currsize <= 560_000)
        if a < 2 and b < 2:
            return {"&": a & b, "|": a | b, "^": a ^ b}[op]
        if a == b:
            return 0 if op == "^" else a
        if op == "&" and min(a, b) <= 1:
            return max(a, b) if min(a, b) else 0
        if op == "|" and min(a, b) == 1:
            return 1
        if min(a, b) == 0:
            return max(a, b)
        pivot = max(table[a][0], table[b][0])

        def child(u, side):
            return table[u][side] if table[u][0] == pivot else u

        l, r = (gate(op, child(a, j), child(b, j)) for j in (1, 2))
        return l if l == r else index[pivot, l, r]

    def add(a, b, carry=0):
        z = []
        for i in range(len(a)):
            p = gate("^", a[i], b[i])
            z.append(gate("^", carry, p))
            if i != len(a)-1:
                carry = gate("|", gate("&", p, carry), gate("&", a[i], b[i]))
        return z

    def multiply(a, b):
        size = len(a)
        if sum(x != 0 for x in a) < sum(x != 0 for x in b):
            a, b = b, a
        acc = [0]*size
        for i, bit in enumerate(b):
            if bit != 0:
                terms = [gate("&", bit, a[k]) for k in range(size-i)]
                acc = acc[:i]+add(terms, acc[i:])
        return acc

    @lru_cache(None)
    def bits(t, n):
        op = t[0]
        if n == 0:
            return []
        if t in labels:
            return [index[count*i+labels[t], 0, 1] for i in range(n)]
        if op == "num":
            return [(t[1] >> i) & 1 for i in range(n)]
        if op in ("<<", ">>"):
            k = t[2][1]
            if k >= w:
                return [0]*n
            shift = k if op == "<<" else -k
            a = bits(t[1], max(0, min(w, n-shift)))
            return [a[j-shift] if 0 <= j-shift < len(a) else 0 for j in range(n)]
        a = bits(t[1], n)
        if op == "**":
            x = [1]+[0]*(n-1)
            for _ in range(t[2][1]):
                x = multiply(x, a)
            return x
        if op == "~":
            return [gate("^", 1, x) for x in a]
        if op == "minus":
            return add([0]*n, [gate("^", 1, x) for x in a], 1)
        b = bits(t[2], n)
        if op == "-":
            return add(a, [gate("^", 1, x) for x in b], 1)
        if op == "+":
            return add(a, b)
        if op == "*":
            return multiply(a, b)
        return [gate(op, x, y) for x, y in zip(a, b, strict=True)]

    for t in pair:
        require(bits(t, w) == roots)


def verify(left, right, width, certificate):
    try:
        d = certificate
        require(type(d) is dict and d["format"] == "word-shift-1" and d["left"] == left
                and d["right"] == right and type(d["width"]) is int and d["width"] == width)
        pair, cuts, _ = prepare(left, right, width, d["cut"])
        common = {"format", "width", "left", "right", "rule", "cut"}
        if d["rule"] in ("cover", "scaled"):
            require(set(d) == common | {"basis"})
            if d["rule"] == "scaled":
                require(not d["cut"])
                pair = tuple(scale(t, width) for t in pair)
            check_cover(pair, cuts, width, d["basis"])
        else:
            if d["rule"] == "factor":
                require(not d["cut"])
                common.add("groups")
                pair = check_cover(pair, cuts, width, d["groups"], grouping=True)
            require(d["rule"] in ("diagram", "factor") and set(d) == common | {"nodes", "roots"})
            check_diagram(pair, cuts, width, d["nodes"], d["roots"])
        return True
    except (ArithmeticError, LookupError, TypeError, ValueError, RuntimeError, StopIteration):
        return False


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--left", required=True)
    ap.add_argument("--right", required=True)
    ap.add_argument("--width", type=int, required=True)
    ap.add_argument("--cert", type=Path, required=True)
    a = ap.parse_args()
    try:
        c = json.loads(a.cert.read_text("utf-8"))
        valid = verify(a.left, a.right, a.width, c)
    except (OSError, ValueError, RecursionError):
        valid = False
    print("VERIFIED" if valid else "REJECTED")
    sys.exit(0 if valid else 1)
