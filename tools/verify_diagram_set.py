#!/usr/bin/env python3
"""Check minimum sets on a typed, guarded word DAG. No calls to a solver."""
import json
import sys

if __package__:
    from .verify_barrel import Diagram, constant, execute, numeral, bits, require
    from .verify_domain import restriction
else:
    from verify_barrel import Diagram, constant, execute, numeral, bits, require
    from verify_domain import restriction


def widths(program):
    ns = program["widths"]
    require(type(ns) is list and 1 <= len(ns) <= 12 and len(program["ops"]) <= 80)
    for n in ns:
        bits(n)
    return ns, max([*ns, *(max(t[1], t[4]) for t in program["ops"])])


def trace(d, program, inputs):
    words = list(inputs)
    _, domain, flags = execute(d, program, inputs, words)
    return d.both(domain, flags), words


def generators(rows, w):
    """Select original rows over Z/2^w and compute log2 of the span size."""
    modulus = 1 << w
    live = [(i, {j: v & (modulus-1) for j, v in enumerate(r) if v & (modulus-1)})
            for i, r in enumerate(rows)]
    selected, size = [], 0
    while live:
        best = modulus
        for k, (_, row) in enumerate(live):
            for j, v in row.items():
                if v & -v < best:
                    best, col, pick = v & -v, j, k
            if best == 1:
                break
        if best == modulus:
            break
        idx, head = live.pop(pick)
        selected.append(idx)
        size += w+1-best.bit_length()
        unit = pow(head.pop(col)//best, -1, modulus)
        for _, row in live:
            if col in row:
                q = (row.pop(col)//best) * unit
                for j, v in head.items():
                    x = (row.get(j, 0)-q*v) % modulus
                    if x:
                        row[j] = x
                    else:
                        row.pop(j, None)
        live = [(i, r) for i, r in live if r]
    return selected, size


def reachable(d, roots):
    todo = list(roots)
    seen = set()
    while todo:
        n = todo.pop()
        if n > 1 and n not in seen:
            seen.add(n)
            todo.extend(d.nodes[n][1:])
    return sorted(seen)


class LayerLimit(ValueError):
    """A diagram layer exceeds the size permitted by this implementation."""


def grow(d, roots, w):
    """Keep all later node coordinates and add only independent differences."""
    nodes = reachable(d, roots)
    if len(nodes) > 30000:
        raise LayerLimit("reachable nodes")
    groups = {}
    for n in nodes:
        groups.setdefault(d.nodes[n][0], []).append(n)
    # One Python integer packs a Boolean coordinate across all suffixes.
    cols = [0]*len(d.order)
    total, peak = 1, 0
    for i in sorted(groups, reverse=True):
        layer = groups[i]
        peak = max(peak, len(layer))
        if total*len(layer) > 2_000_000:
            raise LayerLimit("node and suffix product")
        values = {0: 0, 1: (1 << total)-1}
        for t in nodes:
            j, lo, hi = d.nodes[t]
            if j > i:
                values[t] = values[lo] ^ (cols[j] & (values[lo] ^ values[hi]))
        delta = [[0]*len(layer) for _ in range(total)]
        for j, node in enumerate(layer):
            _, l, h = d.nodes[node]
            diff = values[l] ^ values[h]
            while diff:
                power = diff & -diff
                delta[power.bit_length()-1][j] = 1 if power & values[h] else -1
                diff -= power
        keep, _ = generators(delta, w)
        for j in range(i+1, len(cols)):
            x = cols[j]
            if x:
                cols[j] |= sum(((x >> k) & 1) << (total+v) for v, k in enumerate(keep))
        cols[i] = ((1 << len(keep))-1) << total
        total += len(keep)
    values = {0: 0, 1: (1 << total)-1}
    for t in nodes:
        j, lo, hi = d.nodes[t]
        values[t] = values[lo] ^ (cols[j] & (values[lo] ^ values[hi]))
    return cols, total, values, len(nodes), peak


def partition(p, order, split, fixed, reduce, w):
    ns = p["widths"]
    d = Diagram(order)
    table = {}
    for i, (v, bit) in enumerate(order):
        if i < split:
            x = fixed >> i & 1
        elif reduce and v == reduce[0] and bit >= reduce[1]:
            x = 0
        else:
            x = d.intern(i, 0, 1)
        table[v, bit] = x
    xs = [tuple(table[v, j] for j in range(n)) for v, n in enumerate(ns)]
    valid, words = trace(d, p, xs)
    return represent(d, valid, words, w, len(ns))


def represent(d, valid, words, w, arguments):
    """Extract generators on one cell. The words start with the actual arguments."""
    if not valid:
        d.ite.cache_clear()
        del d.ite
        return [], [], (0, 0, 0, 0)
    masked = [tuple(d.both(valid, x) for x in word) for word in words]
    roots = {valid} | {n for word in masked for n in word}
    d.ite.cache_clear()
    del d.ite
    cols, total, values, reached, peak = grow(d, roots, w)
    points, rows = [], []
    for n in range(total):
        if (values[valid] >> n) & 1:
            def value(word):
                return sum(((values[b] >> n) & 1) << bit for bit, b in enumerate(word))
            row = [1]+list(map(value, masked))
            rows.append(row)
            # The first coordinates of the word list are the actual inputs.
            points.append(row[1:1+arguments])
    keep, _ = generators(rows, w)
    return [points[i] for i in keep], [rows[i] for i in keep], (reached, peak, total, len(keep))


def span(p, order, split, site):
    ns, w = widths(p)
    require(type(order) is list and len(order) == sum(ns))
    require(all(type(t) is list and len(t) == 2 and all(type(j) is int for j in t) for t in order))
    require(sorted(order) == [[i, j] for i, n in enumerate(ns) for j in range(n)])
    require(type(split) is int and 0 <= split <= min(6, len(order)))
    require(type(site) is int and site >= -1)
    reduce = None
    if site != -1:
        var, _, mask = restriction(p, site)
        reduce = (int(var[2:]), mask.bit_length())
    points, basis, stats = [], [], []
    for fixed in range(1 << split):
        pts, rows, report = partition(p, order, split, fixed, reduce, w)
        points.extend(pts)
        basis.extend(rows)
        stats.append(report)
    require(points)
    keep, size = generators(basis, w)
    return [points[i] for i in keep], [basis[i] for i in keep], size, stats


def at(p, point):
    ns, _ = widths(p)
    require(type(point) is list and len(point) == len(ns))
    xs = [constant(n, numeral(x, n)) for x, n in zip(point, ns, strict=True)]
    d = Diagram([])
    ok, values = trace(d, p, xs)
    require(ok == 1)
    return [1]+[sum(t << i for i, t in enumerate(col)) for col in values]


def constrained_bits(t, w):
    """Low result bits determined affinely by earlier trace coordinates."""
    op, n, args, _, dest = t
    if op in ("add", "sub"):
        return n
    if op in ("zext", "sext", "trunc"):
        return w if op == "zext" else min(n, dest)
    literals = [int(s) for s in args if not s.startswith("%")]
    if (op == "mul" and literals) or (op == "shl" and not args[1].startswith("%")):
        return n
    if op in ("and", "or", "xor") and literals:
        c = literals[0]
        # A run of zeroes or ones gives 0, x, -1 or -1-x modulo 2^k.
        y = c+(c & 1)
        return min(n, (y & -y).bit_length()-1) if y else n
    return 0


def upper_bound(program):
    ns, w = widths(program)
    return w*(1+len(ns))+sum(w-constrained_bits(z, w) for z in program["ops"])

def check(program, c):
    require(type(c) is dict)
    use_bound = set(c) == {"points", "separators"}
    require(use_bound or set(c) == {"order", "split", "site", "points", "separators"})
    ns, w = widths(program)
    d = 1+len(program["ops"])+len(ns)
    require(type(c["points"]) is list and 1 <= len(c["points"]) <= d)
    samples = [at(program, t) for t in c["points"]]
    n = len(samples)
    cols = c["separators"]
    require(type(cols) is list and len(cols) == d)
    require(all(type(r) is list and len(r) == n for r in cols))
    cols = [[numeral(v, w) for v in r] for r in cols]
    for i, row in enumerate(samples):
        for j, col in enumerate(zip(*cols, strict=True)):
            require(sum(a*b for a, b in zip(row, col, strict=True)) % (1 << w)
                    == ((1 << (w-1)) if i == j else 0))
    if use_bound:
        total = upper_bound(program)
    else:
        _, _, total, _ = span(program, c["order"], c["split"], c["site"])
    # Genuine rows lie in the full module. Equal cardinality gives equality.
    require(generators(samples, w)[1] == total)


def verify(program, certificate):
    try:
        check(program, certificate)
        return True
    except Exception:
        return False


if __name__ == "__main__":
    sys.setrecursionlimit(10000)
    for line in sys.stdin:
        try:
            q = json.loads(line)
            ok = (type(q) is dict and set(q) == {"program", "certificate"}
                  and verify(q["program"], q["certificate"]))
        except Exception:
            ok = False
        print("VERIFIED" if ok else "REJECTED", flush=True)
