"""Second check of a minimum test set, independent of the edge sampling.

Given only the input points and certified atoms, diagonalize the matrix of
the selected evaluations. Check a *small* matrix identity with invertible
multipliers. Prove the spanning property on the entire transducer by
checking scalar recurrences for the kernel of that matrix. No use of the
sample generator, of its state traversal, or of its pivot history.
"""
from itertools import product


def matrix_product(a, b, w):
    cols = list(zip(*b, strict=True))
    return [[sum(x*y for x, y in zip(row, col, strict=True)) % (1 << w)
             for col in cols] for row in a]


def invertible(a):
    # A square matrix over Z/2^w is a unit iff the reduction mod 2 is.
    dim = len(a)
    if any(len(row) != dim for row in a):
        return False
    basis = {}
    for row in a:
        val = sum((x % 2) << j for j, x in enumerate(row))
        while val:
            pos = val.bit_length()-1
            if pos not in basis:
                basis[pos] = val
                break
            val ^= basis[pos]
        else:
            return False
    return True


def decompose(matrix, w):
    """Return checked valuations and multipliers P and Q in P B Q = D."""
    n = len(matrix)
    if n < 1 or w < 1:
        raise ValueError("Need a nonempty set and positive width")
    d = len(matrix[0])
    if n > d or any(len(row) != d for row in matrix):
        raise ValueError("Invalid test matrix shape")
    mod = 1 << w
    a = [list(row) for row in matrix]
    p = [[int(i == j) for j in range(n)] for i in range(n)]
    q = [[int(i == j) for j in range(d)] for i in range(d)]
    valuations = []
    for i in range(n):
        nz = ((a[r][c] & -a[r][c], r, c) for r in range(i, n)
              for c in range(i, d) if a[r][c])
        pivot, r, c = min(nz, default=(0, 0, 0))
        if not pivot:
            raise ValueError("Redundant selected row")
        valuations.append(pivot.bit_length()-1)
        for m in (a, p):
            m[r], m[i] = m[i], m[r]
        for row in a+q:
            row[c], row[i] = row[i], row[c]
        inv = pow(a[i][i] // pivot, -1, mod)
        for m in (a, p):
            m[i] = [(x * inv) % mod for x in m[i]]
        for r in range(i+1, n):
            f = a[r][i] // pivot
            for m in (a, p):
                m[r] = [(x - f*y) % mod for x, y in zip(m[r], m[i], strict=True)]
        for c in range(i+1, d):
            f = a[i][c] // pivot
            for row in a+q:
                row[c] = (row[c] - f*row[i]) % mod
    expected = [[int(i == j) * (1 << e) for j in range(d)]
                for i, e in enumerate(valuations)]
    if not (invertible(p) and invertible(q) and
            matrix_product(matrix_product(p, matrix, w), q, w) == expected):
        raise ValueError("Invalid diagonal witness")
    return valuations, p, q


def diagonal(matrix, w):
    valuations, _, q = decompose(matrix, w)
    return valuations, q


def separators(matrix, w):
    """Columns C with B C = 2^(w-1) I. See MBA.Evaluation.minimum.

    Combined with *completeness*, this identity alone proves a global
    lower bound independent of all other witnesses for diagonalization.
    """
    exps, p, q = decompose(matrix, w)
    n = len(exps)
    h = 1 << (w-1)
    scaled = [[(r[j] << (w-1-exps[j])) % (1 << w) for j in range(n)] for r in q]
    c = matrix_product(scaled, p, w)
    expected = [[h if i == j else 0 for j in range(n)] for i in range(n)]
    if matrix_product(matrix, c, w) != expected:
        raise ValueError("Invalid separation witness")
    return c


def check(points, atoms, w):
    names = sorted({s for atom in atoms for s in atom.streams})
    if any(a.width != w for a in atoms):
        raise ValueError("Width disagreement")
    if any(len(p) != len(names) or any(x < 0 or x >= 1 << w for x in p) for p in points):
        raise ValueError("Bad test assignment")
    # Re-evaluate each selected assignment atom by atom.
    def value(atom, point):
        q = v = 0
        for i in range(w):
            s = 0
            for j, name in enumerate(atom.streams):
                if point[names.index(name)] & (1 << i):
                    s += 1 << j
            if atom.outs[i][q] & (1 << s):
                v |= 1 << i
            if i < w-1:
                q = atom.nexts[i][q][s]
        return v

    matrix = [[1] + [value(a, pt) for a in atoms] for pt in points]
    exps, qmat = diagonal(matrix, w)
    equations = []
    for j, col in enumerate(zip(*qmat, strict=True)):
        e = exps[j] if j < len(exps) else w
        if e:
            equations.append((e, col[0], [(k, x % (1 << e)) for k, x in enumerate(col[1:])
                                          if x % (1 << e)]))
    # Reachability over all products, using a different alphabet encoding.
    alphabet = []
    for bits in product((0, 1), repeat=len(names)):
        env = dict(zip(names, bits, strict=True))
        alphabet.append(tuple(sum(env[s] * (1 << j) for j, s in enumerate(a.streams))
                              for a in atoms))
    root = (0,) * len(atoms)
    layers = [{root}]
    for i in range(w-1):
        layers.append({tuple(a.nexts[i][q][s] for a, q, s in zip(atoms, state, sig, strict=True))
                       for state in layers[i] for sig in alphabet})

    # For every column j show the atom evaluation dotted with Q[:,j]
    # vanishes modulo 2^e (e=w for the free columns). The offset is
    # applied once at the root. Zero exponents impose no restriction.
    for e, offset, weights in equations:
        nxt = {}
        for i in reversed(range(e)):
            mask = (1 << (e-i))-1
            current = {}
            for state in layers[i]:
                for sig in alphabet:
                    v = sum(c for j, c in weights if atoms[j].outs[i][state[j]] & (1 << sig[j]))
                    if i+1 < e:
                        dest = tuple(a.nexts[i][q][s] for a, q, s
                                     in zip(atoms, state, sig, strict=True))
                        v += 2*nxt[dest]
                    if current.setdefault(state, v & mask) != (v & mask):
                        raise ValueError("Selected set misses a realizable relation")
            nxt = current
        if (offset + nxt[root]) % (1 << e):
            raise ValueError("Selected set fails at the root")
    return len(exps), sum(e > 0 for e in exps)
