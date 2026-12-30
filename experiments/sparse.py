"""Small-support linear systems modulo 2^w, with checked yes/no witnesses.

Every proposed support receives either coefficients or a row annihilating
each chosen column but not the target. No division by a nonunit is assumed.
"""


def dot(x, y, mask):
    return sum(a*b for a, b in zip(x, y, strict=True)) & mask


def decide(columns, target, width):
    """Decide whether target is in the span of columns. Return (yes, witness).

    Inputs are canonical word vectors. The returned witness has length
    len(columns) if true, len(target) otherwise. Also validate the witness.
    """
    if type(width) is not int or width < 1 or not target:
        raise ValueError("Invalid dimensions")
    mod = 1 << width
    mask = mod-1
    m = len(columns)
    if any(len(col) != len(target) for col in columns):
        raise ValueError("Inconsistent column length")
    if any(type(x) is not int or x < 0 or x >= mod for col in [target, *columns] for x in col):
        raise ValueError("Expected word values")

    def sub(x, q, y):
        return [(a-q*b) & mask for a, b in zip(x, y, strict=True)]

    def scale(x, n):
        return [(a*n) & mask for a in x]

    active = [(list(col), [int(j == i) for i in range(m)]) for j, col in enumerate(columns)]
    residual = list(target)
    solution = [0]*m
    pivots = []
    obstruction = None
    while active:
        best = mod
        for i, (col, _) in enumerate(active):
            for j, value in enumerate(col):
                if value and (value & -value) < best:
                    best, at, k = value & -value, i, j
                    if best == 1:
                        break
            if best == 1:
                break
        if best == mod:
            break
        g, weights = active.pop(at)
        inv = pow(g[k]//best, -1, mod)
        g, weights = scale(g, inv), scale(weights, inv)
        q, r = divmod(residual[k], best)
        if r:
            # Every remaining column has a multiple of best in row k.
            obstruction = (k, mod//best)
            break
        residual = sub(residual, q, g)
        solution = sub(solution, -q, weights)
        pivots.append((k, best, g))
        active = [(sub(c, c[k]//best, g), sub(u, c[k]//best, weights)) for c, u in active]
    if obstruction is None:
        if not any(residual):
            if any(dot(row, solution, mask) != target[i] for i, row in enumerate(
                    zip(*columns, strict=True))) or (not columns and any(target)):
                raise ValueError("Bad support solution")
            return True, solution
        obstruction = (next(j for j, v in enumerate(residual) if v), 1)
    k, value = obstruction
    sep = [0]*len(target)
    sep[k] = value
    for k, step, g in reversed(pivots):
        # The pivot divides every coordinate of g. Correcting this
        # coordinate leaves all subsequent columns unchanged.
        sep[k] = (sep[k] - dot(g, sep, mask)//step) & mask
    if any(dot(sep, c, mask) for c in columns) or not dot(sep, target, mask):
        raise ValueError("Bad obstruction to the proposed support")
    return False, sep


def centered(rows, values, width):
    """Center at an actual point to eliminate the unrestricted intercept."""
    mask = (1 << width)-1
    if len(rows) != len(values) or not rows:
        raise ValueError("Mismatched evaluations")
    # Keep a zero row for the anchor so even a single point is valid.
    def center(x):
        return [(u-x[0]) & mask for u in x]
    return [center(x) for x in zip(*rows, strict=True)], center(values)
