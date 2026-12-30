"""Follow-up: arithmetic bit windows over square-free supports.

Assign an opaque bit to a carry-dependent column. A proof identifies which
arithmetic columns can reuse a previous such bit. Every reuse must be
justified by equality of normalized truncated polynomials.
"""
from functools import lru_cache
from .factor import index_pair
from .terms import Limit

def build(pair, w):
    ids = index_pair(pair)
    mask = (1 << w)-1
    spent = 0
    signatures = {}
    hints = {}
    variables = {}

    def add(a, b, f=1):
        out = a.copy()
        for m, v in b.items():
            x = (out.get(m, 0)+v*f) & mask
            if x:
                out[m] = x
            else:
                out.pop(m, None)
        if len(out) > 12_000:
            raise Limit("window terms")
        return out

    def mult(a, b):
        nonlocal spent
        spent += len(a)*len(b)
        if spent > 1_500_000:
            raise Limit("window multiplication")
        z = {}
        for ma, ca in a.items():
            for mb, cb in b.items():
                m = ma | mb
                z[m] = (z.get(m, 0)+ca*cb) & mask
                if len(z) > 30_000:
                    raise Limit("window expansion")
        return {m: c for m, c in z.items() if c}

    def xor(a, b):
        return add(add(a, b), mult(a, b), -2)

    def symbol(key):
        idx = variables.setdefault(key, len(variables))
        if idx >= 4096:
            raise Limit("window variables")
        return {1 << idx: 1}

    @lru_cache(None)
    def bit(t, i):
        nonlocal spent
        if not 0 <= i < w:
            return {}
        op = t[0]
        if op == "n":
            return {0: 1} if (t[1] >> i) & 1 else {}
        if op == "v":
            return symbol((ids[t], i))
        if op in (">>", "<<"):
            return bit(t[1], i + (t[2][1] if op == ">>" else -t[2][1]))
        if op == "~":
            return add({0: 1}, bit(t[1], i), -1)
        if op in ("&", "|", "^"):
            a, b = bit(t[1], i), bit(t[2], i)
            m = mult(a, b)
            return m if op == "&" else add(add(a, b), m, -1 if op == "|" else -2)
        a = word(t)
        spent += len(a)
        if spent > 1_500_000:
            raise Limit("window coefficients")
        h = 1 << i
        below = sum(x & (h-1) for x in a.values())
        high = [m for m, v in a.items() if v & h]
        if below < h and len(high) <= 6:
            y = {}
            for m in high:
                y = xor(y, {m: 1})
            return y
        # Drop the longest suffix of low columns whose total residual
        # cannot carry into the retained window, even when all masks fire.
        reduced = {m: c & (2*h-1) for m, c in a.items() if c & (2*h-1)}
        low = i
        while low and sum(v & ((1 << low)-1) for v in reduced.values()) >= 1 << low:
            low -= 1
        signature = i-low, frozenset((m, x >> low) for m, x in reduced.items() if x >> low)
        place = ids[t]*w+i
        origin = signatures.setdefault(signature, place)
        if origin != place:
            hints[place] = origin
        return symbol(("residual", origin))

    @lru_cache(None)
    def word(t):
        op = t[0]
        if op == "n":
            x = t[1] & mask
            return {0: x} if x else {}
        if op == "<<":
            return add({}, word(t[1]), 1 << min(w, t[2][1]))
        if op == "^":
            for a, b in ((t[1], t[2]), (t[2], t[1])):
                if b[0] == "n" and b[1] & mask == mask:
                    return add({0: mask}, word(a), -1)
        if op in ("~", "neg"):
            return add({0: mask} if op == "~" else {}, word(t[1]), -1)
        if op in ("+", "-"):
            return add(word(t[1]), word(t[2]), 1 if op == "+" else -1)
        if op == "*":
            return mult(word(t[1]), word(t[2]))
        if op == "**":
            y = {0: 1}
            for _ in range(t[2][1]):
                y = mult(y, word(t[1]))
            return y
        v = {}
        for i in range(w):
            v = add(v, bit(t, i), 1 << i)
        return v

    left, right = pair
    if word(left) == word(right):
        mode = "word"
    elif all(bit(left, k) == bit(right, k) for k in range(w)):
        mode = "bits"
    else:
        return None
    return {"rule": "window", "mode": mode,
            "links": [[i, j] for i, j in sorted(hints.items())]}
