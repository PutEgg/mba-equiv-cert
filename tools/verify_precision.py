#!/usr/bin/env python3
"""Optional post-B checks. Standard library only. Never imports a producer."""
from argparse import ArgumentParser
from functools import lru_cache
from pathlib import Path
import json
import sys

if __package__:
    from .verify_shift import prepare, require, nat, decimal
    from .verify_words import verify as earlier, counterexample
else:
    from verify_shift import prepare, require, nat, decimal
    from verify_words import verify as earlier, counterexample


def projection(pair, w, n):
    """Reconstruct a reduced polynomial at each demanded width."""
    require(0 < nat(n, w))
    full = (1 << w)-1
    if n < w:
        # The external query remains at full width.
        for t in pair:
            require((t[0] == "num" and (t[1] & full) < (1 << n)) or
                    (t[0] == "&" and any(s[0] == "num" and (s[1] & full) < (1 << n)
                                        for s in t[1:])))
    total = 0
    names = {}
    empty = frozenset()

    def charge(size):
        nonlocal total
        total += size
        require(total <= 2_000_000)

    def var(label):
        require(len(names) < 16384)
        return frozenset((names.setdefault(label, len(names)),))

    def write(out, m, v, bits):
        v = (out.get(m, 0)+v) & ((1 << bits)-1)
        if v:
            out[m] = v
        else:
            out.pop(m, None)

    def mix(bits, *pieces):
        out = {}
        for multiplier, p in pieces:
            charge(len(p))
            for m, x in p.items():
                write(out, m, x*multiplier, bits)
            require(len(out) <= 20000)
        return out

    def product(a, b, bits):
        charge(len(a)*len(b))
        out = {}
        for x, c in a.items():
            for y, d in b.items():
                write(out, x | y, c*d, bits)
                require(len(out) <= 20000)
        return out

    def digit(p, i):
        charge(len(p))
        h = 1 << i
        # Expand known zero, positive literal, or a single digit with no carry.
        if sum(c % h for c in p.values()) < h:
            high = [m for m, c in p.items() if c & h]
            if len(high) < 2:
                return {high[0]: 1} if high else {}
        row = frozenset((m, c % (2*h)) for m, c in p.items() if c % (2*h))
        return {var(("digit", i, row)): 1}

    def unwrapped(p, r):
        # Try two integer representatives. If the entire range is inside
        # [0,2^r), the polynomial also denotes an ordinary unsigned value.
        m = 1 << r
        if sum(p.values()) < m:
            return p
        adjusted = {k: (v-m if k and v >= m//2 else v) for k, v in p.items()}
        lo = adjusted.get(empty, 0)+sum(min(0, c) for k, c in adjusted.items() if k)
        if lo >= 0 and sum(max(0, c) for c in adjusted.values()) < m:
            return adjusted
        return None

    def widen(p, r, bits):
        if r == bits:
            return p
        rep = unwrapped(p, r)
        if rep is not None:
            return mix(bits, (1, rep))
        return mix(bits, *((1 << i, digit(p, i)) for i in range(r)))

    def upper(p):
        q = unwrapped(p, w)
        return full if q is None else sum(max(0, c) for c in q.values())

    def divide(p, k, bits):
        # p has precision k+bits. Only the carry of the residue map is opaque.
        div = 1 << k
        rem = frozenset((m, c % div) for m, c in p.items() if c % div)
        out = {m: c // div for m, c in p.items() if c >= div}
        bound = sum(x for _, x in rem) // div
        for i in range(min(bits, bound.bit_length())):
            write(out, var(("carry", k, rem, i)), 1 << i, bits)
        return out

    @lru_cache(None)
    def reduced(t, bits):
        require(0 < bits <= w)
        tag, a = t[:2]
        m = (1 << bits)-1
        if tag == "id":
            return {var(("input", a, i)): 1 << i for i in range(bits)}
        if tag == "num":
            return {empty: a & m} if a & m else {}
        if tag in ("~", "minus"):
            return mix(bits, (-1, reduced(a, bits)), (-1 if tag == "~" else 0, {empty: 1}))
        b = t[2]
        if tag == "<<":
            k = b[1]
            return {} if k >= bits else mix(bits, (1 << k, reduced(a, bits-k)))
        if tag == ">>":
            k = b[1]
            if k >= w:
                return {}
            if a[0] == "*" and upper(reduced(a[1], w))*upper(reduced(a[2], w)) < 1 << k:
                return {}
            r = min(w-k, bits)
            return widen(divide(reduced(a, r+k), k, r), r, bits)
        if tag == "**":
            out = {empty: 1}
            for _ in range(b[1]):
                out = product(out, reduced(a, bits), bits)
            return out
        if tag == "&":
            for x, lit in ((a, b), (b, a)):
                if lit[0] != "num":
                    continue
                v = lit[1] & m
                if not v:
                    return {}
                if v == m:
                    return reduced(x, bits)
                for low in (v, v ^ m):
                    if (low & (low+1)) == 0:
                        k = low.bit_length()
                        small = widen(reduced(x, k), k, bits)
                        return (small if v == low else
                                mix(bits, (1, reduced(x, bits)), (-1, small)))
        p, q = reduced(a, bits), reduced(b, bits)
        if tag == "*":
            return product(p, q, bits)
        if tag in ("+", "-"):
            return mix(bits, (1, p), (1 if tag == "+" else -1, q))
        if tag == "&":
            return mix(bits, *((1 << i, product(digit(p, i), digit(q, i), bits))
                               for i in range(bits)))
        require(tag in ("|", "^"))
        meet = reduced(("&", a, b), bits)
        return mix(bits, (1, p), (1, q), (-1 if tag == "|" else -2, meet))

    require(reduced(pair[0], n) == reduced(pair[1], n))


def complete(pair, w, ids, proposal):
    """Prove dependence on active input bits, then evaluate their entire cube."""
    require(type(proposal) is dict and set(proposal) == ids)
    allowed = {s: decimal(v, w) for s, v in proposal.items()}
    mask = (1 << w)-1
    depth = sum(m.bit_count() for m in allowed.values())
    require(depth <= 16)

    def dependency(t, bits):
        op, a = t[:2]
        if not bits or op == "num":
            return
        if op == "id":
            require((bits & ~allowed[a]) == 0)
            return
        if op in ("<<", ">>"):
            k = t[2][1]
            if k < w:
                dependency(a, bits >> k if op == "<<" else (bits << k) & mask)
            return
        if op in ("+", "-", "*", "**", "minus"):
            bits = (1 << bits.bit_length())-1
        if op == "**":
            if t[2][1]:
                dependency(a, bits)
        elif op in ("~", "minus"):
            dependency(a, bits)
        else:
            for x, y in (t[1:], t[1:][::-1]):
                part = bits
                if y[0] == "num" and op in ("&", "|"):
                    part &= y[1] if op == "&" else ~y[1]
                dependency(x, part)

    for tree in pair:
        dependency(tree, mask)

    # Compile into a topologically ordered evaluation list, with no eval().
    code, order = [], {}
    def compile_term(t):
        if t not in order:
            op, a = t[:2]
            if op == "num":
                inst = ("num", a & mask, 0)
            elif op == "id":
                inst = ("id", a, 0)
            elif op in ("minus", "~"):
                inst = (op, compile_term(a), 0)
            elif op in ("<<", ">>", "**"):
                inst = (op, compile_term(a), t[2][1])
            else:
                inst = (op, compile_term(a), compile_term(t[2]))
            order[t] = len(code)
            code.append(inst)
        return order[t]

    left, right = map(compile_term, pair)
    require((len(code) << depth) <= 32_000_000)
    positions = [(key, 1 << i) for key in sorted(ids) for i in range(w)
                 if (allowed[key] >> i) & 1]
    values = [0]*len(code)
    words = dict.fromkeys(ids, 0)
    for state in range(1 << depth):
        if state:  # Gray order
            name, bit = positions[(state & -state).bit_length()-1]
            words[name] ^= bit
        for j, (op, i, k) in enumerate(code):
            if op == "num":
                z = i
            elif op == "id":
                z = words[i]
            elif op == "&":
                z = values[i] & values[k]
            elif op == "^":
                z = values[i] ^ values[k]
            elif op == "|":
                z = values[i] | values[k]
            elif op == "+":
                z = values[i]+values[k]
            elif op == "-":
                z = values[i]-values[k]
            elif op == "*":
                z = values[i]*values[k]
            elif op == "**":
                z = pow(values[i], k, mask+1)
            elif op == ">>":
                z = values[i] >> k if k < w else 0
            elif op == "<<":
                z = values[i] << k if k < w else 0
            elif op == "minus":
                z = -values[i]
            else:
                require(op == "~")
                z = ~values[i]
            values[j] = z & mask
        require(values[left] == values[right])


def verify(left, right, width, certificate):
    try:
        c = certificate
        require(type(c) is dict)
        if c["format"] in ("word-shift-1", "word-window-1"):
            return earlier(left, right, width, c)
        require(c["format"] == "word-precision-1" and c["left"] == left and c["right"] == right
                and type(c["width"]) is int and c["width"] == width)
        pair, _, ids = prepare(left, right, width, False)
        keys = {"format", "left", "right", "width", "rule"}
        if c["rule"] == "projection":
            require(set(c) == keys | {"precision"})
            projection(pair, width, c["precision"])
        else:
            require(c["rule"] == "domain" and set(c) == keys | {"active"})
            complete(pair, width, ids, c["active"])
        return True
    except (ArithmeticError, LookupError, TypeError, ValueError, RuntimeError, StopIteration):
        return False


def stream():
    for line in sys.stdin:
        try:
            r = json.loads(line)
            query = r["left"], r["right"], r["width"]
            require(("assignment" in r) != ("certificate" in r))
            ok = (counterexample(*query, r["assignment"]) if "assignment" in r
                  else verify(*query, r["certificate"]))
        except (KeyError, ValueError, TypeError, RecursionError):
            ok = False
        print("VERIFIED" if ok else "REJECTED", flush=True)


if __name__ == "__main__":
    if sys.argv[1:] == ["--jsonl"]:
        stream()
        sys.exit(0)
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--left", required=True)
    ap.add_argument("--right", required=True)
    ap.add_argument("--width", type=int, required=True)
    ap.add_argument("--cert", type=Path, required=True)
    a = ap.parse_args()
    try:
        valid = verify(a.left, a.right, a.width, json.loads(a.cert.read_text("utf-8")))
    except (OSError, ValueError, RecursionError):
        valid = False
    print("VERIFIED" if valid else "REJECTED")
    sys.exit(0 if valid else 1)
