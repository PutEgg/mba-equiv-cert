#!/usr/bin/env python3
"""Check a claimed minimum set from the query and decoded proof alone."""
from argparse import ArgumentParser
import json
from pathlib import Path
import sys

if __package__:
    from .verify_bridge import check as bridge
    from .verify_precision import verify as equality
    from .verify_shift import require, decimal, prepare
else:
    from verify_bridge import check as bridge
    from verify_precision import verify as equality
    from verify_shift import require, decimal, prepare


def invertible(rows):
    # Odd determinant. Eliminate the binary matrix by columns.
    a = [[v % 2 for v in r] for r in rows]
    for i in range(len(a)):
        j = next(k for k in range(i, len(a)) if a[k][i])
        a[i], a[j] = a[j], a[i]
        for r in a[i+1:]:
            if r[i]:
                for k in range(i, len(r)):
                    r[k] ^= a[i][k]


def check(words, width, c):
    require(type(words) is list and 1 <= len(words) <= 64 and type(c) is dict)
    keys = {"format", "words", "width", "points", "separators", "p", "q", "exponents", "proofs"}
    require(set(c) in (keys, keys | {"mix"}))
    require(c["format"] == "affine-minimum-1" and c["words"] == words and
            type(c["width"]) is int and c["width"] == width and type(width) is int)
    parsed = [prepare(x, "0", width, False) for x in words]
    names = sorted(set().union(*(ids for _, _, ids in parsed)))
    require(len(names) <= 32)
    d, n = len(words)+1, len(c["points"])
    require(1 <= n <= d)
    m = 1 << width

    def matrix(tag, a, b):
        z = c[tag]
        require(type(z) is list and len(z) == a and all(type(r) is list and len(r) == b for r in z))
        return [[decimal(x, width) for x in r] for r in z]

    def mul(a, b):
        return [[sum(x*y for x, y in zip(row, col, strict=True)) % m
                 for col in zip(*b, strict=True)] for row in a]

    def run(t, env):
        op, a = t[:2]
        if op == "num":
            return a % m
        if op == "id":
            return env[a]
        x = run(a, env)
        if op in ("minus", "~"):
            return (-x if op == "minus" else ~x) % m
        if op == "**":
            return pow(x, t[2][1], m)
        y = run(t[2], env)
        if op in ("<<", ">>"):
            return 0 if y >= width else (x << y if op == "<<" else x >> y) % m
        return {"+": x+y, "-": x-y, "*": x*y, "&": x & y, "|": x | y, "^": x ^ y}[op] % m

    b = []
    for point in matrix("points", n, len(names)):
        env = dict(zip(names, point, strict=True))
        b.append([1]+[run(pair[0], env) for pair, _, _ in parsed])
    require(mul(b, matrix("separators", d, n)) ==
            [[m//2 if i == j else 0 for j in range(n)] for i in range(n)])
    p, q = matrix("p", n, n), matrix("q", d, d)
    invertible(p)
    invertible(q)
    e = c["exponents"]
    require(type(e) is list and len(e) == n and all(type(x) is int and 0 <= x < width for x in e))
    require(mul(mul(p, b), q) == [[1 << e[i] if i == j else 0 for j in range(d)] for i in range(n)])
    proofs = c["proofs"]
    require(type(proofs) is list)
    a = [[(r[j] << (width-v)) % m for r in q]
         for j, v in enumerate(e+[width]*(d-n)) if v]
    if "mix" in c:
        require(a)
        change = matrix("mix", len(a), len(a))
        invertible(change)
        a = mul(change, a)
    require(len(proofs) == len(a))
    for column, proof in zip(a, proofs, strict=True):
        require(any(column) and type(proof) is dict)
        if proof["format"] == "gate-elimination-1":
            require(set(proof) == {"format", "parity"} and type(proof["parity"]) is bool)
            bridge([pair[0] for pair, _, _ in parsed], column, width, proof["parity"])
            continue
        div = proof["format"] == "divisible-column-1"
        f = min(x & -x for x in column if x) if div else 1
        lhs = "+".join(f"{x//f}*({s})" for x, s in zip(column, ["1", *words], strict=True) if x)
        if div:
            require(f > 1 and set(proof) == {"format", "proof"})
            lhs = f"({lhs})&{m//f-1}"
            proof = proof["proof"]
        require(equality(lhs, "0", width, proof))


def verify(words, width, certificate):
    try:
        check(words, width, certificate)
        return True
    except (ArithmeticError, LookupError, TypeError, ValueError, RuntimeError, StopIteration):
        return False


if __name__ == "__main__":
    if sys.argv[1:] == ["--jsonl"]:
        for line in sys.stdin:
            try:
                r = json.loads(line)
                ok = verify(r["words"], r["width"], r["certificate"])
            except (LookupError, ValueError, TypeError, RecursionError):
                ok = False
            print("VERIFIED" if ok else "REJECTED", flush=True)
        sys.exit(0)
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--width", type=int, required=True)
    ap.add_argument("--cert", type=Path, required=True)
    ap.add_argument("words", nargs="+")
    args = ap.parse_args()
    try:
        result = verify(args.words, args.width, json.loads(args.cert.read_text("utf8")))
    except (ValueError, OSError, RecursionError):
        result = False
    print("VERIFIED" if result else "REJECTED")
    sys.exit(0 if result else 1)
