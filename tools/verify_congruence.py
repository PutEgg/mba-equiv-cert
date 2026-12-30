#!/usr/bin/env python3
"""Positive-only proof by affine word congruence and common multiplication cuts.

This is a verifier of caller-supplied, unflagged typed programs. A proof
cannot supply a normal form, a guard assumption or a rewritten program.
"""
import json
import sys

if __package__:
    from .verify_barrel import bits, constant, Diagram, execute, numeral, require, verify as replay
else:
    from verify_barrel import bits, constant, Diagram, execute, numeral, require, verify as replay


def genuine(p, point):
    ns = p["widths"]
    require(type(ns) is list and type(point) is list and 1 <= len(ns) == len(point) <= 12)
    xs = [constant(bits(w), numeral(t, w)) for w, t in zip(ns, point, strict=True)]
    d = Diagram([])
    _, live, safe = execute(d, p, xs)
    d.ite.cache_clear()
    del d.ite
    require(live == safe == 1 and not any(z[3] for z in p["ops"]))


def normalize(p, symbols, project=False):
    def atom(key):
        return ((symbols.setdefault(key, len(symbols)+1), 1),)

    words = {f"%a{i}": atom(("arg", n, i)) for i, n in enumerate(p["widths"])}
    sign, negative = {}, {}
    terms, counts = [], set()

    def ref(t):
        return words[t] if t.startswith("%") else ((0, int(t)),) if int(t) else ()

    def scale(a, coefficient, n, b=()):
        out = dict(b)
        for i, v in a:
            out[i] = (out.get(i, 0)+v*coefficient) % (1 << n)
        return tuple(sorted((i, v) for i, v in out.items() if v))

    for j, (op, n, ts, _, dest) in enumerate(p["ops"]):
        dst = "%t"+str(j)
        args = tuple(map(ref, ts))
        if op in ("lshr", "ashr", "shl") and ts[1].startswith("%"):
            counts.add((n, args[1]))
        # Optional post-G rules. Truncation commutes with the modular
        # arithmetic above it. A zero extension must be a fresh atom.
        mask = (1 << n)-1
        literal = next((i for i, t in enumerate(ts) if not t.startswith("%")), None)
        value = None if literal is None else int(ts[literal])
        if project and op == "trunc":
            form = scale(args[0], 1, dest)
        elif project and op == "zext":
            form = atom(("lift", n, dest, args[0]))
        elif project and op == "shl" and literal == 0 and ts[1].startswith("%"):
            form = scale(atom(("unitPower", n, args[1])), value, n)
            if value == mask:
                negative[dst] = (n, args[1])
        elif project and op == "ashr" and negative.get(ts[0]) == (n, args[1]):
            form = ((0, mask),)
        elif project and op == "xor" and value == mask:
            form = scale(args[1-literal], -1, n, ((0, mask),))
        elif project and op == "cmp_eq" and args[0] == args[1]:
            form = ((0, 1),)
        elif project and op == "and" and args[0] == args[1]:
            form = args[0]
        elif project and op == "and" and ((0, mask),) in args:
            form = args[1-args.index(((0, mask),))]
        elif project and op == "and" and value and (value & (value+1)) == 0:
            m = value.bit_length()
            form = atom(("lift", m, n, scale(args[1-literal], 1, m)))
        elif op in ("add", "sub"):
            form = scale(args[1], 1 if op == "add" else -1, n, args[0])
        elif op == "mul" and not ts[0].startswith("%"):
            form = scale(args[1], int(ts[0]), n)
        elif op == "mul" and not ts[1].startswith("%"):
            form = scale(args[0], int(ts[1]), n)
        elif op == "shl" and not ts[1].startswith("%"):
            form = scale(args[0], 1 << int(ts[1]), n)
        else:
            if op == "ashr" and ts[1] == str(n-1):
                sign[dst] = args[0]
            if op == "and":
                for i in (0, 1):
                    if ts[i] in sign and sign[ts[i]] == args[1-i]:
                        op, args = "smin", (args[1-i], ())
                        break
            form = atom((op, n, dest, args))
        words[dst] = form
        terms.append((dest or n, form))
    return terms, counts, ref(p["ret"][1])


def inspect(a, b, point, project=False):
    genuine(a, point)
    genuine(b, point)
    require(a["widths"] == b["widths"] and a["ret"][0] == b["ret"][0])
    symbols = {}
    l, g, u = normalize(a, symbols, project)
    r, h, v = normalize(b, symbols, project)
    return u == v and h <= g, l, r


def relax(a, b, left, right, cuts):
    require(type(cuts) is list and 1 <= len(cuts) <= 12-len(a["widths"]))
    pa, pb = list(a["ops"]), list(b["ops"])
    ns = list(a["widths"])
    for pair in cuts:
        require(type(pair) is list and len(pair) == 2)
        i, j = pair
        require(type(i) is int and type(j) is int and 0 <= i < len(pa) and 0 <= j < len(pb))
        require(pa[i][0] == pb[j][0] == "mul" and left[i] == right[j])
        n = left[i][0]
        pa[i] = pb[j] = ["or", n, ["%a"+str(len(ns)), "0"], [], 0]
        ns.append(n)
    return dict(a, widths=ns, ops=pa), dict(b, widths=ns, ops=pb)


def verify(left, right, proof):
    try:
        require(type(proof) is dict)
        if set(proof) == {"point", "projection"}:
            require(proof["projection"] is True)
            return inspect(left, right, proof["point"], project=True)[0]
        equal, l, r = inspect(left, right, proof["point"])
        if set(proof) == {"point"}:
            return equal
        require(set(proof) == {"point", "order", "split", "cuts"})
        x, y = relax(left, right, l, r, proof["cuts"])
        return replay(x, y, {"order": proof["order"], "split": proof["split"]})
    except Exception:
        return False


if __name__ == "__main__":
    sys.setrecursionlimit(10000)
    for line in sys.stdin:
        try:
            r = json.loads(line)
            ok = type(r) is dict and set(r) == {"left", "right", "proof"} and verify(**r)
        except Exception:
            ok = False
        print("VERIFIED" if ok else "REJECTED", flush=True)
