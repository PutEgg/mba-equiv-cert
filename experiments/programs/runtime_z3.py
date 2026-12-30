"""Symbolic comparator for the runtime-count study, without case splitting."""
from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import json
from pathlib import Path
import resource
import time

import z3 as z
from .extract import lines
from .runtime import read
from .runtime_check import check


def interpret(b, args, mutate=False, *, invalid=None, history=None):
    env = {s: arg for (s, n), arg in zip(b.params, args, strict=True)}
    violations = []
    changed = False

    def get(x, w):
        if x.startswith("%"):
            v = env[x]
            check(v.size() == w, "width mismatch")
            return v
        return z.BitVecVal(int(x), w)

    def resize(v, n):
        return z.ZeroExt(n-v.size(), v) if n >= v.size() else z.Extract(n-1, 0, v)

    for name, t in b.ops:
        n, op = t.w, t.op
        xs = [get(a, w) for a, w in zip(t.args, t.widths(), strict=True)]
        x, y = xs[0], xs[1] if len(xs) >= 2 else None
        if op in ("shl", "ashr", "lshr"):
            if mutate and not changed and op == "lshr" and t.args[1].startswith("%"):
                y = z.URem(y+1, n)
                changed = True
            violations.append(z.UGE(y, n))
            if invalid is not None:
                invalid.append(violations[-1])
            v = (z.LShR(x, y) if op == "lshr" else x >> y if op == "ashr" else x << y)
        elif op in ("trunc", "zext"):
            v = resize(x, t.result)
        elif op == "sext":
            v = z.SignExt(t.result-n, x)
        elif op == "select":
            v = z.If(x == 1, y, xs[2])
        elif op.startswith("cmp_"):
            cmp = {"eq": x == y, "ne": x != y, "ugt": z.UGT(x, y), "ult": z.ULT(x, y),
                   "ule": z.ULE(x, y), "uge": z.UGE(x, y), "sgt": x > y, "slt": x < y,
                   "sle": x <= y, "sge": x >= y}[op[4:]]
            v = z.If(cmp, z.BitVecVal(1, 1), z.BitVecVal(0, 1))
        elif op in ("smin", "smax", "umin", "umax"):
            small = z.ULT(x, y) if op.startswith("u") else x < y
            v = z.If(small, x, y) if op.endswith("min") else z.If(small, y, x)
        elif op in ("fshl", "fshr"):
            count = z.ZeroExt(n, z.URem(xs[2], n))
            full = z.Concat(x, y)
            v = (z.Extract(2*n-1, n, full << count) if op == "fshl" else
                 z.Extract(n-1, 0, z.LShR(full, count)))
        elif op in ("bswap", "bitreverse"):
            stride = 1 if op == "bitreverse" else 8
            parts = [z.Extract(k+stride-1, k, x) for k in range(0, n, stride)]
            v = z.Concat(*parts) if len(parts) > 1 else x
        else:
            v = {"add": x+y, "sub": x-y, "mul": x*y, "and": x & y, "or": x | y, "xor": x ^ y}[op]
        check(t.result == v.size(), "wrong result type")
        for flag in t.flags:
            if flag == "disjoint":
                bad = (x & y) != 0
            elif flag == "nneg":
                bad = x < 0
            elif flag == "exact":
                bad = x != v << y
            elif flag in ("nsw", "nuw"):
                ext = z.SignExt if flag == "nsw" else z.ZeroExt
                a, c = ext(n, x), ext(n, y)
                full = {"add": a+c, "sub": a-c, "mul": a*c, "shl": a << z.ZeroExt(n, y)}[op]
                bad = ext(n, v) != full
            else:
                raise ValueError("flag")
            violations.append(bad)
        env[name] = v
        if history is not None:
            history.append(v)
    check(changed == mutate, "no dynamic logical shift")
    return get(b.ret[1], b.ret[0]), violations


def solve(r):
    resource.setrlimit(resource.RLIMIT_AS, (4 << 30, 4 << 30))
    a, b = read(r["left"]), read(r["right"])
    xs = [z.BitVec("x"+str(i), n) for i, (_, n) in enumerate(a.params)]
    legal = z.ULT(xs[r["parameter"]], r["counts"])
    left, source_bad = interpret(a, xs)
    right, target_bad = interpret(b, xs)
    mutant, _ = interpret(a, xs, True)
    data = dict(id=r["id"])
    for tag, prop in (("value", left != right), ("guard", z.Or(*source_bad, *target_bad)),
                      ("mutant", left != mutant)):
        s = z.SolverFor("QF_BV")
        s.set(timeout=10000)
        s.add(legal, prop)
        start = time.perf_counter_ns()
        result = s.check()
        data[tag+"_us"] = (time.perf_counter_ns()-start)//1000
        data[tag] = 1 if result == z.unsat else -1 if result == z.sat else 2
        if result == z.sat:
            data[tag+"_point"] = [s.model().eval(x, model_completion=True).as_long() for x in xs]
    return data


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("inputs", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("--jobs", type=int, default=4)
    args = parser.parse_args()
    with ProcessPoolExecutor(max_workers=args.jobs) as pool:
        rows = list(pool.map(solve, map(json.loads, args.inputs.read_text().splitlines())))
    lines(args.out, rows)
    print(z.get_version_string(), {k: dict(Counter(r[k] for r in rows)) for k in ("value", "guard", "mutant")})
