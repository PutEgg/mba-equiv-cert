"""Small-domain checks of the LLVM bridge, proof search and two consumers."""
from collections import Counter
from itertools import product
import json
from pathlib import Path
import random
import subprocess

from .ir import ALLOWED, BINARY, Body, Inst
from .lower import concrete, lower, combined_width
from shiftcert.terms import evaluate, parse
from shiftcert.prove import prove
from src.parser import parse_pair
from src.eval_ref import eval_dag_scalar


def primitive(width, op, k):
    n = width
    chosen = ("%x", "%y")
    if op in ("shl", "ashr", "lshr"):
        chosen = ("%x", str(k))
    if op in ("trunc", "sext", "zext", "bitreverse", "bswap"):
        chosen = ("%x",)
    if op.startswith("fsh"):
        chosen += (str(k),)
    if op == "select":
        chosen = ("%c", "%x", "%y")
    target = (1 if op.startswith("cmp_") else n-1 if op == "trunc" else
              n+1 if op in ("sext", "zext") else 0)
    flags = tuple(sorted(ALLOWED.get(op, []))) if op != "zext" else ("nneg",)
    z = Inst(op, n, chosen, flags, target)
    return Body([("%x", n), ("%y", n), ("%c", 1)], [("%z", z)], (z.result, "%z"))


def lowering():
    total = 0
    comps = ["cmp_"+s for s in "eq ne sle sge slt sgt ult ule ugt uge".split()]
    ops = [*BINARY, "sext", "trunc", "zext", "fshl", "fshr", "select", "bitreverse",
           "umax", "umin", "smax", "smin", *comps]
    for n in range(1, 6):
        for op in ops:
            if op == "trunc" and n == 1:
                continue
            for k in (range(n) if op in ("lshr", "ashr", "shl", "fshl", "fshr") else [0]):
                b = primitive(n, op, k)
                w = combined_width(b, b)
                out, obligations = lower(b, w)
                term = parse(out, w)
                check = [parse(g, w) for _, g in obligations]
                for p in product(range(1 << n), range(1 << n), range(2) if op == "select" else [1]):
                    env = dict(zip(("x0", "x1", "x2"), p))
                    got = evaluate(term, env, w), [bool(evaluate(g, env, w)) for g in check]
                    if concrete(b, p) != got:
                        raise ValueError((n, op, k, p, got))
                    total += 1
    return total


def large_widths():
    rng = random.Random(6611)
    total = 0
    for n in (8, 16, 32, 64):
        ops = [*BINARY, "trunc", "fshl", "fshr", "select", "bitreverse", "cmp_sle", "cmp_ugt"]
        if n < 64:
            ops.extend(["zext", "sext"])
        if n % 16 == 0:
            ops.append("bswap")
        for op in ops:
            for k in ([0, 1, n//2, n-1] if op in ("shl", "ashr", "lshr", "fshl", "fshr") else [0]):
                b = primitive(n, op, k)
                if op == "mul" and n == 64:
                    b.ops[0] = ("%z", Inst("mul", n, ("%x", "%y")))
                w = combined_width(b, b)
                word, cond = lower(b, w)
                ts = [parse(s, w) for s in [word]+[s for _, s in cond]]
                points = [0, 1, 2, (1 << n)-1, (1 << (n-1))-1, 1 << (n-1)]
                vectors = list(product(points, points, [0, 1]))
                vectors.extend((rng.getrandbits(w), rng.getrandbits(w), rng.getrandbits(1))
                               for _ in range(32))
                for p in vectors:
                    env = dict(zip(("x0", "x1", "x2"), p))
                    got = evaluate(ts[0], env, w), [bool(evaluate(t, env, w)) for t in ts[1:]]
                    if concrete(b, p) != got:
                        raise ValueError((n, op, k, p, got))
                    total += 1
    return total


def queries(w, rng, count):
    m = (1 << w)-1

    def draw(d):
        if not d or rng.randrange(8) == 0:
            return rng.choice(("x", "y", str(rng.randrange(m+1))))
        op = rng.choice(["+", "-", "*", "~", "&", "|", "^", "<<", ">>"])
        t = draw(d-1)
        if op == "~":
            return "(~"+t+")"
        s = str(rng.randrange(w+1)) if op in (">>", "<<") else draw(d-1)
        return "("+t+op+s+")"

    for i in range(count):
        a, b = draw(3), draw(2)
        k, h = rng.randrange(w), rng.randrange(w+1)
        low = (1 << k)-1
        left = f"({a}>>{k})"
        yield f"({left}<<{k})", f"({a}&{m-low})"
        yield f"(({a}<<{k})>>{k})", f"({a}&{m >> k})"
        yield f"(({a}^{b})>>{h})", f"(({a}>>{h})^({b}>>{h}))"
        yield f"((~{a})>>{k})", f"((~{left})&{m >> k})"
        yield f"(({a}+{b})>>{k})", f"(({a}>>{k})+({b}>>{k}))"
        yield left, f"({a}>>{h})"
        yield f"({a}>>{h})", f"(({b}>>{h})^{1 << (i % w)})"
        yield f"((({a}+{b})&{m-low})+(({a}+{b})&{low}))", f"({b}+{a})"
        yield f"((({a}*{b})+{i})>>{k})", f"(({i}+({b}*{a}))>>{k})"
        yield f"((({a}&3)*({b}&7))>>{k})", f"((({b}&7)*({a}&3))>>{k})"


def differential(trials=32):
    rng = random.Random(873446)
    counts = Counter()
    msgs = []
    for w in range(1, 6):
        for left, right in queries(w, rng, trials):
            a, b, names = parse_pair(left, right)
            truth = True
            for args in product(range(1 << w), repeat=len(names)):
                x = eval_dag_scalar(a, args, w)
                y = eval_dag_scalar(b, args, w)
                truth &= (x == y)
                counts["assignments"] += 1
            counts["pairs"] += 1
            counts["true" if truth else "false"] += 1
            for mode in (None, "plain"):
                result = prove(left, right, w, no_probes=True, only=mode)
                st = result["status"]
                if st == "UNKNOWN":
                    counts["unknown"] += 1
                    continue
                if (st == "PROVED") != truth:
                    raise ValueError((left, right, w, mode, st, truth))
                if st == "REFUTED":
                    p = [int(result["assignment"][name]) for name in names]
                    if eval_dag_scalar(a, p, w) == eval_dag_scalar(b, p, w):
                        raise ValueError("invalid assignment")
                k = result.get("certificate", {}).get("rule", "counterexample")
                counts[("plain_" if mode else "full_")+k] += 1
                msgs.append(json.dumps(dict(left=left, right=right, width=w, **result)))
    checker = Path(__file__).resolve().parents[2]/"tools/verify_shift.mjs"
    run = subprocess.run(["node", str(checker), "--jsonl"], check=True, capture_output=True,
                         input="\n".join(msgs)+"\n", text=True, timeout=120)
    if run.stdout.splitlines() != ["VERIFIED"]*len(msgs):
        raise ValueError("independent replay failed")
    counts["js"] = len(msgs)
    return counts


if __name__ == "__main__":
    print(json.dumps(dict(small_ir=lowering(), large_ir=large_widths(),
                          differential=differential()), sort_keys=True))
