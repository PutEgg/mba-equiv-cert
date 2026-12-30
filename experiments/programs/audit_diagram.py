"""Finite cross-check of both diagram consumers against explicit trace rows.

The oracle computes all legal traces as integers and enumerates every
coefficient column. No diagram or modular row reduction is used for this
reference cardinality.
"""
from collections import Counter
from copy import deepcopy
from itertools import product
import subprocess
import sys

from .audit_barrel import example, OP, FLAGS
from .diagram_sets import affine, diagram
from .ir import Body, lit
from .lower import concrete
from .run import ROOT, dumps
from .runtime import read
from .runtime_check import check
from tools.verify_diagram_set import upper_bound, widths


def benchmarks():
    for w in (2, 3):
        for op in OP:
            if op in ("fshl", "fshr", "select") and w == 3:
                continue
            for flags in ([], *[[f] for f in FLAGS.get(op, ())]):
                yield example(w, op, flags)
        for op in ("and", "or", "xor", "mul", "shl"):
            for k in range(w if op == "shl" else 1 << w):
                yield dict(widths=[w], ops=[[op, w, ["%a0", str(k)], [], 0]], ret=[w, "%t0"])
    for op in ("lshr", "ashr", "shl"):
        # A narrowing cast after a runtime shift.
        yield dict(widths=[2, 2], ops=[[op, 2, ["%a0", "%a1"], [], 0],
                                      ["trunc", 2, ["%t0"], [], 1]], ret=[1, "%t1"])
        # The word carrying the count is shared with a sum.
        yield dict(widths=[2, 2], ops=[["add", 2, ["%a0", "%a1"], ["nuw"], 0],
                                      [op, 2, ["%t0", "%a1"], [], 0]], ret=[2, "%t1"])
    # Two runtime counts and an exact shift on the first intermediate value.
    yield dict(widths=[2, 2, 2], ops=[["lshr", 2, ["%a0", "%a1"], [], 0],
                                     ["lshr", 2, ["%t0", "%a2"], ["exact"], 0]], ret=[2, "%t1"])


def explicit(p):
    prog = read(p)
    complete = {}
    for xs in product(*(range(1 << n) for n in p["widths"])):
        env = {t[0]: x for t, x in zip(prog.params, xs, strict=True)}
        trace = [1, *xs]
        for j, (name, ins) in enumerate(prog.ops):
            if ins.op in ("shl", "lshr", "ashr"):
                count = ins.args[1]
                k = env[count] if count.startswith("%") else lit(count, ins.w)
                if k >= ins.w:
                    break
            cut = Body(prog.params, prog.ops[:j+1], (ins.result, name))
            value, guards = concrete(cut, xs)
            if any(guards):
                break
            env[name] = value
            trace.append(value)
        else:
            complete[xs] = trace
    return complete


def cardinality(traces, w):
    m = 1 << w
    d = len(traces[0])
    evaluations = set()
    for c in product(range(m), repeat=d):
        evaluations.add(bytes(sum(x*y for x, y in zip(c, r, strict=True)) % m for r in traces))
    return m**d, len(evaluations)


def verify_claim(truth, p, c, stats):
    w = widths(p)[1]
    rows = [truth[tuple(map(int, x))] for x in c["points"]]
    total, card = cardinality(list(truth.values()), w)
    _, part = cardinality(rows, w)
    check(part == card == 1 << stats["log_card"], "wrong number of evaluations")
    check(card <= 1 << upper_bound(p), "bad upper bound")
    return total


def challenge(p, c):
    def item(data, ok):
        return (dumps(dict(program=p, certificate=data)), ok)
    yield item(c, True)
    broken = deepcopy(c)
    broken["separators"][0][0] = str((int(broken["separators"][0][0])+1) % (1 << widths(p)[1]))
    yield item(broken, False)
    drop = deepcopy(c)
    drop["points"].pop()
    for row in drop["separators"]:
        row.pop()
    yield item(drop, False)
    if "order" in c:
        yield item(dict(c, order=c["order"][:-1]), False)
        yield item(dict(c, site=len(p["ops"])), False)
        yield item(dict(c, split=len(c["order"])+1), False)


def main():
    counts = Counter()
    corpus = []
    for p in benchmarks():
        truth = explicit(p)
        stats = {}
        c = diagram(p, stats)
        counts.update(cases=1, traces=len(truth), columns=verify_claim(truth, p, c, stats),
                      deficient=int(stats["rank"] < stats["k"]))
        corpus.extend(challenge(p, c))
        h = dict(bound=upper_bound(p))
        a = affine(p, h)
        if a:
            check(stats["k"] == h["k"] and stats["log_card"] == h["log_card"], "inconsistent minima")
            counts.update(triangular=1)
            corpus.extend(challenge(p, a))
    for cmd in ([sys.executable, "-B", "-O", str(ROOT/"tools/verify_diagram_set.py")],
                ["node", str(ROOT/"tools/verify_diagram_set.mjs")]):
        payload = "".join(t+"\n" for t, _ in corpus)
        proc = subprocess.run(cmd, input=payload, text=True, timeout=180, check=True, capture_output=True)
        check(proc.stdout.splitlines() == ["VERIFIED" if ok else "REJECTED" for _, ok in corpus],
              "external verification disagreement")
    counts.update(accepted=sum(ok for _, ok in corpus), rejected=sum(not ok for _, ok in corpus))
    print(dict(counts))


if __name__ == "__main__":
    main()
