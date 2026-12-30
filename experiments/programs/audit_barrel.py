"""Small exhaustive checks of typed shift, arithmetic and status propagation."""
from collections import Counter
from itertools import product
import subprocess
import sys

from .ir import Inst
from .runtime import read
from .lower import concrete
from .runtime_check import check
from .run import ROOT, dumps
from tools.verify_barrel import Diagram, execute

OP = ("add", "sub", "mul", "and", "xor", "or", "lshr", "ashr", "shl", "trunc", "sext", "zext",
      "select", "umin", "smin", "umax", "smax", "fshl", "fshr", "bitreverse",
      *("cmp_"+p for p in ("eq", "ne", "ult", "ule", "ugt", "uge", "slt", "sle", "sgt", "sge")))
FLAGS = {**{x: ("nsw", "nuw") for x in ("add", "sub", "mul", "shl")},
         "zext": ("nneg",), "or": ("disjoint",), "ashr": ("exact",), "lshr": ("exact",)}


def example(n, op, flags=()):
    k = 1 if op in ("bswap", "bitreverse", "trunc", "sext", "zext") else (
        3 if op in ("select", "fshl", "fshr") else 2)
    dest = 1 if op.startswith("cmp_") else (n-1 if op == "trunc" else
                                           n+1 if op in ("sext", "zext") else 0)
    z = Inst(op, n, tuple("%a"+str(i) for i in range(k)), tuple(flags), dest)
    return dict(widths=list(z.widths()), ops=[[op, n, list(z.args), list(flags), dest]],
                ret=[z.result, "%t0"])


def project(d, node, point):
    while node > 1:
        t, low, high = d.nodes[node]
        i, j = d.order[t]
        node = high if point[i] >> j & 1 else low
    return node


def probe(data):
    n = data["ret"][0]
    ws = data["widths"]
    order = [[i, k] for k in range(max(ws)) for i, w in enumerate(ws) if k < w]
    d = Diagram(order)
    v = {tuple(t): d.intern(i, 0, 1) for i, t in enumerate(order)}
    xs = [tuple(v[i, j] for j in range(w)) for i, w in enumerate(ws)]
    body = read(data)
    output, legal, guards = execute(d, data, xs)
    _, inst = body.ops[0]
    for point in product(*(range(1 << w) for w in ws)):
        value, bad = concrete(body, point)
        allowed = int(inst.op not in ("lshr", "ashr", "shl") or point[1] < inst.w)
        check(project(d, legal, point) == allowed, "legality")
        if allowed:
            check(project(d, guards, point) == int(not any(bad)), "flags")
            y = sum(project(d, t, point) << i for i, t in enumerate(output))
            check(y == value, "semantic disagreement")
        # The second implementation must refute exactly the perturbed legal values.
        for diff in (0, 1):
            r = dict(widths=ws, ops=[], ret=[n, str(value ^ diff)])
            evidence = dict(point=list(map(str, point)))
            yield dict(left=data, right=r, proof=evidence), bool(diff and allowed and not any(bad))
    d.ite.cache_clear()


def tests(widths):
    for n in widths:
        for op in OP:
            if n == 1 and op == "trunc":
                continue
            yield from probe(example(n, op))
            for mark in FLAGS.get(op, ()):
                yield from probe(example(n, op, [mark]))
    for n in (8, 16):
        yield from probe(example(n, "bswap"))


def run():
    messages, result = [], Counter()

    def flush():
        raw = "".join(dumps(x)+"\n" for x, _ in messages)
        for cmd in ([sys.executable, "-O", "-B", str(ROOT/"tools/verify_barrel.py")],
                    ["node", str(ROOT/"tools/verify_barrel.mjs")]):
            child = subprocess.run(cmd, input=raw, text=True, capture_output=True, check=True, timeout=180)
            check(child.stdout.splitlines() == ["VERIFIED" if ok else "REJECTED"
                                                for _, ok in messages], "point verification")
        messages.clear()

    for item in tests(range(1, 5)):
        messages.append(item)
        result[item[1]] += 1
        if len(messages) == 40000:
            flush()
    if messages:
        flush()
    print(sum(result.values())//2, "input/operation cases")
    print(result[True], "witnesses accepted and", result[False], "rejected in each consumer")


if __name__ == "__main__":
    run()
