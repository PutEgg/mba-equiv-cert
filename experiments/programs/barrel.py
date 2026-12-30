"""Full-width symbolic arm for E. No restriction on input or count dependencies."""
from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import json
from pathlib import Path
import resource
import signal
import subprocess
import sys
import time

from .extract import fingerprint, lines
from .lower import concrete
from .run import ROOT, dumps
from .runtime import read, symbol
from .runtime_check import alarm, check, LIMIT
from tools.verify_barrel import diagram, Limit


def orders(p):
    dependencies = {f"%a{i}": {i} for i in range(len(p["widths"]))}
    priority = set()
    for j, (_, z) in enumerate(read(p).ops):
        dependencies[f"%t{j}"] = set().union(*(dependencies.get(v, set()) for v in z.args))
        if symbol(z):
            priority.update(dependencies[z.args[-1]])
    ns = p["widths"]
    flat = [[i, j] for i, n in enumerate(ns) for j in range(n)]
    planes = sorted(flat, key=lambda t: t[1])
    preferred = sorted(planes, key=lambda t: t[0] not in priority)
    seen = []
    for proposal in [preferred, planes, flat, list(reversed(preferred))]:
        if proposal not in seen:
            seen.append(proposal)
            yield proposal, 0
            if proposal is preferred and priority and len(priority) < len(ns):
                yield proposal, min(6, sum(ns[i] for i in priority))


def points(ns):
    for pattern in (0, -1, 1, -2, 2, 3, 7, 15, 31, 63, 0xaaaaaaaaaaaaaaaa, 0x5555555555555555):
        yield [str(pattern % (1 << n)) for n in ns]
    for i, w in enumerate(ns):
        for value in (1 << (w-1), (1 << w)-1):
            for rest in (0, 1, 3, 7):
                yield [str(value if j == i else rest % (1 << n)) for j, n in enumerate(ns)]


def check_order(a, b, order, split):
    live = unsafe = False
    total = 0
    for k in range(1 << split):
        d, here, bad, neq = diagram(a, b, order, fixed=k, split=split)
        total += len(d.nodes)
        live |= bool(here)
        unsafe |= bool(bad)
        d.ite.cache_clear()
        del d.ite
        if neq:
            vals = list(map(int, d.witness(neq, a["widths"])))
            for u, (i, bit) in enumerate(order[:split]):
                vals[i] |= ((k >> u) & 1) << bit
            return total, live, unsafe, list(map(str, vals))
    return total, live, unsafe, None


def point_record(a, b, point):
    x, y = read(a), read(b)
    v, g = concrete(x, list(map(int, point)))
    u, h = concrete(y, list(map(int, point)))
    check(v != u and not any(g+h), "bad full-domain witness")
    return dict(left=a, right=b, proof=dict(point=point))


def solve(t):
    signal.signal(signal.SIGALRM, alarm)
    resource.setrlimit(resource.RLIMIT_AS, (4 << 30, 4 << 30))
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    sys.setrecursionlimit(10000)
    a, b = t["left"], t["right"]
    row = dict(id=t["id"], status=0, reason="limit", order=0, split=0, nodes=0, proof="")
    msg = None
    start = time.perf_counter_ns()
    try:
        signal.setitimer(signal.ITIMER_REAL, LIMIT)
        if t["track"] in ("inventory", "optimized"):
            for point in points(a["widths"]):
                d, _, _, diff = diagram(a, b, [], point)
                d.ite.cache_clear()
                del d.ite
                if diff:
                    msg = point_record(a, b, point)
                    row.update(status=-1, reason="")
                    break
        for index, (order, split) in enumerate(orders(a), 1):
            if msg:
                break
            try:
                n, live, unsafe, point = check_order(a, b, order, split)
            except (Limit, RecursionError):
                continue
            row.update(order=index, split=split, nodes=n)
            if point is not None:
                msg = point_record(a, b, point)
                row.update(status=-1, reason="")
            elif not live:
                row.update(reason="empty")
            elif unsafe:
                row.update(reason="guard")
            else:
                msg = dict(left=a, right=b, proof=dict(order=order, split=split))
                row.update(status=1, reason="")
            break
    except TimeoutError:
        row.update(status=2, reason="timeout")
        msg = None
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
    row["us"] = (time.perf_counter_ns()-start)//1000
    if msg:
        row["proof"] = fingerprint(msg)
    return row, msg


def compare(r):
    import z3 as z
    from .runtime_z3 import interpret

    resource.setrlimit(resource.RLIMIT_AS, (4 << 30, 4 << 30))
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    a, b = read(r["left"]), read(r["right"])
    xs = [z.BitVec("x"+str(i), n) for i, (_, n) in enumerate(a.params)]
    invalid = []
    x, g = interpret(a, xs, invalid=invalid)
    y, h = interpret(b, xs)
    domain = z.Not(z.Or(*invalid))
    valid = z.Not(z.Or(*g, *h))
    out = dict(id=r["id"])
    for label, claim in (("live", domain), ("unsafe", z.And(domain, z.Not(valid))),
                         ("unequal", z.And(valid, x != y))):
        s = z.SolverFor("QF_BV")
        s.set(timeout=10000)
        s.add(claim)
        start = time.perf_counter_ns()
        result = s.check()
        out[label+"_us"] = (time.perf_counter_ns()-start)//1000
        out[label] = 1 if result == z.sat else 0 if result == z.unsat else 2
    out["status"] = (-1 if out["unequal"] == 1 else
                     1 if out["live"] == 1 and out["unsafe"] == out["unequal"] == 0 else 0)
    return out


def run(args):
    rows = list(map(json.loads, args.inputs.read_text().splitlines()))
    args.output.mkdir(exist_ok=False, parents=True)
    with ProcessPoolExecutor(args.jobs) as p:
        items = list(p.map(solve, rows))
    data = [q for q, _ in items]
    print("orders", Counter((r["status"], r["reason"]) for r in data), flush=True)
    lines(args.output/"raw.jsonl", data)
    with ProcessPoolExecutor(args.jobs) as p:
        reference = list(p.map(compare, rows))
    lines(args.output/"z3.jsonl", reference)
    print("symbolic", Counter(r["status"] for r in reference), flush=True)
    for rec, ref in zip(data, reference, strict=True):
        check(rec["id"] == ref["id"], "misaligned comparison")
        if rec["status"] in (-1, 1) and ref["status"] in (-1, 1):
            check(rec["status"] == ref["status"], "symbolic disagreement")
    index = [i for i, (_, m) in enumerate(items) if m]
    lines(args.output/"objects.jsonl", (items[i][1] for i in index))
    for label, cmd in (("python", [sys.executable, "-B", "-O", str(ROOT/"tools/verify_barrel.py")]),
                       ("js", ["node", str(ROOT/"tools/verify_barrel.mjs")])):
        for rec in data:
            rec[label] = 0
        for j in range(0, len(index), 20):
            subset = index[j:j+20]
            text = "".join(dumps(items[i][1])+"\n" for i in subset)
            proc = subprocess.run(cmd, input=text, text=True, capture_output=True, timeout=240,
                                  check=True)
            for i, status in zip(subset, proc.stdout.splitlines(), strict=True):
                data[i][label] = int(status == "VERIFIED")
    for rec in data:
        if rec["status"] in (-1, 1) and rec["python"]*rec["js"] != 1:
            rec.update(status=4, reason="replay")
    lines(args.output/"status.jsonl", data)
    print("after replay", Counter(r["status"] for r in data), flush=True)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("inputs", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--jobs", type=int, default=4)
    run(parser.parse_args())
