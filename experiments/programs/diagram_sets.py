"""Exploratory. Minimum global sets for source traces in D and E."""
from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import csv
from hashlib import sha256
import itertools
import json
from pathlib import Path
import resource
import signal
import subprocess
import sys
import time

from experiments.check_sets import separators
from tools.verify_diagram_set import upper_bound, at, generators, span, widths
from tools.verify_barrel import Limit
from .barrel import orders
from .domain import candidates
from .run import ROOT, dumps
from .runtime_check import alarm, check


def strings(m):
    return [[str(x) for x in row] for row in m]


def affine(p, record):
    ns, w = widths(p)
    rows = []
    if len(ns) > 5:
        return None
    grid = itertools.product(*[range(min(4, 1 << n)) for n in ns])
    axes = ([x if i == j else 0 for j in range(len(ns))]
            for i, n in enumerate(ns) for x in [(1 << n)-1, *(1 << j for j in range(n))])
    for t in itertools.chain(grid, axes):
        try:
            r = at(p, list(map(str, t)))
        except ValueError:
            continue
        rows.append(r)
        chosen, log_card = generators(rows, w)
        rows = [rows[i] for i in chosen]
        if log_card == record["bound"]:
            record.update(k=len(rows), rank=generators(rows, 1)[1], log_card=log_card)
            return dict(points=strings(r[1:1+len(ns)] for r in rows),
                        separators=strings(separators(rows, w)))
    return None

def diagram(p, row):
    n, _, site = min(candidates(p), default=(min(6, sum(p["widths"])), 0, -1))
    order = next(iter(orders(p)))[0]
    _, w = widths(p)
    row.update(split=n, site=site)
    points, b, size, stats = span(p, order, n, site)
    row.update(k=len(b), rank=generators(b, 1)[1], log_card=size,
               live=sum(t[3] > 0 for t in stats), peak_nodes=max(t[0] for t in stats),
               layer=max(t[1] for t in stats), suffix=max(t[2] for t in stats),
               local=sum(t[3] for t in stats))
    return dict(order=order, split=n, site=site, points=strings(points),
                separators=strings(separators(b, w)))


def attempt(task):
    directory, group, item, mode = task
    signal.signal(signal.SIGALRM, alarm)
    resource.setrlimit(resource.RLIMIT_AS, (4 << 30, 4 << 30))
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    sys.setrecursionlimit(10000)
    p = item["left"]
    ns, w = widths(p)
    d = 1+len(ns)+len(p["ops"])
    row = dict(group=group, id=item["id"], method=mode, w=w, d=d, bound=upper_bound(p),
               split=0, site=-1, live=0, peak_nodes=0, layer=0, suffix=0, local=0,
               k=0, rank=0, log_card=0, status="miss", payload="", size=0,
               us=0, python_us=0, node_us=0)
    c = None
    start = time.perf_counter_ns()
    try:
        signal.setitimer(signal.ITIMER_REAL, 90)
        if mode == "affine":
            c = affine(p, row)
        else:
            c = diagram(p, row)
    except TimeoutError:
        row["status"] = "timeout"
    except (MemoryError, ValueError, RecursionError, Limit):
        row["status"] = "budget"
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
        row["us"] = (time.perf_counter_ns()-start)//1000
    if c is not None:
        data = (dumps(dict(program=p, certificate=c))+"\n").encode()
        (directory/(item["id"]+"-"+mode+".jsonl")).write_bytes(data)
        row.update(payload=sha256(data).hexdigest(), size=len(data), status="accepted")
        for lang, cmd in (("python", [sys.executable, "-B", "-O", str(ROOT/"tools/verify_diagram_set.py")]),
                          ("node", ["node", str(ROOT/"tools/verify_diagram_set.mjs")])):
            t = time.perf_counter_ns()
            try:
                proc = subprocess.run(cmd, input=data, capture_output=True, timeout=180)
                if proc.returncode or proc.stdout != b"VERIFIED\n":
                    row.update(status="replay")
            except subprocess.TimeoutExpired:
                row.update(status="replaytime")
            row[lang+"_us"] = (time.perf_counter_ns()-t)//1000
    print(group, item["id"][:8], mode, row["status"], row["k"], row["rank"],
          row["local"], row["us"], row["node_us"], flush=True)
    return row


def run(args):
    args.output.mkdir(exist_ok=False, parents=True)
    tasks = []
    pairs = (("control", args.e), ("optimization", args.d)) if args.field else (("E", args.e), ("D", args.d))
    for group, path in pairs:
        for item in map(json.loads, path.read_text().splitlines()):
            for mode in ("affine", "diagram"):
                tasks.append((args.output, group, item, mode))
    with ProcessPoolExecutor(args.jobs) as pool:
        rows = list(pool.map(attempt, tasks))
    print(Counter((r["group"], r["method"], r["status"]) for r in rows))
    for x, y in zip(rows[::2], rows[1::2], strict=True):
        if x["status"] == y["status"] == "accepted":
            check(all(x[k] == y[k] for k in ("id", "k", "rank", "log_card")), "different minima")
    with (args.output/"diagram.csv").open("x", encoding="ascii", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=list(rows[0]), lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("d", type=Path, help="runtime-D/inputs.jsonl")
    ap.add_argument("e", type=Path, help="E/runtime/inputs.jsonl")
    ap.add_argument("output", type=Path)
    ap.add_argument("--jobs", type=int, default=2)
    ap.add_argument("--field", action="store_true", help="use F runtime and control input paths")
    run(ap.parse_args())
