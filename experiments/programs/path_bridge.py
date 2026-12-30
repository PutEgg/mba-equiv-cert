"""Second pass on unproved path comparisons, using two independent consumers."""
from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import csv
from hashlib import sha256
from pathlib import Path
import resource
import signal
import subprocess
import sys
import time

from tools.verify_barrel import Limit
from tools.verify_congruence import inspect, relax

from .barrel import check_order, points
from .path_order import orders
from .post_e import index, read, wire
from .run import ROOT, dumps
from .runtime_check import alarm
from .typed import check


def solve(a, b, project=False):
    for point in points(a["widths"]):
        try:
            same, la, lb = inspect(a, b, point, project)
        except ValueError:
            continue
        break
    else:
        return "unknown", None, 0
    if project:
        if same:
            return "low", dict(point=point, projection=True), 0
        return "unknown", None, 0
    if same:
        return "normal", dict(point=point), 0
    matches = []
    for i, z in enumerate(a["ops"]):
        if z[0] == "mul":
            for j, t in enumerate(b["ops"]):
                if t[0] == "mul" and la[i] == lb[j] and not any(q[1] == j for q in matches):
                    matches.append([i, j])
                    break
    if len(a["widths"])+len(matches) > 12:
        matches = matches[:12-len(a["widths"])]
    for cuts in ([matches, []] if matches else [[]]):
        x, y = relax(a, b, la, lb, cuts) if cuts else (a, b)
        for order in orders(x):
            try:
                total, live, unsafe, witness = check_order(x, y, order, 0)
            except (Limit, RecursionError):
                continue
            if live and not unsafe and witness is None:
                proof = dict(order=order, split=0)
                if cuts:
                    return "cut", dict(proof, point=point, cuts=cuts), total
                return "order", proof, total
            break
    return "unknown", None, 0


def attempt(job):
    tag, t, folder, project = job
    signal.signal(signal.SIGALRM, alarm)
    resource.setrlimit(resource.RLIMIT_AS, (4 << 30, 4 << 30))
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    sys.setrecursionlimit(10000)
    uid = t["id"]
    a, b = t["left"], t["right"]
    row = dict(group=tag, id=uid, method="unknown", nodes=0, cuts=0, size=0,
               payload="", us=0, python_us=0, node_us=0)
    start = time.perf_counter_ns()
    try:
        signal.setitimer(signal.ITIMER_REAL, 60)
        method, proof, nodes = solve(a, b, project)
    except (TimeoutError, Limit, MemoryError, RecursionError):
        method, proof, nodes = "budget", None, 0
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
        row["us"] = (time.perf_counter_ns()-start)//1000
    row["method"] = method
    if proof:
        msg = (dumps(dict(left=a, right=b, proof=proof))+"\n").encode("ascii")
        (folder/(uid+".jsonl")).write_bytes(msg)
        row.update(nodes=nodes, cuts=len(proof.get("cuts", [])), size=len(msg), payload=sha256(msg).hexdigest())
        base = ROOT/"tools"/("verify_barrel" if method == "order" else "verify_congruence")
        for label, cmd in (("python", [sys.executable, "-O", "-B", str(base)+".py"]),
                           ("node", ["node", str(base)+".mjs"])):
            start = time.perf_counter_ns()
            try:
                p = subprocess.run(cmd, input=msg, capture_output=True, timeout=180)
                if p.returncode or p.stdout != b"VERIFIED\n":
                    row["method"] = "rejected"
            except subprocess.TimeoutExpired:
                row["method"] = "timeout"
            row[label+"_us"] = (time.perf_counter_ns()-start)//1000
    print(uid[:8], row["method"], row["nodes"], row["us"], row["node_us"], flush=True)
    return row


def run(args):
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=False)
    path = args.paths
    full = index(path/"full/status.jsonl")
    jobs = [("paths", r, out, args.project) for r in read(path/"inputs.jsonl") if full[r["id"]]["status"] != 1]
    if args.field:
        terms = index(args.field/"literal/terms.jsonl")
        for case in read(args.field/"projection/precision.jsonl"):
            if case["n"] or case["status"] == 1:
                continue
            uid = case["id"]
            q = terms[uid]
            t = dict(id=uid, left=wire(q["lhs"]), right=wire(q["rhs"]))
            jobs.append(("literal", t, out, args.project))
    with ProcessPoolExecutor(args.jobs) as pool:
        results = list(pool.map(attempt, jobs))
    fields = "group id method nodes cuts size payload us python_us node_us".split()
    with (out/"bridge.csv").open("x", encoding="ascii", newline="") as fp:
        writer = csv.DictWriter(fp, fieldnames=fields, lineterminator="\n")
        writer.writeheader()
        writer.writerows(results)
    print(Counter((r["group"], r["method"]) for r in results))


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("paths", type=Path)
    ap.add_argument("output", type=Path)
    ap.add_argument("--field", type=Path)
    ap.add_argument("--project", action="store_true", help="post-G low-word normalizer only")
    ap.add_argument("--jobs", type=int, default=4)
    run(ap.parse_args())
