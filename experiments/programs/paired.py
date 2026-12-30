"""Independent solver-free replay of the actual word extension.

Only sample points are reused. The source proof is rebuilt with the order
or bound of an accepted standalone run. Both consumers must revalidate the
source and the added observation. Missing or loose bounds stay in the ledger.
"""
from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import csv
from hashlib import sha256
import json
from pathlib import Path
import resource
import subprocess
import sys
import time

from experiments.check_sets import separators
from tools.verify_diagram_set import at, generators, widths
from tools.verify_increment import extend, high_bound
from .post_e import read
from .run import ROOT, dumps
from .typed import check


def table(path):
    with path.open(encoding="ascii") as f:
        return list(csv.DictReader(f))


def load_points(path, digest):
    b = path.read_bytes()
    check(sha256(b).hexdigest() == digest, "different points")
    return json.loads(b)


def attempt(job):
    row, task, origin, extra, method, modes, dest = job
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    p, j, uid = task["left"], task["site"], task["id"]
    ext = extend(p,j)
    _,w = widths(p)
    points = load_points(origin/uid/"points.json",row["payload"])
    add = load_points(extra/(uid+".json"),row["proof"])
    old = [at(p,t) for t in points]
    new = [at(ext,t) for t in points+add]
    bound = high_bound(p,j)
    h = int(row["final"])
    k = int(row["log_card"])
    check(generators(old,w)[1] == k and generators(new,w)[1] == k+h and
          h <= bound and int(row["new"]) == len(new) and row["status"] == "verified", "extension")
    report = dict(id=uid, original=row["payload"], method="none", status="no_base",
                  bound=bound, final=h, payload="", size=0, python_us=0, node_us=0)
    if method is None:
        return report
    tag = method["method"]
    report["method"] = tag
    check(int(method["log_card"]) == k and int(method["k"]) == len(old), "different source minimum")
    if bound > h:
        report["status"] = "loose"
        return report
    data = load_points(modes/(uid+"-"+tag+".jsonl"),method["payload"])
    check(data["program"] == p, "source mismatch")

    def cols(rows):
        return [[str(c) for c in z] for z in separators(rows,w)]
    cert = dict(data["certificate"],points=points,separators=cols(old))
    msg = (dumps(dict(program=p, site=j, certificate=dict(base=cert,extra=add,separators=cols(new))))+"\n").encode()
    (dest/(uid+".jsonl")).write_bytes(msg)
    report.update(status="accepted",payload=sha256(msg).hexdigest(),size=len(msg))
    for name, cmd in (("python",[sys.executable,"-O","-B",str(ROOT/"tools/verify_increment.py")]),
                      ("node",["node",str(ROOT/"tools/verify_increment.mjs")])):
        start = time.perf_counter_ns()
        try:
            r = subprocess.run(cmd, input=msg, capture_output=True, timeout=180)
            if r.returncode or r.stdout != b"VERIFIED\n":
                report["status"] = "rejected"
        except subprocess.TimeoutExpired:
            report["status"] = "timeout"
        report[name+"_us"] = (time.perf_counter_ns()-start)//1000
    print(uid[:8], tag, report["status"], h, flush=True)
    return report


def run(args):
    dest = args.output.resolve()
    dest.mkdir(parents=True,exist_ok=False)
    inc = {t["id"]:t for t in table(args.extension/"incremental.csv")}
    base = {}
    for r in table(args.diagrams/"diagram.csv"):
        if r["status"] == "accepted" and (r["id"] not in base or r["method"] == "affine"):
            base[r["id"]] = r
    repaired = set()
    if args.repair:
        repaired = {r["id"] for r in table(args.repair/"refine.csv")}
    jobs = []
    for task in read(args.selection/"sign/inputs.jsonl"):
        uid = task["id"]
        path = args.repair if uid in repaired else args.selection/"refinement"
        jobs.append((inc[uid],task,path,args.extension,base.get(uid),args.diagrams,dest))
    with ProcessPoolExecutor(args.jobs) as pool:
        rows = list(pool.map(attempt,jobs))
    with (dest/"paired.csv").open("x",encoding="ascii",newline="") as f:
        writer = csv.DictWriter(f,fieldnames=list(rows[0]),lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)
    print(Counter((r["method"],r["status"]) for r in rows))


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    for name in ("selection", "extension", "diagrams", "output"):
        ap.add_argument(name, type=Path)
    ap.add_argument("--repair", type=Path)
    ap.add_argument("--jobs", type=int, default=2)
    run(ap.parse_args())
