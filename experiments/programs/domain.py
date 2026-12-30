"""Post-E speed check. Project away provably zero high input bits."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import csv
import json
import signal
import subprocess
import sys
import time

from tools.verify_domain import restriction, project
from .barrel import check_order
from .extract import fingerprint
from .run import ROOT, dumps
from .runtime_check import alarm, check, LIMIT


def candidates(src):
    for site in range(len(src["ops"])):
        try:
            var, _, mask = restriction(src, site)
        except ValueError:
            continue
        yield mask.bit_length(), int(var[2:]), site


def proof_for(left, right):
    n, j, i = min(candidates(left))
    change = restriction(left, i)
    a, b = project(left, change), project(right, change)
    order = [[u, k] for k in range(max(a["widths"])) for u, width in enumerate(a["widths"])
             if k < width]
    order.sort(key=lambda t: t[0] != j)
    total, live, unsafe, diff = check_order(a, b, order, n)
    check(live and not unsafe and diff is None, "inapplicable or false claim")
    return dict(site=i, order=order, split=n), total


def run(args):
    signal.signal(signal.SIGALRM, alarm)
    sys.setrecursionlimit(10000)
    args.output.mkdir(exist_ok=False, parents=True)
    rows = []
    for group in ("runtime", "sign"):
        directory = args.selection/group
        tests = {t["id"] for t in map(json.loads, (directory/"full/status.jsonl").read_text().splitlines())
                 if t["status"] not in (-1, 1)}
        for item in map(json.loads, (directory/"inputs.jsonl").read_text().splitlines()):
            if item["id"] not in tests:
                continue
            tests.remove(item["id"])
            t = time.perf_counter_ns()
            try:
                signal.setitimer(signal.ITIMER_REAL, LIMIT)
                proof, size = proof_for(item["left"], item["right"])
            finally:
                signal.setitimer(signal.ITIMER_REAL, 0)
            msg = dict(left=item["left"], right=item["right"], proof=proof)
            data = (dumps(msg)+"\n").encode()
            (args.output/(group+".jsonl")).write_bytes(data)
            row = dict(group=group, id=item["id"], size=size, split=proof["split"],
                       site=proof["site"], proof=fingerprint(msg), payload=sha256(data).hexdigest(),
                       us=(time.perf_counter_ns()-t)//1000)
            for lang, cmd in (("python", [sys.executable, "-B", "-O", str(ROOT/"tools/verify_domain.py")]),
                              ("node", ["node", str(ROOT/"tools/verify_domain.mjs")])):
                t = time.perf_counter_ns()
                proc = subprocess.run(cmd, input=data, capture_output=True, timeout=180, check=True)
                check(proc.stdout == b"VERIFIED\n", "domain replay")
                row[lang+"_us"] = (time.perf_counter_ns()-t)//1000
            print(group, size, row["us"], row["python_us"], row["node_us"], flush=True)
            rows.append(row)
        check(not tests, "missing case")
    with (args.output/"domain.csv").open("x", encoding="ascii", newline="") as fp:
        writer = csv.DictWriter(fp, fieldnames=list(rows[0]), lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("selection", type=Path)
    ap.add_argument("output", type=Path)
    run(ap.parse_args())
