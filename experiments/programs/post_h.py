"""H follow-up. Replay rejected order certificates with one more leading split."""
from argparse import ArgumentParser
import csv
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
import time

from .barrel import check_order
from .post_e import index
from .run import ROOT, dumps
from .typed import check


def run(d, out):
    out.mkdir(exist_ok=False, parents=True)
    queries = index(d/"inputs.jsonl")
    results = []
    with (d/"bridge/bridge.csv").open(encoding="ascii") as f:
        rejected = [r for r in csv.DictReader(f) if r["method"] == "rejected"]
    for r in rejected:
        uid = r["id"]
        message = (d/"bridge"/(uid+".jsonl")).read_bytes()
        check(sha256(message).hexdigest() == r["payload"], "changed order")
        q = json.loads(message)
        check(all(queries[uid][k] == q[k] for k in ("left","right")) and
              set(q["proof"]) == {"order","split"} and q["proof"]["split"] == 0, "order mode")
        for depth in (0, 1):
            q["proof"]["split"] = depth
            data = (dumps(q)+"\n").encode()
            check(depth or data == message, "serialization")
            nodes, live, bad, witness = check_order(q["left"], q["right"], q["proof"]["order"], depth)
            check(live and not bad and witness is None, "unexpected search result")
            row = dict(id=uid, split=depth, nodes=nodes, payload=sha256(data).hexdigest())
            for key, cmd in (("python",[sys.executable,"-O","-B",str(ROOT/"tools/verify_barrel.py")]),
                             ("node",["node",str(ROOT/"tools/verify_barrel.mjs")])):
                start = time.perf_counter_ns()
                cp = subprocess.run(cmd, input=data, capture_output=True, timeout=180)
                row[key+"_us"] = (time.perf_counter_ns()-start)//1000
                check(cp.returncode == 0 and cp.stdout in (b"VERIFIED\n",b"REJECTED\n"), "consumer failure")
                row[key+"_ok"] = int(cp.stdout == b"VERIFIED\n")
            results.append(row)
            print(uid[:8], depth, nodes, row["python_ok"], row["node_ok"], flush=True)
    with (out/"split.csv").open("x", encoding="ascii", newline="") as f:
        cols = "id split nodes payload python_us python_ok node_us node_ok"
        writer = csv.DictWriter(f, fieldnames=cols.split(), lineterminator="\n")
        writer.writeheader()
        writer.writerows(results)


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("paths", type=Path)
    ap.add_argument("output", type=Path)
    opt = ap.parse_args()
    run(opt.paths, opt.output)
