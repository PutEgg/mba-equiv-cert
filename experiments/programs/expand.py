"""Retrospective repair of unproved sample sets, leaving the original runs intact."""
from argparse import ArgumentParser
import csv
from hashlib import sha256
import json
from pathlib import Path
import time

from .post_e import read
from .run import dumps
from .trace_proof import at, generators, widths, replay
from .trace_search import varying
from .typed import check


def proposals(ns, count):
    for k in range(count):
        yield [str(int.from_bytes(sha256(f"guarded-row-v1/{k}/{i}".encode("ascii")).digest(),
                                  "big") % (1 << n)) for i, n in enumerate(ns)]


def extend(p, original, out, count=160):
    ns, w = widths(p)
    xs = [at(p, t) for t in original]
    t0 = time.perf_counter_ns()
    for v in proposals(ns, count):
        try:
            xs.append(at(p, v))
        except ValueError:
            pass
    chosen, size = generators(xs, w)
    mat = [xs[i] for i in chosen]
    points = [list(map(str, x[1:len(ns)+1])) for x in mat]
    out.mkdir()
    payload = (dumps(points)+"\n").encode()
    (out/"points.json").write_bytes(payload)
    t1 = time.perf_counter_ns()
    answer = replay(p, points, out)
    t2 = time.perf_counter_ns()
    return dict(added=len(xs)-len(original), calls=0, k=len(chosen), rank=generators(mat, 1)[1],
                log_card=size, **varying(p, mat), inconclusive=0, **answer, us=(t1-t0)//1000,
                replay_us=(t2-t1)//1000, payload=sha256(payload).hexdigest())


def repair(selection, out):
    raw = selection/"refinement"
    with (raw/"refine.csv").open(encoding="ascii") as fp:
        rows = [r for r in csv.DictReader(fp) if r["group"] == "control" and r["status"] == "unproved"]
    tasks = {r["id"]: r for r in read(selection/"sign/inputs.jsonl")}
    out.mkdir(parents=True, exist_ok=False)
    for r in rows:
        uid = r["id"]
        data = (raw/uid/"points.json").read_bytes()
        check(sha256(data).hexdigest() == r["payload"], "different point set")
        update = extend(tasks[uid]["left"], json.loads(data), out/uid)
        check(update.keys() <= r.keys(), "trace columns")
        r.update(update)
        print(uid[:8], r["added"], r["k"], r["log_card"], r["status"])
    with (out/"refine.csv").open("x", encoding="ascii", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=list(rows[0]), lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("selection", type=Path)
    ap.add_argument("out", type=Path)
    opt = ap.parse_args()
    repair(opt.selection, opt.out)
