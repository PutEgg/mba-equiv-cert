"""Matched ablation on the extended sets. Reprove every triangular relation.

Use exactly the old points plus the final extra point, if any. Check both
the incremental statement digest and the measured index before asking for a
fresh Lean replay. This study compares obligations, not wall-clock speed.
"""
from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import csv
from hashlib import sha256
from pathlib import Path
import resource

from .incremental import appended, certificate, obligation
from .paired import load_points, table
from .post_e import read
from .trace_proof import at, generators, replay
from .typed import check


def jobs(args):
    repair = set()
    if args.repair:
        repair = {r["id"] for r in table(args.repair/"refine.csv")}
    ext = {r["id"]: r for r in table(args.extension/"incremental.csv")}
    cases = read(args.selection/"sign/inputs.jsonl")
    check(len(cases) == len(ext) and {t["id"] for t in cases} == set(ext), "population changed")
    for t in cases:
        uid = t["id"]
        d = args.repair if uid in repair else args.selection/"refinement"
        yield t, ext[uid], d, args.extension, args.output.resolve()


def load(job):
    t, row, d, extension, dest = job
    uid = t["id"]
    old = load_points(d/uid/"points.json", row["payload"])
    more = load_points(extension/(uid+".json"), row["proof"])
    pts = old+more
    q, j = appended(t)
    w, size = int(row["w"]), int(row["log_card"])
    mat = [at(q, x) for x in pts]
    h, col = certificate(mat, w, size, j)
    check(len(old) == int(row["k"]) and len(pts) == int(row["new"]) and len(more) <= 1, "size")
    check(generators([r[:-1] for r in mat[:len(old)]], w)[1] == size and h == int(row["final"]), "order")
    name, text = obligation(q, col)
    check(row["status"] == "verified" and sha256(text.encode()).hexdigest() == row["lean"] and
          (extension/(name+".lean")).read_bytes() == text.encode(), "changed equation")
    return q, pts, text, col


def work(job):
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    t, r, _, _, out = job
    q, pts, _, _ = load(job)
    uid = t["id"]
    case = out/uid
    case.mkdir()
    result = replay(q, pts, case)
    print(uid[:8], result["status"], result["equations"], flush=True)
    return dict(id=uid, original=r["lean"], payload=r["payload"], proof=r["proof"], **result)


def options():
    ap = ArgumentParser(description=__doc__)
    for name in ("selection", "extension", "output"):
        ap.add_argument(name, type=Path)
    ap.add_argument("--repair", type=Path)
    ap.add_argument("--jobs", type=int, default=3)
    return ap


def main():
    args = options().parse_args()
    args.output.mkdir(parents=True, exist_ok=False)
    with ProcessPoolExecutor(args.jobs) as pool:
        data = list(pool.map(work, jobs(args)))
    with (args.output/"lift.csv").open("x", encoding="ascii", newline="") as fp:
        w = csv.DictWriter(fp, fieldnames=list(data[0]), lineterminator="\n")
        w.writeheader()
        w.writerows(data)
    print(Counter(t["status"] for t in data), sum(t["equations"] for t in data))


if __name__ == "__main__":
    main()
