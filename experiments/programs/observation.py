"""Post-F incremental minimum sets for a fixed failure bit.

The frozen source minimum is a prerequisite. Only a concrete row establishing
full product size or a previously proved constant observation is accepted.
"""
from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import csv
from hashlib import sha256
import json
from pathlib import Path
import resource

import z3 as z

from experiments.check_sets import decompose, separators
from tools.verify_diagram_set import widths
from .defined import validate_point
from .post_e import read
from .run import dumps
from .runtime import read as body
from .runtime_z3 import interpret
from .trace_proof import at
from .trace_search import neighbours
from .typed import check


def digest(text):
    return sha256(text.encode("utf8")).hexdigest()


def augment(a, b, point):
    data = at(a, point)
    v, s = validate_point(a, point)
    u, t = validate_point(b, point)
    check(s, "point outside domain")
    return data+[int(not t or v != u)]


def order(matrix, w):
    return sum(w-v for v in decompose(matrix, w)[0])


def character(matrix, w):
    h = separators([r[:-1] for r in matrix], w)
    bits = [r[-1] for r in matrix]
    return [sum(x*y for x, y in zip(row, bits, strict=True)) % (1 << w) for row in h]


def separates(theta, row, w):
    return (sum(x*y for x, y in zip(theta, row[:-1], strict=True)) - (row[-1] << (w-1))) % (1 << w) != 0


def find(a, b, w, theta):
    ns = a["widths"]
    xs = [z.BitVec("p"+str(i), n) for i, n in enumerate(ns)]
    words = xs.copy()
    v, s = interpret(body(a), xs, history=words)
    u, t = interpret(body(b), xs)
    bad = z.Or(v != u, *t)
    pred = z.BitVecVal(theta[0], w)
    for item, k in zip(words, theta[1:], strict=True):
        if k:
            pred = pred + z.ZeroExt(w-item.size(), item)*k
    query = z.SolverFor("QF_BV")
    query.set(timeout=10000)
    query.add(z.Not(z.Or(*s)), pred != z.If(bad, z.BitVecVal(1 << (w-1), w), z.BitVecVal(0, w)))
    reply = query.check()
    if reply == z.sat:
        model = query.model()
        return [str(model.eval(x, model_completion=True).as_long()) for x in xs]
    return None


def check_extension(matrix, row, w, size):
    theta = character(matrix, w)
    check(separates(theta, row, w), "no odd residual")
    enlarged = matrix+[row]
    check(order(enlarged, w) == size+w, "did not reach product size")
    separators(enlarged, w)


def work(job):
    f, dst, data, base, comparison, verified_by = job
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    uid = data["id"]
    a, b = data["left"], data["right"]
    ns, w = widths(a)
    payload = (f/"refinement"/uid/"points.json").read_bytes().decode()
    check(digest(payload) == base["payload"], "mismatched tests")
    points = json.loads(payload)
    sample = [augment(a, b, p) for p in points]
    size = int(base["log_card"])
    k = int(base["k"])
    check(len(points) == k and order([v[:-1] for v in sample], w) == size, "minimum source basis")
    hits = sum(x[-1] for x in sample)
    log = dict(id=uid, method="unknown", verified_by=verified_by, payload=base["payload"], proof="",
               hits=hits, k=k, new=0, w=w, log_card=size, after=0, witness=0)
    if comparison == "equal":
        check(not hits, "inconsistent comparison")
        log.update(method="zero", after=size, new=k)
        return log
    check(comparison in ("difference", "loss"), "missing comparison")
    theta = character(sample, w)
    fresh = find(a, b, w, theta)
    strategy = "solver"
    if fresh is None:
        strategy = "neighbor"
        for p in points:
            for q in neighbours(p, ns):
                try:
                    trial = augment(a, b, q)
                except ValueError:
                    continue
                if separates(theta, trial, w):
                    fresh = q
                    break
            if fresh is not None:
                break
    if fresh is not None:
        row = augment(a, b, fresh)
        check_extension(sample, row, w, size)
        data = dumps(fresh)+"\n"
        (dst/(uid+".json")).write_bytes(data.encode("ascii"))
        log.update(method=strategy, after=size+w, new=k+1, witness=row[-1], proof=digest(data))
        check(hits+row[-1] > 0, "unexposed observation")
    return log


def run(opts):
    f, out = opts.selection, opts.output
    out.mkdir(exist_ok=False, parents=True)

    def read_csv(p):
        with (f/p).open(encoding="ascii") as fp:
            return list(csv.DictReader(fp))

    base = {r["id"]: r for r in read_csv("refinement/refine.csv")}
    comp = {r["id"]: r["status"] for r in read_csv("defined/defined.csv")}
    affine = {r["id"]: r for r in read_csv("minima/diagram.csv")
              if r["method"] == "affine" and r["status"] == "accepted"}
    tasks = []
    for task in read(f/"sign/inputs.jsonl"):
        uid = task["id"]
        row = base[uid]
        route = "triangular"
        if row["status"] != "verified":
            # The actual samples here need have only the same verified order.
            # They are recomputed with at(), not borrowed from the affine run.
            check(uid in affine and all(row[k] == affine[uid][k] for k in ("k", "rank", "log_card")),
                  "no known minimum")
            route = "affine"
        tasks.append((f, out, task, row, comp[uid], route))
    with ProcessPoolExecutor(opts.jobs) as pool:
        records = list(pool.map(work, tasks))
    print(Counter((r["method"], bool(r["hits"]), r["witness"]) for r in records))
    with (out/"observation.csv").open("x", encoding="ascii", newline="") as fp:
        table = csv.DictWriter(fp, fieldnames=list(records[0]), lineterminator="\n")
        table.writeheader()
        table.writerows(records)


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("selection", type=Path)
    ap.add_argument("output", type=Path)
    ap.add_argument("--jobs", type=int, default=4)
    run(ap.parse_args())
