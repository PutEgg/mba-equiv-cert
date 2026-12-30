"""Keep the 80-operation limit visible after the I comparison batch stopped.

On the original run 17 workers finished and wrote scripts and logs.
Two larger bodies failed before a Lean file was emitted. Reconstruct the
successful records from the exact files, or rerun the same 17 comparisons
in a new study. No retry or widening enters the original score.
"""
from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import csv
from hashlib import sha256
from pathlib import Path
import re

from .defined import attempt, statement
from .post_e import read
from .typed import check


def record(uid, status, h="", native=0):
    return dict(group="control", id=uid, claim=status, status=status, lean=h, native=native,
                us=0, replay_us=0)


def restore(t, folder):
    uid = t["id"]
    path = folder/("compare_"+uid+".lean")
    code = path.read_text("utf8")
    log = path.with_suffix(".log").read_text("utf8")
    fields = re.findall(r"(?m)^    let x([0-9]+) : BitVec ([0-9]+) := ([0-9]+)#([0-9]+)$", code)
    check([int(a) for a, _, _, _ in fields] == list(range(len(t["left"]["widths"])))
          and [int(w) for _, w, _, n in fields if n == w] == t["left"]["widths"], "point")
    point = [x for _, _, x, _ in fields]
    for kind in ("equal", "difference", "loss"):
        try:
            text, key = statement(t["left"], t["right"], kind, point)
        except ValueError:
            continue
        if text == code:
            check("live_"+key in log and (kind != "equal" or "comparison_"+key in log)
                  and "error:" not in log and "sorry" not in log and "timeout" not in log, "proof log")
            return record(uid, kind, sha256(code.encode()).hexdigest(), int("._native." in log))
    raise ValueError("could not rebind original statement")


def run(args):
    d = args.sample
    out = d/"defined"
    out.mkdir(exist_ok=args.restore)
    tasks = read(d/"inputs.jsonl")
    selected, result = [], {}
    for t in tasks:
        uid = t["id"]
        if max(len(t[k]["ops"]) for k in ("left", "right")) > 80:
            check(not (out/("compare_"+uid+".lean")).exists(), "unexpected script")
            result[uid] = record(uid, "oversize")
        elif args.restore:
            result[uid] = restore(t, out)
        else:
            selected.append(("control", t, out))
    if selected:
        with ProcessPoolExecutor(args.jobs) as pool:
            for r in pool.map(attempt, selected):
                result[r["id"]] = r
    data = [result[t["id"]] for t in tasks]
    check(len(result) == len(data), "rows")
    with (out/"defined.csv").open("x", encoding="ascii", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=list(data[0]), lineterminator="\n")
        writer.writeheader()
        writer.writerows(data)
    print(Counter(r["status"] for r in data))


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("sample", type=Path)
    ap.add_argument("--restore", action="store_true")
    ap.add_argument("--jobs", type=int, default=4)
    run(ap.parse_args())
