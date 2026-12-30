"""Use a previously proved trace basis to classify runtime counts.

Manifest joins and byte equality are required. This reuses Lean proof logs
from trace_search. It is a measurement step, not a standalone proof parser.
"""
from argparse import ArgumentParser
from collections import Counter
import csv
from hashlib import sha256
import json
from pathlib import Path

from .run import dumps
from .trace_proof import at, render
from .trace_search import collect, varying
from .typed import check


def zero_substitution(p, q, site):
    check(type(site) is int and 0 <= site < len(p["ops"]), "bad site")
    ops = list(p["ops"])
    op, *tail = ops[site]
    check(op == "lshr" and tail[1][1].startswith("%"), "not a dynamic logical shift")
    ops[site] = ["ashr", *tail]
    check(dict(p, ops=ops) == q, "control changes more than signedness")


def classify(p, points, site):
    rows = [at(p, u) for u in points]
    ref = p["ops"][site][2][1]
    index = 1+int(ref[2:])+(len(p["widths"]) if ref.startswith("%t") else 0)
    values = {r[index] for r in rows}
    return "varying" if len(values) > 1 else "zero" if values == {0} else "constant"


def run(opts):
    def read(name):
        with name.open(encoding="ascii", newline="") as f:
            return {(r["group"], r["id"]): r for r in csv.DictReader(f)}
    trace = read(opts.trace/"refine.csv")
    direct = read(opts.comparison/"defined.csv")
    report = []
    for group, t in collect(opts.inputs):
        uid = t["id"]
        p = t["left"]
        first = next(i for i, z in enumerate(p["ops"]) if z[0] == "lshr" and z[2][1].startswith("%"))
        if group in ("control", "pilot"):
            check(t["site"] == first, "wrong site")
            zero_substitution(p, t["right"], first)
        info = trace.pop((group, uid))
        value = direct.pop((group, uid))["status"]
        status, label = value, "unknown"
        if info["status"] == "verified":
            path = opts.trace/uid
            check((path/"program.json").read_text() == dumps(p)+"\n", "different source")
            data = (path/"points.json").read_bytes()
            check(sha256(data).hexdigest() == info["payload"], "wrong points")
            pts = json.loads(data)
            code, name, _ = render(p, pts)
            check(sha256(code.encode()).hexdigest() == info["lean"] and
                  code == (path/(name+".lean")).read_text("utf8"), "different proof")
            log = (path/(name+".log")).read_text("utf8")
            check(name in log and "sorryAx" not in log and "error:" not in log, "invalid proof log")
            label = classify(p, pts, first)
            summary = varying(p, [at(p, point) for point in pts])
            check(all(int(info[k]) == n for k, n in summary.items()) and
                  (label == "varying") == bool(summary["first"]), "variation mismatch")
            if group in ("control", "pilot") and label == "zero":
                check(value not in ("loss", "difference", "empty"), "conflicting results")
                status = "equal"
        report.append(dict(group=group, id=uid, count=label, direct=value, assisted=status))
    check(not trace and not direct, "incomplete join")
    with opts.output.open("x", encoding="ascii", newline="") as f:
        out = csv.DictWriter(f, fieldnames=["group", "id", "count", "direct", "assisted"],
                             lineterminator="\n")
        out.writeheader()
        out.writerows(report)
    print(Counter((r["group"], r["count"], r["direct"], r["assisted"]) for r in report))


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    for key in ("trace", "comparison", "output"):
        ap.add_argument(key, type=Path)
    ap.add_argument("inputs", nargs="+", help="group=path/to/inputs.jsonl")
    run(ap.parse_args())
