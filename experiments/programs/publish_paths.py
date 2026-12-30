"""Export the acyclic function comparison. Bodies and candidate payloads stay local."""
from argparse import ArgumentParser
import json
from pathlib import Path
import re

from .extract import fingerprint
from .path_study import FIELDS
from .publish import (check_sha, digest, index, integers, lean, read, require, safe_name, write)
from .publish_e import numeric
from .publish_f import KERNEL, table

BRIDGE = "group id method nodes cuts size payload us python_us node_us"


def emit(folder, root, extra, kernel=None):
    folder.mkdir(parents=True, exist_ok=False)
    counts = read(root/"units.jsonl")
    loc = ["wave", "project", "unit", "sha256"]
    cols = sorted(set().union(*(r["counts"] for r in counts)))
    require(all(re.fullmatch("[a-z0-9_]+", x) for x in cols), "counter name")
    units = []
    for t in counts:
        for key in loc[:3]:
            safe_name(t[key])
        check_sha(t["sha256"])
        integers(*t["counts"].values())
        units.append({k: t[k] for k in loc} | {k: t["counts"].get(k, 0) for k in cols})
    write(folder, "units", [*loc, *cols], units)
    ledger = read(root/"ledger.jsonl")
    for t in ledger:
        require(t.keys() == set(FIELDS), "ledger fields")
        for key, value in t.items():
            if key in ("id", "pair", "graph", "src", "tgt", "module"):
                check_sha(value)
            elif key in ("wave", "project", "unit", "file", "function", "decision", "track"):
                safe_name(value)
            else:
                integers(value)
    write(folder, "ledger", FIELDS, ledger)
    kept = [t for t in ledger if t["decision"] == "keep"]
    for a, b, c in zip(kept, read(root/"inputs.jsonl"), read(root/"terms.jsonl"), strict=True):
        require(a == {k: b[k] for k in FIELDS} and a["id"] == c["id"] and
                a["pair"] == fingerprint(b["left"], b["right"]), "body join")
    if kept:
        lean(folder, (root/"typed",))
        numeric(folder, "alive", "id src tgt status us", read(root/"alive.jsonl"))
        numeric(folder, "full", "id status reason us nodes order split proof python js",
                read(root/"full/status.jsonl"))
        numeric(folder, "solver", "id status live live_us unequal unequal_us unsafe unsafe_us",
                read(root/"full/z3.jsonl"))
        table(folder, "bridge", BRIDGE, extra/"bridge.csv")
    if kernel:
        table(folder, "word", KERNEL, kernel/"proofs.csv")
    summary = dict(inputs=digest(root/"inputs.jsonl"), terms=digest(root/"terms.jsonl"),
                   units=len(units), count=len(ledger), selected=len(kept))
    (folder/"summary.json").write_bytes((json.dumps(summary, sort_keys=True, indent=2)+"\n").encode())
    index(folder)
    print("path results", len(kept), digest(folder/"SHA256SUMS"))


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    for k in ("paths", "bridge", "output"):
        ap.add_argument(k, type=Path)
    ap.add_argument("--kernel", type=Path)
    opt = ap.parse_args()
    emit(opt.output, opt.paths, opt.bridge, opt.kernel)
