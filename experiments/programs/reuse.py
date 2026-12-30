"""Retrospective sensitivity to repeated C identifiers, including vendored code.

Conservatively flag any selected symbol seen as a token in the raw bytes of
an earlier prescribed .c file, even in declarations or comments. This does
not infer authorship or rule out renaming. Headers are outside the scan.
"""
from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import csv
from hashlib import sha256
from pathlib import Path
import re

from .typed import check
from .publish import write


def rows(root, path):
    with (root/path).open(encoding="ascii") as f:
        return list(csv.DictReader(f))


def scan(job):
    src, item, ids = job
    origin = item["wave"], item["project"], item["unit"]
    name = src/("sources"+item["wave"])/item["project"]/item["unit"]
    data = name.read_bytes()
    check(item["sha256"] == sha256(data).hexdigest(), "wrong source file")
    return origin, {m[0] for m in re.finditer(rb"[A-Za-z_][A-Za-z_0-9]*", data) if m[0] in ids}


def run(args):
    p = args.study
    tests = []
    samples = (("F", ("literal", "runtime", "sign")), ("G", ("sign", "paths")))
    keys = "ABCDEF"
    if args.external:
        samples = (("H", ("sign", "paths")),)
        keys += "G"
    for wave, groups in samples:
        for group in groups:
            path = "ledger" if group == "paths" else "cases"
            for row in rows(p, f"holdout-{wave}/{group}/{path}.csv"):
                if row["decision"] == "keep":
                    symbol = row["function"].encode("ascii")
                    check(re.fullmatch(rb"[A-Za-z_][A-Za-z_0-9]*", symbol), "not a C identifier")
                    tests.append((wave, group, row["id"], symbol))
    ids = {r[3] for r in tests}
    matches = {name: Counter() for name in ids}
    files = rows(p, "paths/units.csv")
    if args.external:
        files.extend(rows(p, "holdout-G/paths/units.csv"))
    with ProcessPoolExecutor(args.jobs) as pool:
        jobs = [(args.root, x, ids) for x in files]
        for origin, hits in pool.map(scan, jobs, chunksize=8):
            for hit in hits:
                matches[hit][origin[0]] += 1
    data = []
    for wave, group, uid, symbol in tests:
        counts = {key: matches[symbol][key] if key < wave else 0 for key in keys}
        data.append(dict(wave=wave, group=group, id=uid, **counts))
    out = args.output
    out.mkdir(parents=True, exist_ok=False)
    write(out, "identifiers", ["wave", "group", "id", *keys], data)
    print(len(files), Counter((r["wave"], r["group"], any(r[k] for k in keys)) for r in data))


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("root", type=Path)
    ap.add_argument("study", type=Path)
    ap.add_argument("output", type=Path)
    ap.add_argument("--external", action="store_true")
    ap.add_argument("--jobs", type=int, default=4)
    run(ap.parse_args())
