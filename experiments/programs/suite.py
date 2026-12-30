"""External check on C applications and benchmarks from the LLVM test suite."""
from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import csv
from hashlib import sha256
import os
from pathlib import Path

from .extract import lines, fingerprint
from .fetch import HERE
from .field import EXTRA, EXTRA_F, FIELDS, SEED, prior, unit
from .path_study import jobs
from .prospective import PINS, evaluate
from .typed import check

FIXED = dict(PINS, **{
    "sources-H.json": "4959634c2bf97c93c8edbea743c831dc15fb464f55225179d1bfc0a7986ad8a9",
    "prior-H.csv": "1516d3327fe26b190d44b0e71009b05c7232c46b434c42f84a0097745bca3e3b",
})
UNITS = "61832aa85d7ebadf53f4965948b99b4f0a88ae174f99148e3310925efbb0a99c"


def select(items, old):
    def order(r):
        return (r["kind"] == "slice", r["dependencies"] < 2,
                fingerprint(SEED, r["pair"]), r["id"])

    seen = set()
    count = 0
    for x in sorted(items, key=order):
        k = x["pair"]
        label = "prior" if k in old else "duplicate" if k in seen else "cap" if count >= 96 else "keep"
        x["decision"] = label
        seen.add(k)
        count += label == "keep"
    return sorted(items, key=lambda t: t["id"])


def run(args):
    for name, pin in FIXED.items():
        check(sha256((args.study/name).read_bytes()).hexdigest() == pin, "wrong input "+name)
        if "/" not in name:
            check(sha256((HERE/name).read_bytes()).hexdigest() == pin, "local copy "+name)
    old = prior(args.study, False)["sign"]
    for w in ("G", "H"):
        with (HERE/("prior-"+w+".csv")).open(encoding="ascii") as f:
            old.update(x["pair"] for x in csv.DictReader(f) if x["stratum"] == "sign")
    out = args.output.resolve()
    folder = out/"sign"
    folder.mkdir(exist_ok=False, parents=True)
    tasks = [(cfg, name, d/cfg["id"], os.getenv("SYSROOT")) for _,cfg,d,name,_ in
             jobs(args.root.resolve(), None, "H")]
    text = "".join(t[1]+"\n" for t in tasks)
    check(len(tasks) == 1269 and sha256(text.encode()).hexdigest() == UNITS, "prescribed suite files")
    records, errors, items = [], [], []
    with ProcessPoolExecutor(args.jobs) as pool:
        for j, (info, data, logs) in enumerate(pool.map(unit, tasks), 1):
            records.append(info)
            errors.extend(logs)
            items.extend(case for key, case in data if key == "sign")
            if j % 100 == 0:
                print(j, "units", len(items), "candidates", flush=True)
    lines(out/"units.jsonl", records)
    lines(out/"missing.jsonl", [])
    lines(out/"diagnostics.jsonl", errors)
    data = select(items, old)
    check(len(data) == len({t["id"] for t in data}), "duplicate identifier")
    lines(folder/"ledger.jsonl", ({k: t[k] for k in (*FIELDS,*EXTRA,*EXTRA_F)} for t in data))
    lines(folder/"inputs.jsonl", (t for t in data if t["decision"] == "keep"))
    print(Counter((t["kind"],t["decision"]) for t in data))


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    for k in ("root", "study", "output"):
        ap.add_argument(k, type=Path)
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--observe", action="store_true")
    args = ap.parse_args()
    (evaluate if args.observe else run)(args)
