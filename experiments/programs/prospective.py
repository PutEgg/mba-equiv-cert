"""G. Evaluate previously frozen trace and single-observation algorithms."""
from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import csv
from hashlib import sha256
import os
from pathlib import Path

from .extract import lines
from .fetch import HERE
from .field import FIELDS, EXTRA, EXTRA_F, rank, prior, unit
from .observation import work as extend
from .path_study import jobs
from .post_e import index
from .typed import check

PINS = {
    "sources-G.json": "a1afd113a6e5d888db419272e7d97ca091f501a796801a443d4df35fc9418336",
    "prior-G.csv": "548532a257f01ffa2b364ddbeef4a1a311dcb2b72d1f34e9a1a3dc881f8f447b",
    "prior-F.csv": "4e1d069e7be313a633feb89543cfd42ec21d77a959786e91008e5153ce8d1bb6",
    "prior-E.csv": "79a08d4f81af4f019f3784dfe07d96fb8dae88f6522f3b1e477015f4989f8027",
    "results/SHA256SUMS": "285601557f3303b0b1d5343bd7697440bf313ed04c99138a773b88c49e4f253a",
    "holdout-E/SHA256SUMS": "84fa236d9211aa813eb63feb535f33a8ddbfdbf7656e913555b86176b0653827",
}


def scan(args):
    for key, pin in PINS.items():
        check(sha256((args.study/key).read_bytes()).hexdigest() == pin, "different input "+key)
        if "/" not in key:
            check(sha256((HERE/key).read_bytes()).hexdigest() == pin, "local version "+key)
    old = prior(args.study, False)["sign"]
    with (HERE/"prior-G.csv").open(encoding="ascii") as f:
        old.update(x["pair"] for x in csv.DictReader(f) if x["stratum"] == "sign")
    root = args.root.resolve()
    output = args.output.resolve()
    folder = output/"sign"
    folder.mkdir(exist_ok=False, parents=True)
    todo = [(cfg, name, d/cfg["id"], os.getenv("SYSROOT")) for _, cfg, d, name, _ in
            jobs(root, None, "G")]
    check(len(todo) == 804, "prescribed C units")
    units, errors, items = [], [], []
    with ProcessPoolExecutor(args.jobs) as pool:
        for i, (record, pairs, logs) in enumerate(pool.map(unit, todo), 1):
            units.append(record)
            errors.extend(logs)
            items.extend(t for k, t in pairs if k == "sign")
            if i % 100 == 0:
                print(i, "units", len(items), "candidates", flush=True)
    lines(output/"units.jsonl", units)
    lines(output/"missing.jsonl", [])
    lines(output/"diagnostics.jsonl", errors)
    data = rank(items, old, "sign")
    check(len(data) == len({t["id"] for t in data}), "duplicate origin")
    lines(folder/"ledger.jsonl", ({k: t[k] for k in (*FIELDS, *EXTRA, *EXTRA_F)} for t in data))
    lines(folder/"inputs.jsonl", (t for t in data if t["decision"] == "keep"))
    print(Counter((t["kind"], t["decision"]) for t in data))


def evaluate(args):
    base, out = args.output.resolve(), args.output.resolve()/"observation"
    out.mkdir(exist_ok=False)
    data = index(base/"sign/inputs.jsonl")

    def reports(name):
        with (base/name).open(encoding="ascii") as fp:
            recs = list(csv.DictReader(fp))
        result = {t["id"]: t for t in recs}
        check(len(result) == len(recs) and result.keys() == data.keys(), "unaligned results")
        return result

    trace = reports("refinement/refine.csv")
    comp = reports("defined/defined.csv")
    pending, scores = [], []
    for uid, task in data.items():
        if trace[uid]["status"] != "verified" or comp[uid]["status"] not in ("equal", "difference", "loss"):
            scores.append(dict(id=uid, method="missing", verified_by="none", payload="", proof="", hits=0,
                               k=0, new=0, w=0, log_card=0, after=0, witness=0))
        else:
            pending.append((base, out, task, trace[uid], comp[uid]["status"], "triangular"))
    with ProcessPoolExecutor(args.jobs) as pool:
        scores.extend(pool.map(extend, pending))
    print("observation", Counter((r["method"], bool(r["hits"]), r["witness"]) for r in scores))
    fields = "id method verified_by payload proof hits k new w log_card after witness".split()
    with (out/"observation.csv").open("x", encoding="ascii", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=fields, lineterminator="\n")
        writer.writeheader()
        writer.writerows(sorted(scores, key=lambda r: r["id"]))


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    for k in ("root", "study", "output"):
        ap.add_argument(k, type=Path)
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--observe", action="store_true")
    args = ap.parse_args()
    (evaluate if args.observe else scan)(args)
