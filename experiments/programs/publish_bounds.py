"""Per-case endpoint digests, plus the independent clean rebuild on H.

Only numerical outcomes and hashes are exported. Change of the selected
basis is allowed. The point sets remain local to the reproduction.
"""
from argparse import ArgumentParser
import csv
import json
from pathlib import Path

from .publish import digest, index, require, write
from .publish_f import COMPARE, REFINE, table
from .publish_g import INC, OBS

EXPOSURE = "id payload proof k hits low high equations refinements hint status native lean"


def compare(original, repeated, out):
    same = ["H/sign/ledger.jsonl", "H/sign/inputs.jsonl"]
    for d in ("pathsH", "inlineH"):
        same.extend(d+"/"+x for x in ("ledger.jsonl", "inputs.jsonl"))
    exact = []
    for p in same:
        a, b = digest(original/p), digest(repeated/p)
        require(a == b, "input changed")
        exact.append(dict(file=p, first=a, again=b))
    write(out, "identity", ["file", "first", "again"], exact)
    for k, keys, name in (("trace", REFINE, "refinement/refine.csv"),
                          ("defined", COMPARE, "defined/defined.csv"),
                          ("observation", OBS, "observation/observation.csv"),
                          ("word", INC, "word/incremental.csv")):
        table(out, k, keys, repeated/"H"/name)

    def clean(f):
        with f.open(encoding="ascii") as src:
            rows = list(csv.DictReader(src)) if f.suffix == ".csv" else list(map(json.loads, src))
        return sorted(json.dumps({k: v for k, v in r.items() if k != "us" and not k.endswith("_us")},
                                 sort_keys=True, separators=(",", ":")) for r in rows)
    for d in ("pathsH", "inlineH"):
        for p in ("typed/lean.jsonl", "full/status.jsonl", "alive.jsonl",
                  "full/z3.jsonl", "bridge/bridge.csv", "low/bridge.csv"):
            require(clean(original/d/p) == clean(repeated/d/p), "complete run changed "+p)


def run(args):
    out = args.output
    out.mkdir(parents=True, exist_ok=False)
    for wave in "FGH":
        table(out, wave, EXPOSURE, getattr(args, wave)/"exposure.csv")
    again = out/"repeat"
    again.mkdir()
    compare(args.root, args.repeated, again)
    table(again, "H", EXPOSURE, args.alternate/"exposure.csv")
    index(out)
    print("Bound index", digest(out/"SHA256SUMS"))


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    for key in ("root", "F", "G", "H", "repeated", "alternate", "output"):
        ap.add_argument(key, type=Path)
    run(ap.parse_args())
