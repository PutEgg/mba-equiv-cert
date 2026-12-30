#!/usr/bin/env python3
"""Reconstruct the ordered 64-bit evaluation pairs from local source files.

No network access. With no --output, only check the reconstruction digest.
The assembled file contains third-party data. Keep it out of this repository.
"""
import argparse
from collections import Counter, defaultdict
import csv
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
LOCATIONS = ROOT / "paper/data/locations.csv"
E2 = ROOT / "data/third_party/mba_obfuscator/e2_64.jsonl"
DIGEST = "13eb0386c9eb8f8e32fd666c8c934d2c16a50ff5dc50a1e81da5ab293ea4d11c"
OPS = ("add", "and", "or", "sub", "xor")
SIGNS = ("+", "&", "|", "-", "^")


def assemble(loki, train):
    with LOCATIONS.open(encoding="ascii", newline="") as f:
        loc = [tuple(int(row[k]) for k in ("operator", "depth", "line"))
               for row in csv.DictReader(f)]
    counts = Counter((code, d) for code, d, _ in loc)
    expected = {(op, d): 8 for op in range(5) for d in range(6, 31)}
    expected[5, 0] = 1000
    if counts != expected or len(set(loc)) != 2000 or any(k < 1 for _, _, k in loc):
        raise ValueError("Invalid sampling locations")
    files = defaultdict(list)
    for i, (code, d, k) in enumerate(loc):
        files[code, d].append((i, k))
    pairs = [None]*len(loc)
    for (code, d), wanted in files.items():
        if code == 5:
            lines = train.read_bytes().splitlines()
            for i, k in wanted:
                left, right = lines[k-1].decode("ascii").split(",")
                pairs[i] = (left.strip(" \t"), right.strip(" \t"), 64)
        else:
            lines = (loki / f"{OPS[code]}_depth{d}.txt").read_bytes().splitlines()
            for i, k in wanted:
                pairs[i] = (lines[k-1].decode("ascii"), f"x {SIGNS[code]} y", 64)
    e2 = [json.loads(line) for line in E2.read_bytes().splitlines()]
    pairs[1000:1000] = [(x["obf"], x["out"], x["width"]) for x in e2]
    h = hashlib.sha256()
    for pair in pairs:
        h.update((json.dumps(pair, ensure_ascii=True, separators=(",", ":")) + "\n").encode("ascii"))
    if len(pairs) != 2770 or h.hexdigest() != DIGEST:
        raise ValueError("Reconstruction mismatch. Check source versions and line numbers.")
    return pairs


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--loki-data", type=Path, required=True, help="LOKI experiment_10_mba_formula/data")
    ap.add_argument("--train", type=Path, required=True, help="gMBA data/train_s.csv")
    ap.add_argument("--output", type=Path, help="New local JSONL file outside the source checkout")
    args = ap.parse_args()
    if args.output and (args.output.exists() or args.output.resolve().is_relative_to(ROOT)):
        ap.error("Choose a new file outside this checkout")
    pairs = assemble(args.loki_data, args.train)
    if args.output:
        with args.output.open("x", encoding="ascii", newline="\n") as f:
            for i, (a, b, w) in enumerate(pairs):
                f.write(json.dumps(dict(qid=str(i), obf=a, out=b, width=w)) + "\n")
    print(f"{len(pairs)} ordered triples, SHA-256 {DIGEST}")


if __name__ == "__main__":
    main()
