#!/usr/bin/env python3
"""Check coverage, input binding and explicit disagreements for the search."""
from argparse import ArgumentParser
from collections import Counter
import csv
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from src.parser import parse_pair
from src.eval_ref import eval_dag_scalar


def require(test, message):
    if not test:
        raise ValueError(message)


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--summary", type=Path, required=True)
    ap.add_argument("--pairs", type=Path, required=True)
    ap.add_argument("--errors", type=Path, required=True)
    ap.add_argument("--accepted", type=Path, required=True)
    ap.add_argument("--refuted", type=Path, required=True)
    ap.add_argument("--output", type=Path, required=True)
    args = ap.parse_args()
    e2 = ROOT / "data/third_party/mba_obfuscator/e2_64.jsonl"
    require(sha256(e2.read_bytes()).hexdigest() ==
            "0a8b48d96a551c3703b3fa7f6c4765edd3a15b54a3706c339382e43f4ba20d9c", "Input digest")
    sources = {i: r["obf"] for i, line in enumerate(e2.read_bytes().splitlines())
               if (r := json.loads(line))["qid"].startswith("E2:rec:")}
    with args.summary.open(encoding="ascii", newline="") as f:
        summary = [{k: int(v) for k, v in row.items()} for row in csv.DictReader(f)]
    require([r["row"] for r in summary] == list(sources) and len(summary) == 330, "Source order")
    output = []
    seen = {}
    for pairs, results, outcome in ((args.pairs, args.accepted, 1), (args.errors, args.refuted, -1)):
        report = json.loads(results.read_bytes())
        jobs = [json.loads(line) for line in pairs.read_bytes().splitlines()]
        expected = [r["row"] for r in summary for _ in
                    range(int(r["minimum"] >= 0) if outcome == 1 else r["corners"]-r["feasible"])]
        require(report["method"] == "default" and len(expected) == len(jobs) == report["total"] and
                report["outcomes"] == [outcome]*len(jobs), "Default outcome or count")
        for row, job in zip(expected, jobs, strict=True):
            left, right = job["obf"], job["out"]
            require(job["width"] == 64 and sources[row] == left, "Wrong source")
            if outcome == -1:
                a, b, names = parse_pair(left, right)
                env = [job["witness"][n] for n in names]
                require(row == job["row"] and all(type(x) is int and 0 <= x < (1 << 64) for x in env)
                        and eval_dag_scalar(a, env, w=64) != eval_dag_scalar(b, env, w=64),
                        "Unconfirmed counterexample")
            key = ("".join(left.split()), "".join(right.split()))
            index = seen.setdefault(key, (len(seen), outcome))
            require(index[1] == outcome, "Conflicting outcomes for duplicate pair")
            output.append((row, index[0], outcome))
    print("Calls", Counter(code for _, _, code in output), "distinct pairs",
          Counter(code for _, code in seen.values()))
    with args.output.open("x", encoding="ascii", newline="\n") as f:
        f.write("row,pair,code\n")
        for row, idx, code in output:
            f.write(f"{row},{idx},{code}\n")


if __name__ == "__main__":
    main()
