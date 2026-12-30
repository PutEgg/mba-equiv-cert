"""Sensitivity of a fixed accepted window proof to deleting bit identifications."""
import argparse
from collections import Counter
import gzip
import json
from pathlib import Path
import subprocess
from .run import dumps, tasks, ROOT
from .extend import name
from tools.verify_words import verify


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("inputs", type=Path)
    ap.add_argument("results", type=Path)
    ap.add_argument("output", type=Path)
    args = ap.parse_args()
    source = {(k, n): (a, b, w) for k, n, _, w, a, b in tasks(args.inputs)}
    proof_file = args.results/"extended.jsonl"
    rows, messages, expected = [], [], []
    for r in map(json.loads, proof_file.read_text().splitlines()):
        if r.get("rule") != "window" or r["status"] != 1:
            continue
        key = r["id"], r["n"]
        a, b, w = source[key]
        cert = json.loads(gzip.decompress((args.results/"evidence"/name(r)).read_bytes()))["certificate"]
        links = cert["links"]
        aligned = [[x, y] for x, y in links if x % w == y % w]
        row = dict(id=r["id"], n=r["n"], links=len(links), offset=len(links)-len(aligned))
        for field, subset in (("full", links), ("same", aligned), ("fresh", [])):
            trial = cert | {"links": subset}
            valid = verify(a, b, w, trial)
            messages.append(dumps(dict(left=a, right=b, width=w, certificate=trial)))
            expected.append("VERIFIED" if valid else "REJECTED")
            row[field] = int(valid)
        if not row["full"]:
            raise ValueError(key)
        rows.append(row)
    if messages:
        proc = subprocess.run(["node", str(ROOT/"tools/verify_words.mjs"), "--jsonl"],
                              input="\n".join(messages)+"\n", text=True, capture_output=True,
                              check=True, timeout=600)
        if proc.stdout.splitlines() != expected:
            raise ValueError("consumer disagreement")
    with args.output.open("x") as fp:
        for row in rows:
            print(dumps(row), file=fp)
    print(Counter((r["n"] == 0, r["same"], r["fresh"]) for r in rows))


if __name__ == "__main__":
    main()
