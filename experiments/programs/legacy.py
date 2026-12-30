"""Repeat the wave A search on privately supplied historical program rows."""
import argparse
from collections import Counter
import csv
import json
from pathlib import Path
import subprocess
import sys

# Deliberately use the implementation in the selected working checkout.
sys.path.insert(0, str(Path.cwd()))
from experiments.programs.run import one_subprocess, dumps


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("inputs", type=Path, help="136 locked B1 program rows, with obf, out and width")
    ap.add_argument("out", type=Path)
    args = ap.parse_args()
    data = list(map(json.loads, args.inputs.read_text().splitlines()))
    if len(data) != 136 or any(x["width"] != 64 for x in data):
        raise ValueError("not the historical 64-bit subset")
    results = []
    replay = []
    rules = ["", "cover", "scaled", "factor", "diagram"]
    for i, item in enumerate(data):
        left, right = item["obf"], item["out"]
        res = one_subprocess("shift", item["width"], left, right, None)
        row = dict(index=i, rightshift=int(">>" in left or ">>" in right),
                   status=res["status"], rule=0, size=0, python=0, js=0)
        results.append(row)
        if res["status"] == 1:
            proof = res["proof"]
            row.update(rule=rules.index(proof["rule"]), size=len(dumps(proof)))
            replay.append(dumps(dict(left=left, right=right, width=64, certificate=proof)))
    payload = "\n".join(replay)+"\n"
    for key, cmd in [("python", [sys.executable, "-B", "-O", "-c",
                                "import json,sys\nfrom tools.verify_shift import verify\n"
                                "for t in sys.stdin: print('VERIFIED' if verify(**json.loads(t))"
                                " else 'REJECTED')"]),
                     ("js", ["node", "tools/verify_shift.mjs", "--jsonl"])]:
        out = subprocess.run(cmd, input=payload, text=True, capture_output=True, check=True, timeout=300)
        for row, msg in zip((r for r in results if r["status"] == 1), out.stdout.splitlines(), strict=True):
            row[key] = int(msg == "VERIFIED")
    for row in results:
        if row["status"] == 1 and not (row["python"] and row["js"]):
            row["status"] = 4
    with args.out.open("x", encoding="ascii", newline="") as fp:
        writer = csv.DictWriter(fp, fieldnames=list(results[0]), lineterminator="\n")
        writer.writeheader()
        writer.writerows(results)
    print(Counter((r["status"], rules[r["rule"]], r["rightshift"]) for r in results))


if __name__ == "__main__":
    main()
