"""Secondary witness for the one unresolved offset control in wave C."""
from argparse import ArgumentParser
import json
from pathlib import Path
import subprocess
from .run import ROOT, tasks, dumps
from tools.verify_precision import counterexample

CASE = "cc4403d6765344cfaaa186e35b08fafe09e05e07b84d3ea7cf34a278fcf7fac5"
# Proposed by cvc5 after the primary run. Replay uses no solver.
POINT = {"x0": "558039040", "x1": "1025"}


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("inputs", type=Path)
    args = ap.parse_args()
    row, = (r for r in tasks(args.inputs) if r[0] == CASE and r[1] == -1)
    _, _, _, w, a, b = row
    msg = dumps(dict(left=a, right=b, width=w, assignment=POINT))
    ok = counterexample(a, b, w, POINT)
    out = subprocess.run(["node", str(ROOT/"tools/verify_precision.mjs"), "--jsonl"], check=True,
                         input=msg+"\n", text=True, capture_output=True)
    if not ok or out.stdout.strip() != "VERIFIED":
        raise ValueError("witness failed")
    print("Confirmed different outputs on a concrete input. Primary result remains unknown.")


if __name__ == "__main__":
    main()
