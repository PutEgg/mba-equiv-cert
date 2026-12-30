"""Unscored checks on the three F return equalities with no initial diagram/portfolio proof."""
from argparse import ArgumentParser
import csv
from hashlib import sha256
from pathlib import Path
import subprocess
import sys
import time

from .barrel import check_order, orders, points
from .post_e import index, read, wire
from .run import ROOT, dumps
from .typed import check
from .lower import lower
from .runtime import read as body
from tools.verify_barrel import Limit
from tools.verify_prefix import abstract


def propose(x, y):
    k = 0
    for a, b in zip(x["ops"], y["ops"]):
        if a != b or a[3]:
            break
        k += 1
    prefixes = [k, 0] if k else [0]
    for n in prefixes:
        if n:
            for witness in points(x["widths"]):
                try:
                    left, right = abstract(x, y, n, witness)
                    break
                except ValueError:
                    pass
            else:
                continue
        else:
            left, right = x, y
        for order, split in orders(left):
            try:
                total, live, unsafe, point = check_order(left, right, order, split)
            except (Limit, RecursionError):
                continue
            if live and not unsafe and point is None:
                proof = dict(order=order, split=split)
                if n:
                    proof.update(point=witness, prefix=n)
                return ("prefix" if n else "barrel"), total, proof
    return "unknown", 0, None


def run(opt):
    sys.setrecursionlimit(10000)
    f, results = opt.wave, opt.output
    results.mkdir(exist_ok=False, parents=True)
    cases, terms = index(f/"literal/inputs.jsonl"), index(f/"literal/terms.jsonl")
    data = []
    for key in ("runtime", "literal"):
        files = "runtime/full/status.jsonl" if key == "runtime" else "projection/precision.jsonl"
        failures = [r["id"] for r in read(f/files) if r["status"] != 1 and r.get("n", 0) == 0]
        for uid in failures:
            if key == "runtime":
                original = index(f/"runtime/inputs.jsonl")[uid]
                a, b = original["left"], original["right"]
            else:
                a, b = [wire(terms[uid][side]) for side in ("lhs", "rhs")]
                check(all(lower(body(z), cases[uid]["width"])[0] == cases[uid][name]
                          for name, z in (("left", a), ("right", b))), "unexpected projection")
            start = time.perf_counter_ns()
            mode, size, proof = propose(a, b)
            t = (time.perf_counter_ns()-start)//1000
            print(key, uid[:8], mode, size, t, flush=True)
            row = dict(id=uid, method=mode, nodes=size, prefix=0, hash="", us=t, python_us=0, node_us=0)
            if proof:
                msg = (dumps(dict(left=a, right=b, proof=proof))+"\n").encode()
                (results/(uid+".jsonl")).write_bytes(msg)
                row.update(hash=sha256(msg).hexdigest(), prefix=proof.get("prefix", 0))
                base = ROOT/"tools"/("verify_"+mode)
                for tag, cmd in (("python", [sys.executable, "-B", "-O", str(base)+".py"]),
                                 ("node", ["node", str(base)+".mjs"])):
                    start = time.perf_counter_ns()
                    run = subprocess.run(cmd, input=msg, capture_output=True, timeout=180, check=True)
                    check(run.stdout == b"VERIFIED\n", tag+" rejected "+mode)
                    row[tag+"_us"] = (time.perf_counter_ns()-start)//1000
            data.append(row)
    with (results/"extra.csv").open("x", encoding="ascii", newline="") as fp:
        writer = csv.DictWriter(fp, fieldnames=list(data[0]), lineterminator="\n")
        writer.writeheader()
        writer.writerows(data)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("wave", type=Path)
    parser.add_argument("output", type=Path)
    run(parser.parse_args())
