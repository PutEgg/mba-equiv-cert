"""Paired comparison at the same bit order, with or without guarded output bits.

The equality of the original word expressions may be expensive to represent
off the source domain. Neither variant changes the safety or liveness test.
"""
from argparse import ArgumentParser
from collections import Counter
import csv
from hashlib import sha256
import json
from pathlib import Path
import resource
import signal
import subprocess
import sys
import time

from tools.verify_barrel import diagram, Limit
from .extract import fingerprint
from .path_order import orders
from .post_e import read
from .run import ROOT, dumps
from .runtime_check import alarm
from .typed import check

FIELDS = "id pair width guarded order status nodes payload us python js"


def rotation(n):
    """Totalize the right count to zero. The final i1 shift enforces c<n."""
    check(4 <= n <= 64 and not (n & (n-1)), "width")
    count = n.bit_length()
    widths = [n, count]
    def inst(op, a, b):
        return [op, n, [a, b], [], 0]
    cast = ["zext", count, ["%a1"], [], n]
    left = dict(widths=widths, ops=[
        cast,
        ["cmp_ult", n, ["%t0", str(n)], [], 1],
        ["select", n, ["%t1","%t0","0"], [], 0],
        inst("lshr", "%a0", "%t2"),
        inst("sub", "0", "%t0"),
        inst("and", "%t4", str(n-1)),
        inst("shl", "%a0", "%t5"),
        inst("or", "%t3", "%t6"),
        ["xor", 1, ["%t1","1"], [], 0],
        ["lshr", 1, ["0","%t8"], [], 0],
    ], ret=[n, "%t7"])
    right = dict(widths=widths, ops=[cast, ["fshr", n, ["%a0","%a0","%t0"], [], 0]], ret=[n, "%t1"])
    return dict(left=left, right=right, pair=fingerprint(left,right),
                id=fingerprint("masked-rotation",n), width=n)


def replay(t, guarded, out):
    a, b = t["left"], t["right"]
    check(fingerprint(a,b) == t["pair"], "changed query")
    order = next(orders(a))
    proof = dict(order=order,split=0)
    if guarded:
        proof["guarded"] = True
    message = (dumps(dict(left=a, right=b, proof=proof))+"\n").encode()
    path = out/(t["id"]+"-"+str(int(guarded))+".jsonl")
    path.write_bytes(message)
    row = dict(id=t["id"],pair=t["pair"],width=t.get("width",0), guarded=int(guarded),
               order=fingerprint(order), status="unknown", nodes=0, payload=sha256(message).hexdigest(),
               us=0, python=0, js=0)
    start = time.perf_counter_ns()
    try:
        signal.setitimer(signal.ITIMER_REAL, 60)
        d, live, bad, diff = diagram(a,b,order,guarded=guarded)
        check(live and not bad and not diff, "claim failed")
        row.update(status="proved", nodes=len(d.nodes))
        d.ite.cache_clear()
        del d.ite
    except Limit:
        row["status"] = "limit"
    except TimeoutError:
        row["status"] = "timeout"
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
    row["us"] = (time.perf_counter_ns()-start)//1000
    if guarded or row["status"] == "proved":
        for key, cmd in (("python", [sys.executable, "-O", "-B", str(ROOT/"tools/verify_barrel.py")]),
                         ("js", ["node", str(ROOT/"tools/verify_barrel.mjs")])):
            try:
                p = subprocess.run(cmd, input=message, capture_output=True, timeout=180)
                row[key] = int(p.returncode == 0 and p.stdout == b"VERIFIED\n")
            except subprocess.TimeoutExpired:
                row[key] = -1
    print(t["id"][:8], row["width"], guarded, row["nodes"], row["status"], row["python"], row["js"],
          flush=True)
    return row


def run(args):
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    signal.signal(signal.SIGALRM, alarm)
    sys.setrecursionlimit(10000)
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=False)
    cases = [rotation(n) for n in (4, 8, 16, 32, 64)]
    if args.inputs:
        cases.extend(read(args.inputs))
    counts = Counter()
    with (out/"masked.csv").open("x", encoding="ascii", newline="") as fp:
        tab = csv.DictWriter(fp,fieldnames=FIELDS.split(),lineterminator="\n")
        tab.writeheader()
        for t in cases:
            for masked in (True, False):
                row = replay(t, masked, out)
                tab.writerow(row)
                fp.flush()
                counts[masked, row["status"], row["python"] == row["js"] == 1] += 1
    print(counts)


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("output", type=Path)
    ap.add_argument("--inputs", type=Path)
    run(ap.parse_args())
