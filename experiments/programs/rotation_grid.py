"""Follow-up: a rotation comparison with two crossing periods.

The family exercises non-power-of-two element widths. The small audit checks
the unguarded equality and all half-size cuts of the data for two widths.
The diagram counts are for one concrete order only.
"""
from argparse import ArgumentParser
from collections import Counter
import csv
from itertools import combinations
from pathlib import Path
import resource
import signal
import sys

from .extract import fingerprint
from .guarded import FIELDS, replay
from .runtime_check import alarm
from .typed import check


def crossing(t):
    check(2 <= t <= 7, "grid size")
    n = t*(t+1)
    b = (2*n-1).bit_length()
    widths = [n,b]
    cast = ["zext",b,["%a1"],[],n]
    ops = [cast]

    def op(name, *args, width=n):
        ops.append([name, width, [str(a) for a in args], [], int(name.startswith("cmp_"))])
        return "%t"+str(len(ops)-1)

    # c < 4n. Three conditional subtractions suffice even off-domain.
    c, r = "%t0", "%t0"
    valid = op("cmp_ult", c, n)
    for _ in range(3):
        r = op("select", op("cmp_ult", r, n), r, op("sub", r, n))
    k = op("select", valid, c, 0)
    l = op("select", op("cmp_eq", r, 0), 0, op("sub", n, r))
    value = op("or", op("lshr", "%a0", k), op("shl", "%a0", l))
    op("lshr", 0, op("xor", valid, 1, width=1), width=1)
    left = dict(widths=widths, ops=ops, ret=[n,value])
    funnel = ["fshr",n,["%a0","%a0",c],[],0]
    right = dict(widths=widths, ops=[cast,funnel],ret=[n,"%t1"])
    return dict(id=fingerprint("grid",n),pair=fingerprint(left,right),
                width=n,left=left,right=right)


def audit(t):
    """Use integers and explicit truth tables, without a diagram package."""
    check(t in (2,3), "small audit only")
    n = t*(t+1)
    mask = (1 << n)-1
    counts = range(1 << (2*n-1).bit_length())
    equal = {j:set() for j in (t,t+1)}
    for c in counts:
        r = c % n
        for x in range(1 << n):
            a = (x >> (c if c < n else 0)) | ((x << (-c % n)) & mask)
            b = ((x | (x << n)) >> r) & mask
            check((a == b) == (c < n or x == b), "invalid-count characterization")
            if c-n in equal and a == b:
                equal[c-n].add(x)
    check(all(len(values)==1<<j for j,values in equal.items()), "periodic words")
    cuts = Counter()
    for first in combinations(range(n), n//2):
        prefix = sum(1 << i for i in first)
        split = []
        for j, values in equal.items():
            parts = {}
            for x in values:
                parts.setdefault(x & prefix, set()).add(x & ~prefix)
            nonzero = len({frozenset(v) for v in parts.values()})
            d = len({i%j for i in first} & {i%j for i in range(n) if not (prefix >> i)&1})
            check(nonzero == 1<<d, "residual count")
            split.append(d)
        check(max(split) >= (t+1)//2, "cut lower bound")
        cuts[max(split)] += 1
    return n, len(counts)*(1<<n), sum(cuts.values()), min(cuts)


def run(out):
    resource.setrlimit(resource.RLIMIT_CORE, (0,0))
    signal.signal(signal.SIGALRM, alarm)
    sys.setrecursionlimit(10000)
    out.mkdir(parents=True,exist_ok=False)
    with (out/"grid.csv").open("x",encoding="ascii",newline="") as f:
        tab = csv.DictWriter(f,fieldnames=FIELDS.split(),lineterminator="\n")
        tab.writeheader()
        for t in range(2,8):
            case = crossing(t)
            for guarded in (True,False):
                tab.writerow(replay(case,guarded,out))
                f.flush()


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("output", type=Path, nargs="?")
    args = ap.parse_args()
    for t in (2,3):
        print("width, assignments, cuts, min max split", audit(t), flush=True)
    if args.output:
        run(args.output.resolve())
