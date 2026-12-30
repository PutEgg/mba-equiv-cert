"""Small exhaustive checks of the guarded decision-diagram mode, with flags."""
from collections import Counter
from itertools import product
import subprocess
import sys

from .audit_barrel import example
from .run import dumps, ROOT
from .typed import check


def pairs(n):
    mask = (1 << n)-1
    inputs = list(product(range(mask+1),repeat=2))
    ops = {"add": [(),("nsw",),("nuw",)], "sub": [(),("nsw",),("nuw",)],
           "mul": [(),("nsw",),("nuw",)], "or": [(),("disjoint",)], "xor": [()], "and": [()],
           "lshr": [(),("exact",)], "ashr": [(),("exact",)], "shl": [(),("nsw",),("nuw",)]}

    def signed(i):
        return (i ^ (1 << (n-1)))-(1 << (n-1))

    def calc(op, flags, x, y):
        valid = op not in ("lshr", "ashr", "shl") or y < n
        a, b = signed(x), signed(y)
        value = {"add": x+y, "sub": x-y, "mul": x*y, "and": x&y, "xor": x^y,
                 "or": x|y, "lshr": x>>y, "ashr": a>>y, "shl": x<<y}[op]
        ok = True
        if "nsw" in flags:
            v = {"add": a+b, "sub": a-b, "mul": a*b, "shl": a<<y}[op]
            ok = -(1 << (n-1)) <= v < 1 << (n-1)
        if "nuw" in flags:
            ok = 0 <= value <= mask
        if "disjoint" in flags:
            ok = x&y == 0
        if "exact" in flags:
            ok = (value << y)&mask == x
        return valid, ok, value&mask

    items = [(example(n, op, f), [calc(op,f,*pt) for pt in inputs])
             for op, fs in ops.items() for f in fs]
    order = [[i,j] for i in range(2) for j in range(n)]
    for i, (a, src) in enumerate(items):
        for j, (b, dst) in enumerate(items):
            ok = any(p[0] for p in src) and all(not valid or (g and e and h and x == y)
                for (valid,g,x),(e,h,y) in zip(src,dst,strict=True))
            msg = dict(left=a,right=b,proof=dict(guarded=True,order=order,split=(i+j) % 3))
            yield msg, ok, len(inputs)


def audit(short=False):
    jobs = [r for n in range(1,5) for r in pairs(n)]
    if short:
        for msg,_,_ in jobs:
            msg["proof"]["short"] = True
    data = "".join(dumps(msg)+"\n" for msg, _, _ in jobs)
    outcomes = ["VERIFIED" if value else "REJECTED" for _, value, _ in jobs]
    for command in ([sys.executable, "-B", "-O", str(ROOT/"tools/verify_barrel.py")],
                    ["node", str(ROOT/"tools/verify_barrel.mjs")]):
        child = subprocess.run(command, input=data, capture_output=True, check=True, text=True, timeout=150)
        check(child.stdout.splitlines() == outcomes, "guarded comparison failed")
    print(len(jobs), sum(r[-1] for r in jobs), Counter(outcomes))


if __name__ == "__main__":
    audit()
    audit(short=True)
