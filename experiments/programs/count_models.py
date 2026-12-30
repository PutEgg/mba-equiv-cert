"""Post-hoc model counts on complete signedness controls.

Measure the entire finite domain. Every count is an integer. Distinguish
a lost return from a changed value. Never infer a zero from an unresolved run.
"""
from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import csv
from functools import lru_cache
import json
from pathlib import Path
import resource
import signal
import subprocess
import sys
import time

from tools.verify_barrel import Diagram, Limit, check_inputs, execute
from .extract import fingerprint
from .path_order import orders, priorities
from .post_e import read
from .run import ROOT, dumps
from .runtime_check import alarm
from .typed import check


def total(d, root):
    """Count assignments by summing the suffix volumes of the two cofactors."""
    def extend(u, level):
        skip = d.nodes[u][0]-level
        check(skip >= 0, "back edge")
        return count(u) << skip

    @lru_cache(None)
    def count(u):
        if u < 2:
            return u
        i, lo, hi = d.nodes[u]
        return extend(lo,i+1)+extend(hi,i+1)

    return extend(root,0)


def assignment_order(a,b,order):
    ns = check_inputs(a,b)
    check(sorted(order) == [[j,k] for j,n in enumerate(ns) for k in range(n)], "bit order")
    return ns


def part(a,b,order,split,fixed):
    ns = assignment_order(a,b,order)
    d = Diagram(order[split:])
    try:
        xs = [[None]*n for n in ns]
        for i,(j,k) in enumerate(order):
            xs[j][k] = (fixed >> i)&1 if i<split else d.intern(i-split,0,1)
        inputs = list(map(tuple,xs))
        (s,l,g),(t,r,h) = (execute(d,p,inputs) for p in (a,b))
        dl, dr = d.both(l,g), d.both(r,h)
        shared = d.both(dl,dr)
        same = 1
        for v,w in zip(s,t,strict=True):
            eq = d.inv(d.xor(d.both(shared,v),d.both(shared,w)))
            same = d.both(same,eq)
        diff = d.inv(same)
        vals = [total(d,u) for u in (dl,dr,shared,diff)]
        return dict(live=vals[0], target=vals[1], lost=vals[0]-vals[2],
                    gain=vals[1]-vals[2], different=vals[3]),len(d.nodes)
    finally:
        d.ite.cache_clear()
        del d.ite


def exact(a,b,order,split=0):
    check(type(split) is int and 0 <= split <= min(6,len(order)), "split")
    counts = Counter()
    size = 0
    for fixed in range(1<<split):
        result,nodes = part(a,b,order,split,fixed)
        counts.update(result)
        size = max(size,nodes)
    return dict(counts),size


def independent(a,b,order,split=0):
    data = dumps(dict(left=a,right=b,order=order,split=split))+"\n"
    p = subprocess.run(["node", str(ROOT/"experiments/programs/count_models.mjs")],
                       input=data, text=True, capture_output=True, timeout=90)
    check(p.returncode==0,"independent execution failed")
    return json.loads(p.stdout)


def schedules(a):
    yield from ((o,0) for o in orders(a))
    # After the four unsplit trials, condition on high bits of the low
    # count words, interleaving equal-significance positions.
    bits = max([*a["widths"],*(max(v[1],v[4]) for v in a["ops"])])
    first = priorities(a)
    base = list(orders(a))[1]
    focus = [bit for bit in base if bit[0] in first and bit[1] < (bits-1).bit_length()]
    for split in range(1,min(4,len(focus))+1):
        prefix = focus[:split]
        yield prefix+[bit for bit in base if bit not in prefix],split


def one(t):
    resource.setrlimit(resource.RLIMIT_CORE,(0,0))
    sys.setrecursionlimit(10000)
    signal.signal(signal.SIGALRM,alarm)
    uid = t["id"]
    a,b = t["left"],t["right"]
    check(fingerprint(a,b)==t["pair"],"query key")
    row = dict(id=uid, pair=t["pair"], bits=sum(a["widths"]), status="unknown",
               method=-1, split=-1, order="", live="", target="", lost="", gain="", different="",
               python=0, js=0, prior="", us=0)
    prior = []
    start = time.perf_counter_ns()
    for j,(order,split) in enumerate(schedules(a)):
        try:
            signal.setitimer(signal.ITIMER_REAL,45)
            counts,nodes = exact(a,b,order,split)
        except Limit:
            prior.append("limit")
            continue
        except TimeoutError:
            prior.append("timeout")
            continue
        finally:
            signal.setitimer(signal.ITIMER_REAL,0)
        try:
            reply = independent(a,b,order,split)
        except subprocess.TimeoutExpired:
            prior.append("js-timeout")
            continue
        if reply.get("status")=="limit":
            prior.append("js-limit")
            continue
        check({k:int(v) for k,v in reply["counts"].items()}==counts,"count disagreement")
        row.update(status="counted",method=j,split=split,order=fingerprint(order),python=nodes,js=reply["nodes"],**counts)
        break
    row.update(us=(time.perf_counter_ns()-start)//1000,prior=" ".join(prior))
    print(uid[:8], row["method"], row["prior"], row["live"], row["lost"], row["different"], flush=True)
    return row


def run(args):
    out = args.output
    out.mkdir(parents=True,exist_ok=False)
    tasks = read(args.inputs)
    with ProcessPoolExecutor(args.jobs) as pool:
        result = list(pool.map(one,tasks))
    print(Counter(r["status"] for r in result))
    with (out/"models.csv").open("x",encoding="ascii",newline="") as fp:
        ds = csv.DictWriter(fp,fieldnames=list(result[0]),lineterminator="\n")
        ds.writeheader()
        ds.writerows(result)


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("inputs",type=Path)
    ap.add_argument("output",type=Path)
    ap.add_argument("--jobs",type=int,default=2)
    run(ap.parse_args())
