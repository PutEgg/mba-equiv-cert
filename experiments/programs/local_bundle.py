"""Derive local obligations for the exact same trace bundles.

Search may fail or time out. The two independent consumers check the
proposed plans again from scratch, including all original point lists.
"""
from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from copy import deepcopy
import csv
from hashlib import sha256
import json
from pathlib import Path
import resource
import signal
import sys
import time

from tools.trace_cut import goals, verify_cut
from tools.verify_barrel import Limit
from tools.verify_trace import decode, equations, substitute, flag_parts
from .paired import table
from .run import dumps
from .runtime_check import alarm
from .trace_bundle import replay
from .typed import check


def jobs(msg):
    p,j,c = msg["program"],msg["site"],msg["certificate"]
    n = len(p["widths"])+len(p["ops"])+1
    w = max([*p["widths"],*(max(op[1],op[4]) for op in p["ops"])])
    info = {"base":decode(c["base"],w,n),"extension":decode(c["extension"],w,n+1),
            "pass":None,"fail":None}
    if c["colors"] is not None:
        for i,kind in enumerate(("pass","fail")):
            info[kind] = decode(c["colors"][i]["normal"],w,n)
        if "flag_extension" in c:
            q = decode([c["flag_extension"]],w,n+1)[0]
            for key,eq in zip(("pass","fail"),flag_parts(q,w),strict=True):
                info[key].append(eq)
    return (p,substitute(p,j),j,w),list(goals(info))


def cones(p,j,kind,col):
    m = len(p["widths"])+1
    ops = p["ops"]
    n = len(ops)
    pred = [{int(x[2:]) for x in args if x.startswith("%t")} for _,_,args,_,_ in ops]
    guards = {i for i,(name,_,_,fs,_) in enumerate(ops) if fs or name in ("lshr","shl","ashr")}
    seed = {i for i in range(n) if col and col[m+i]}
    def levels(s,stops=frozenset()):
        s = set(s)
        while True:
            yield s
            more = set().union(*(pred[k] for k in s))-s-stops
            if not more:
                break
            s = s | more
    count = {int(args[1][2:]) for op,_,args,_,_ in ops if op in ("lshr","shl","ashr")
             and args[1].startswith("%t")}
    if kind=="base":
        if seed:
            yield {max(seed)}
            yield seed-{min(seed)}
            yield seed
            yield set(range(min(seed)+1,max(seed)+1))
            yield from levels({max(seed)},count)
            yield from levels({max(seed)})
            yield from levels(seed)
        interest = {("%t"+str(q-m)) if q>=m else ("%a"+str(q-1))
                    for q,a in enumerate(col) if q and a}
        for i in sorted(guards):
            if interest.intersection(ops[i][2]):
                yield from levels(seed|{i})
        for i in sorted(guards):
            if pred[i]&seed:
                yield from levels(seed|{i})
    elif kind=="extension":
        yield from levels({j},count)
        yield from levels({j})
        yield from levels(seed|{j})
    else:
        affected = {j}
        prefixes = [affected]
        for i in range(j+1,n):
            if pred[i]&affected:
                affected = affected|{i}
                prefixes.append(affected)
        starts = list(reversed(prefixes)) if kind!="safe" else prefixes
        if kind!="safe" and seed:
            yield seed|{j}
        for s in starts:
            yield s
        if kind=="safe":
            for s in starts[:4]:
                for layer in list(levels(s))[1:3]:
                    yield layer
        if seed:
            yield from levels(seed|{j})
        for s in starts:
            yield from levels(s,count)
        for s in starts:
            yield from levels(s)
            if seed:
                yield from levels(s|seed)
    yield seed|guards|({j} if kind!="base" else set())
    yield set(range(n))


def choices(p,j,goal):
    kind,col = goal
    if kind in ("base","extension","safe"):
        yield [4,[]]
    seen = set()
    groups = []
    for group in cones(p,j,kind,col):
        key = tuple(sorted(group))
        if key not in seen:
            groups.append(key)
            seen.add(key)

    ops = p["ops"]
    variable = {i for i,(v,_,x,_,_) in enumerate(ops)
                if v in ("lshr","ashr","shl") and x[1].startswith("%")}
    delayed = []
    for group in groups:
        if variable.isdisjoint(group):
            yield [0,list(group)]
            delayed.append([3,list(group)])
            continue
        # For large dependent cones, partition at the changed operator.
        # A full alternative order can also help when there is no split.
        if kind in ("pass","fail") and len(group)>=24 and j in variable:
            yield [6,list(range(len(ops)))]
        yield [1,list(group)]
        yield [2,list(group)]
        if j in group and j in variable:
            delayed += [[mode,list(group)] for mode in (7,6)]
        delayed += [[mode,list(group)] for mode in (3,0)]
    yield from delayed


def design(msg,deadline,per=1.8):
    task = deepcopy(msg)
    cert = task["certificate"]
    for key in ("order","split","trim"):
        cert.pop(key,None)
    cert["cuts"] = []
    env,goals_ = jobs(task)
    trials = Counter()
    for i,goal in enumerate(goals_):
        for plan in choices(env[0],env[2],goal):
            if time.monotonic()>=deadline:
                return task,trials,i
            signal.setitimer(signal.ITIMER_REAL,10.0 if plan[0]>=5 else per)
            try:
                verify_cut(*env,goal,plan,equations)
            except (Limit,TimeoutError,RecursionError,ValueError) as e:
                trials[type(e).__name__] += 1
                continue
            finally:
                signal.setitimer(signal.ITIMER_REAL,0)
            cert["cuts"].append(plan)
            trials["verified"] += 1
            break
        else:
            return task,trials,i
    return task,trials,-1


def one(args):
    folder,original,out = args
    uid = original["id"]
    sys.setrecursionlimit(10000)
    resource.setrlimit(resource.RLIMIT_CORE,(0,0))
    signal.signal(signal.SIGALRM,alarm)
    raw = (folder/(uid+".jsonl")).read_bytes()
    check(sha256(raw).hexdigest()==original["proof"],"changed bundle input")
    msg = json.loads(raw)
    expected = {k:int(original[k]) for k in ("k","log_card","word","flag","low","hits","high")}
    start = time.perf_counter_ns()
    target,stats,failed = design(msg,time.monotonic()+75)
    cuts = target["certificate"]["cuts"]
    r = {k:original[k] for k in ("id","pair","basis","equations")}
    r.update(expected)
    r.update(parent=original["proof"],proof="",size=0,failed=failed,
             total=len(jobs(msg)[1]),solved=len(cuts),linear=cuts.count([4,[]]),
             widest=max((len(x[1]) for x in cuts),default=0),
             trials=sum(stats.values()),timeouts=stats["TimeoutError"],limits=stats["Limit"],
             search_us=(time.perf_counter_ns()-start)//1000)
    data = (dumps(target)+"\n").encode()
    (out/(uid+".jsonl")).write_bytes(data)
    if failed==-1:
        r.update(proof=sha256(data).hexdigest(),size=len(data))
    for k in ("python","js"):
        start = time.perf_counter_ns()
        state,details = replay(k,data,expected,120) if failed==-1 else ("skip",{})
        r[k] = state
        r[k+"_us"] = (time.perf_counter_ns()-start)//1000 if failed==-1 else 0
        for key in ("nodes","calls","terms"):
            r[k+"_"+key] = details.get(key,0)
    print(uid[:8],r["python"],r["js"],failed,r["total"],r["search_us"]//1000,flush=True)
    return r


def run(args):
    folder,out = args.bundles,args.output
    out.mkdir(exist_ok=False,parents=True)
    tasks = [(folder,r,out) for r in table(folder/"evidence.csv")
             if not args.misses or r["python"]!="verified" or r["js"]!="verified"]
    check(bool(tasks),"empty study")
    with ProcessPoolExecutor(args.jobs) as pool:
        report = list(pool.map(one,tasks))
    with (out/"evidence.csv").open("x",newline="",encoding="ascii") as fp:
        tab = csv.DictWriter(fp,fieldnames=list(report[0]),lineterminator="\n")
        tab.writeheader()
        tab.writerows(report)
    print(Counter((r["python"],r["js"]) for r in report))


if __name__=="__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("bundles",type=Path)
    ap.add_argument("output",type=Path)
    ap.add_argument("--jobs",type=int,default=2)
    ap.add_argument("--misses",action="store_true")
    run(ap.parse_args())
