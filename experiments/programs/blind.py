"""Locked J/K trace and compiler experiments. No case-specific hints.

Z3 and integer algebra propose trace data. Both checkers must agree on
every quantity for an outcome to count. An incomplete proof is unknown.
"""
from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import csv
from hashlib import sha256
import json
from pathlib import Path
import resource
import signal
import subprocess
import sys
import time
import z3

from .count_models import schedules
from .exposure import certify, discover
from .extract import fingerprint
from .incremental import appended, grow
from .local_bundle import design
from .observation import augment, character, check_extension, find, order
from .paired import table
from .run import dumps, ROOT
from .runtime_check import alarm
from .trace_bundle import replay, scaled, sparse
from .trace_proof import columns, widths
from .trace_search import seek
from .typed import check
from tools.verify_trace import substitute

METRICS = "k log_card word flag low hits high".split()


def prepare():
    resource.setrlimit(resource.RLIMIT_CORE,(0,0))
    sys.setrecursionlimit(10000)
    signal.signal(signal.SIGALRM,alarm)


def record(data):
    return (dumps(data)+"\n").encode()


def timer():
    return time.perf_counter_ns()//1000


def propose(t,claim,r):
    p,q,j = t["left"],t["right"],t["site"]
    check(substitute(p,j)==q and fingerprint(p,q)==t["pair"],"wrong input")
    w = widths(p)[1]
    log = dict(added=0,calls=0)
    signal.setitimer(signal.ITIMER_REAL,45)
    pts = seek(p,log)
    if not pts:
        r["stage"] = log.get("status","source")
        return
    signal.setitimer(signal.ITIMER_REAL,90)
    r.update(stage="word",basis=sha256(record(pts)).hexdigest())
    sample = [augment(p,q,pt) for pt in pts]
    matrix = [row[:-1] for row in sample]
    k,size = len(pts),order(matrix,w)
    check(size==log["log_card"],"wrong row size")
    ext,pos = appended(t)
    _,_,col,extra,_ = grow(ext,pos,pts,size)
    c = dict(points=pts,extra=extra,flag=[],colors=None,
             base=scaled(columns(matrix,w,p),w),extension=[sparse(col)])
    hits = sum(row[-1] for row in sample)
    lo = hi = 0
    if claim in ("difference","loss") or hits:
        r["stage"] = "flag"
        new = find(p,q,w,character(sample,w))
        if new is None:
            return
        check_extension(sample,augment(p,q,new),w,size)
        c["flag"] = [new]
        r["stage"] = "rank"
        classes = discover(p,q,pts)
        lo,hi,n,forms = certify(p,q,pts,classes,size)
        check(n==hits,"wrong number of hits")
        c["colors"] = [dict(points=xs,normal=scaled(v,w)) for xs,v in zip(classes,forms,strict=True)]
    r.update(stage="packed",k=k,log_card=size,word=k+len(extra),flag=k+len(c["flag"]),
             low=lo,hits=hits,high=hi)
    return dict(program=p,site=j,certificate=c)


def check_trace(t,claim,out):
    r = dict(id=t["id"],pair=t["pair"],wave=t.get("wave",""),stage="source",reason="",
             basis="",goal="",**{k:-1 for k in METRICS},proposal_us=0,global_us=0,local_us=0,
             method=-1,whole="",local="",whole_size=0,local_size=0,
             global_trials="",local_trials=0,failed=-1,local_replay="",result="unknown")
    start = timer()
    old = resource.getrlimit(resource.RLIMIT_AS)
    try:
        resource.setrlimit(resource.RLIMIT_AS,(4<<30,old[1]))
        msg = propose(t,claim,r)
    except (MemoryError,z3.Z3Exception,RecursionError,ValueError,TimeoutError) as exc:
        r["reason"] = type(exc).__name__
        return r
    finally:
        signal.setitimer(signal.ITIMER_REAL,0)
        resource.setrlimit(resource.RLIMIT_AS,old)
        r["proposal_us"] = timer()-start
    if not msg:
        return r
    r["goal"] = sha256(record(msg)).hexdigest()
    (out/(r["id"]+"-goal.jsonl")).write_bytes(record(msg))
    want = {k:r[k] for k in METRICS}

    def dual(tag,plan):
        stream = record(plan)
        verdict = [replay(lang,stream,want,25 if tag=="whole" else 120)[0] for lang in ("python","js")]
        if verdict==["verified","verified"]:
            r[tag] = sha256(stream).hexdigest()
            r[tag+"_size"] = len(stream)
            (out/(r["id"]+"-"+tag+".jsonl")).write_bytes(stream)
        return "/".join(verdict)

    start = timer()
    trials = []
    for i,(bit_order,split) in enumerate(schedules(msg["program"])):
        plan = dict(msg,certificate=dict(msg["certificate"],order=bit_order,split=split))
        trials.append(dual("whole",plan))
        r["method"] = i
        if r["whole"] or timer()-start>=120000000:
            break
    r.update(global_trials=" ".join(trials),global_us=timer()-start)
    start = timer()
    plan,stats,failed = design(msg,time.monotonic()+75)
    r.update(local_trials=sum(stats.values()),failed=failed)
    if failed==-1:
        r["local_replay"] = dual("local",plan)
    r.update(local_us=timer()-start)
    if r["local"] or r["whole"]:
        r["result"] = "verified"
    return r


def compare(t,mode,out):
    """Two fresh processes at each identical order. Restriction changes
    the data calculation only. Count and flag obligations are unchanged.
    """
    p,q = t["left"],t["right"]
    check(fingerprint(p,q)==t["pair"],"wrong compiler comparison")
    attempts = []
    start = timer()
    r = dict(id=t["id"],pair=t["pair"],wave=t["wave"],mode=mode,method=-1,split=-1,order="",
             proof="",size=0,us=0,trials="",status="unknown")
    cmds = ([sys.executable,"-O","-B",str(ROOT/"tools/verify_barrel.py")],
            ["node",str(ROOT/"tools/verify_barrel.mjs")])
    for i,(bit_order,split) in enumerate(schedules(p)):
        plan = dict(order=bit_order,split=split)
        if mode!="raw":
            plan["guarded"] = True
        if mode=="short":
            plan["short"] = True
        data = record(dict(left=p,right=q,proof=plan))
        pair = []
        for cmd in cmds:
            try:
                test = subprocess.run(cmd,input=data,capture_output=True,timeout=25)
                pair.append("verified" if not test.returncode and test.stdout==b"VERIFIED\n" else
                            "rejected" if not test.returncode and test.stdout==b"REJECTED\n" else "error")
            except subprocess.TimeoutExpired:
                pair.append("timeout")
        attempts.append("/".join(pair))
        r.update(method=i,order=fingerprint(bit_order),split=split)
        if pair==["verified","verified"]:
            r.update(proof=sha256(data).hexdigest(),size=len(data),status="verified")
            (out/(r["id"]+"-"+mode+".jsonl")).write_bytes(data)
            break
        if timer()-start>=120000000:
            break
    r.update(trials=" ".join(attempts),us=timer()-start)
    return r


def work(job):
    t,tag,out,claim = job
    prepare()
    r = check_trace(t,claim,out) if tag=="control" else compare(t,tag,out)
    print(t["id"][:8],tag,r.get("stage",""),r.get("result",r.get("status")),flush=True)
    return r


def run(args):
    d = args.output
    d.mkdir(parents=True,exist_ok=False)
    cases = [json.loads(x) for x in (args.folder/"inputs.jsonl").read_text().splitlines()]
    if args.control:
        labels = {r["id"]:r["claim"] for r in table(args.folder/"defined/defined.csv")}
        check(set(labels)=={t["id"] for t in cases},"incomplete classification")
        tasks = [(t,"control",d,labels[t["id"]]) for t in cases]
    else:
        tasks = [(t,m,d,None) for t in cases for m in ("raw","masked","short")]
    with ProcessPoolExecutor(args.jobs) as pool:
        results = list(pool.map(work,tasks))
    with (d/"results.csv").open("x",encoding="ascii",newline="") as f:
        tab = csv.DictWriter(f,fieldnames=list(results[0]),lineterminator="\n")
        tab.writeheader()
        tab.writerows(results)
    print(Counter((r["wave"],r.get("mode",""),r.get("result",r.get("status"))) for r in results))


if __name__=="__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("folder",type=Path)
    ap.add_argument("output",type=Path)
    ap.add_argument("--control",action="store_true")
    ap.add_argument("--jobs",type=int,default=3)
    run(ap.parse_args())
