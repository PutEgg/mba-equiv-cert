"""Pack a source minimum, an extra reading, a failure bit and both hit bounds.

The message contains the program, chosen site, candidate inputs, sparse
modular equations and diagram order. It contains no solver output or theorem.
"""
from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import csv
from hashlib import sha256
import json
from pathlib import Path
import resource
import subprocess
import sys
import time

from .count_models import schedules
from .exposure import certify
from .incremental import appended, certificate
from .paired import load_points, table
from .post_e import read
from .run import dumps, ROOT
from .trace_proof import at, columns, widths
from .typed import check


def sparse(v):
    return [[i,str(x)] for i,x in enumerate(v) if x]


def scaled(forms,w):
    return [sparse([x<<(w-s) for x in q]) for s,q in forms]


def pack(case,folders,trace,ext,flag,interval):
    uid = case["id"]
    source,word,obs,bounds = folders
    src,target = case["left"],case["right"]
    derived,site = appended(case)
    w = widths(src)[1]
    old = load_points(source/uid/"points.json",trace["payload"])
    extra = load_points(word/(uid+".json"),ext["proof"])
    matrix = [at(src,pt) for pt in old]
    full = [at(derived,pt) for pt in old+extra]
    h,col = certificate(full,w,int(trace["log_card"]),site)
    check(h==int(ext["final"]), "wrong word size")
    msg = dict(points=old,extra=extra,flag=[],colors=None,
               base=scaled(columns(matrix,w,src),w),extension=[sparse(col)])
    if interval:
        left = load_points(bounds/(uid+".json"),interval["proof"])
        lo,hi,hits,forms = certify(src,target,old,left,int(trace["log_card"]))
        check([lo,hits,hi]==[int(interval[k]) for k in ("low","hits","high")],"different endpoints")
        msg["colors"] = [dict(points=pts,normal=scaled(eq,w)) for pts,eq in zip(left,forms,strict=True)]
        msg["flag"] = [load_points(obs/(uid+".json"),flag["proof"])]
    return dict(program=src, site=case["site"], certificate=msg)


def expected(trace,ext,flag,bounds):
    return dict(k=int(trace["k"]),log_card=int(trace["log_card"]),word=int(ext["new"]),flag=int(flag["new"]),
                low=int(bounds["low"]) if bounds else 0,hits=int(flag["hits"]),
                high=int(bounds["high"]) if bounds else 0)


def replay(consumer,data,summary,limit):
    if consumer=="python":
        cmd = [sys.executable,"-O","-B",str(ROOT/"tools/verify_trace.py")]
    else:
        cmd = ["node",str(ROOT/"tools/verify_trace.mjs")]
    try:
        child = subprocess.run(cmd,input=data,capture_output=True,timeout=limit)
    except subprocess.TimeoutExpired:
        return "timeout",{}
    if child.returncode:
        return "error",{}
    if child.stdout.strip()==b"REJECTED":
        # Includes a potential budget overrun. Do not draw a verdict from it.
        return "rejected",{}
    details = json.loads(child.stdout)
    check(all(details[key]==value for key,value in summary.items()), "different result")
    return "verified",details


def work(job):
    t,dirs,base,ext,flag,interval,ordering,out = job
    resource.setrlimit(resource.RLIMIT_CORE,(0,0))
    uid = t["id"]
    cert = pack(t,dirs,base,ext,flag,interval)
    summary = expected(base,ext,flag,interval)
    trials = list(schedules(t["left"]))
    indices = [int(ordering["method"])] if ordering is not None else range(len(trials))
    r = dict(id=uid,pair=t["pair"],basis=base["payload"],proof="",size=0,method=-1,split=-1,
             equations=len(cert["certificate"]["base"]),**summary)
    times = Counter()
    attempts = []
    for i in indices:
        order, split = trials[i]
        cert["certificate"].update(order=order,split=split)
        data = (dumps(cert)+"\n").encode()
        r.update(method=i, split=split, proof=sha256(data).hexdigest(),size=len(data))
        for k in ("python","js"):
            if k=="js" and r["python"]!="verified" and ordering is None:
                state,details = "skip",{}
            else:
                start = time.perf_counter_ns()
                state,details = replay(k,data,summary,180 if ordering else 25)
                times[k] += (time.perf_counter_ns()-start)//1000
            r[k]=state
            r[k+"_us"]=times[k]
            for name in ("nodes","calls","terms"):
                r[k+"_"+name] = int(details.get(name,0))
        attempts.append(r["python"]+"/"+r["js"])
        if r["python"]==r["js"]=="verified" or sum(times.values())>=120000000:
            break
    (out/(uid+".jsonl")).write_bytes(data)
    r["trials"] = " ".join(attempts)
    print(uid[:8],r["python"],r["js"],r["method"],r["python_us"]//1000,flush=True)
    return r


def run(args):
    out = args.output.resolve()
    out.mkdir(exist_ok=False,parents=True)
    def fetch(p):
        return {r["id"]:r for r in table(p)}
    prescribed = fetch(args.models/"models.csv") if args.models else {}
    check(not args.earlier or not args.models,"conflicting modes")
    jobs = []
    for folder in args.samples:
        source = folder/"refinement"
        repair = {}
        word = folder/"word"
        obs = folder/"observation"
        bounds = folder/"bounds"
        if args.earlier:
            group = folder.name
            check(group in ("F","G","H"),"earlier sample directory")
            post = folder.parent/("after"+group)
            bounds = post/"exposure3"
            if group!="H":
                word=post/"inc1"
            if group=="F":
                obs=post/"obs1"
            if group=="G":
                repair=fetch(post/"expanded/refine.csv")
        base=fetch(source/"refine.csv")
        ext=fetch(word/"incremental.csv")
        flag=fetch(obs/"observation.csv")
        interval=fetch(bounds/"exposure.csv")
        comparison=fetch(folder/"defined/defined.csv")
        for t in read(folder/"sign/inputs.jsonl"):
            j = t["id"]
            a = repair.get(j,base[j])
            d = (post/"expanded" if j in repair else source, word, obs, bounds)
            check(a["payload"]==ext[j]["payload"] and (j in interval)==
                  (comparison[j]["status"] in ("difference","loss")), "trace provenance")
            f = flag[j]
            if f["method"]=="missing":
                check(j in repair and comparison[j]["status"]=="equal","no zero proof")
                f = dict(f, new=a["k"],payload=a["payload"])
            check(f["payload"]==a["payload"], "failure input mismatch")
            if args.models:
                check(prescribed[j]["pair"]==t["pair"],"comparison key")
            jobs.append((t,d,a,ext[j],f,interval.get(j),prescribed.get(j),out))
    check(len({r[0]["id"] for r in jobs})==len(jobs),"duplicate input")
    with ProcessPoolExecutor(args.jobs) as pool:
        report = list(pool.map(work,jobs))
    with (out/"evidence.csv").open("x",newline="",encoding="ascii") as fp:
        tab = csv.DictWriter(fp,fieldnames=list(report[0]),lineterminator="\n")
        tab.writeheader()
        tab.writerows(report)
    print(Counter((r["python"],r["js"]) for r in report))


if __name__=="__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("output",type=Path)
    ap.add_argument("samples",type=Path,nargs="+")
    ap.add_argument("--models",type=Path)
    ap.add_argument("--jobs",type=int,default=2)
    ap.add_argument("--earlier",action="store_true")
    run(ap.parse_args())
