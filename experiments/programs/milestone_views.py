"""Supplementary, prespecified checks of M optimization pairs.

Recipes are the same for every project. No per-case identifiers or proven
results are used to specialize the proposal. Stop on verifier disagreements.
"""
from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from hashlib import sha256
from pathlib import Path
import resource
import signal
import subprocess
import time

from tools.verify_barrel import Limit
from .blind import prepare
from .extract import fingerprint
from .observations import KINDS, check, expand, solve
from .paired import table
from .publish import digest, read, require, write
from .rescue_stages import check_factor, factor_plan, lifted, low_six
from .transfer import METRICS, LooseBound, NoSharedInput, replay

FIELDS=("id pair kind status rule us size proof python js damaged "
        "augmented columns first second ops_l ops_r").split()+METRICS


def result(t,kind):
    return dict(id=t["id"],pair=t["pair"],kind=kind,status="unavailable",rule="",us=0,
                size=0,proof="",python=0,js=0,damaged=0,augmented="",columns="",
                first=-1,second=-1,ops_l=-1,ops_r=-1,**{k:-1 for k in METRICS})


def save(out,row,data,n):
    name=out/row["kind"]/(row["id"]+".jsonl")
    with name.open("xb") as fp:
        fp.write(data)
    row.update(status="verified",proof=sha256(data).hexdigest(),size=len(data),
               python=1,js=1,damaged=n)


def limited(row,fn):
    start=time.monotonic_ns()
    try:
        fn()
    except (Limit,LooseBound,NoSharedInput,TimeoutError,MemoryError,
            RecursionError,subprocess.SubprocessError) as exc:
        row["status"]=type(exc).__name__
    except ValueError as exc:
        if any(key in str(exc) for key in ("mutation accepted","disagreement",
                                            "independent replay","wrong input")):
            raise
        row["status"]="unsupported"
    finally:
        signal.setitimer(signal.ITIMER_REAL,0)
        row.update(us=(time.monotonic_ns()-start)//1000)


def one(job):
    root,t,prev,out=job
    prepare()
    resource.setrlimit(resource.RLIMIT_AS,(5<<30,resource.getrlimit(resource.RLIMIT_AS)[1]))
    p,q=t["left"],t["right"]
    require(fingerprint(p,q)==t["pair"],"pair")
    fac=result(t,"factor")
    transfer=result(t,"additional")
    plan=proof=None

    def products():
        nonlocal plan
        fac.update(rule="factor")
        signal.setitimer(signal.ITIMER_REAL,30)
        plan=factor_plan(p,q)
        signal.setitimer(signal.ITIMER_REAL,0)
        save(out,fac,check_factor(p,q,plan),2)

    if all(sum(v[0]=="mul" for v in r["ops"])==1 for r in (p,q)):
        limited(fac,products)

    def full():
        nonlocal proof
        signal.setitimer(signal.ITIMER_REAL,90)
        if plan:
            transfer["rule"]="factor"
            test=lifted(p,q,plan)
        else:
            transfer["rule"]="low"
            test=low_six(p,q)
        signal.setitimer(signal.ITIMER_REAL,0)
        status,score,data=replay(p,q,test,seconds=180)
        if status!="verified":
            transfer.update(status=status)
            return
        save(out,transfer,data,2)
        transfer.update(score)
        proof=test

    if prev:
        msg,=read(prev)
        require((p,q)==(msg["left"],msg["right"]),"unrelated proof")
        proof=msg["proof"]
        transfer["status"]="already"
    elif max(len(v["ops"])for v in (p,q))<=80:
        limited(transfer,full)
    scores=[fac,transfer]
    for kind in KINDS:
        row=result(t,kind)

        def project():
            signal.setitimer(signal.ITIMER_REAL,120)
            a,b,c=expand(root,t,kind)
            row.update(rule=proof["mode"][0] if proof["mode"] else "order",
                       augmented=fingerprint(a,b),columns=fingerprint(c),
                       first=len(c[0]),second=len(c[1]),ops_l=len(a["ops"]),ops_r=len(b["ops"]))
            test=solve(a,b,c,proof)
            signal.setitimer(signal.ITIMER_REAL,0)
            metrics,data=check(a,b,c,test)
            save(out,row,data,3)
            row.update(metrics)

        if proof:
            limited(row,project)
        scores.append(row)
    print(t["id"][:8],*(r["status"] for r in scores),flush=True)
    return scores


def run(root,out,jobs):
    out.mkdir(parents=True,exist_ok=False)
    for route in ("factor","additional",*KINDS):
        (out/route).mkdir()
    done={}
    for parent in ("transfer","assisted"):
        for r in table(root/parent/"transfer.csv"):
            if r["proof"] and r["id"] not in done:
                path=root/parent/(r["id"]+".jsonl")
                require(digest(path)==r["proof"],"schedule hash")
                done[r["id"]]=path
    todo=[(root,t,done.get(t["id"]),out) for t in read(root/"inputs.jsonl")]
    with ProcessPoolExecutor(jobs) as pool:
        scores=[r for group in pool.map(one,todo) for r in group]
    write(out,"views",FIELDS,scores)
    print(Counter((r["kind"],r["status"]) for r in scores))


if __name__=="__main__":
    ap=ArgumentParser(description=__doc__)
    ap.add_argument("cases",type=Path)
    ap.add_argument("out",type=Path)
    ap.add_argument("--jobs",type=int,default=3)
    args=ap.parse_args()
    run(args.cases,args.out,args.jobs)
