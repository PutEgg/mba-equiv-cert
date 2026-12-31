"""Prespecified second attempt for every unsolved signedness site.

The first route's CSV is immutable. Try a checked change of variables or
product relaxation, then a final split on data and count bits. Never use
the model count, an Alive2 result or any previous witness to propose a set.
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
from .exposure_proof import METRICS, check, endpoints, record, trials
from .extract import fingerprint
from .measured_sites import FIELDS, MODES, statement
from .paired import table
from .path_order import orders, priorities
from .publish import read, require, write
from .relaxed_proof import plans, replay, solve

DETAIL=FIELDS+"rule operation operand".split()


def routes(p,q):
    yield from plans(p,q)
    ns=p["widths"]
    first=priorities(p)
    m=max([*ns,*(max(x[1],x[4]) for x in p["ops"])])
    order=list(orders(p))[1]
    low=[v for v in order if v[0] in first and v[1]<(m-1).bit_length()]
    low.sort(key=lambda v:(v[1],v[0]))
    if len(low)>6 or not low:
        return
    data=[v for v in order if v[0] not in first]
    high=[v for v in order if v[0] in first and v not in low]
    signs=[v for v in data if v[1]+1==ns[v[0]]][:6-len(low)]
    yield None,low+signs+[v for v in data if v not in signs]+high,len(low)+len(signs)
    yield None,low+list(reversed(data))+high,len(low)


def attempt(job):
    root,t,mode,out=job
    prepare()
    resource.setrlimit(resource.RLIMIT_AS,(5<<30,resource.getrlimit(resource.RLIMIT_AS)[1]))
    start=time.monotonic_ns()
    p,q,c=statement(root,t,mode)
    answer=dict(id=t["id"],pair=t["pair"],mode=mode,augmented=fingerprint(p,q),
                columns=fingerprint(c),observed=len(c),ops=len(p["ops"]),status="size",
                trials="",method=-1,split=-1,proof="",size=0,us=0,python=0,js=0,damaged=0,
                rule="",operation=-1,operand=-1,**{k:-1 for k in METRICS})
    hist=[]
    if max(len(p["ops"]),len(q["ops"]))<=80:
        answer["status"]="budget"
        for method,(cut,order,split) in enumerate(routes(p,q)):
            if method>=14 or time.monotonic_ns()-start>240*10**9:
                break
            op,j=cut if cut else (-1,-1)
            rule=("product" if j==-1 else "coordinate") if cut else "split"
            answer.update(rule=rule,operation=op,operand=j,method=method,split=split)
            try:
                signal.setitimer(signal.ITIMER_REAL,100 if not cut else 60)
                if cut:
                    msg,stats=solve(p,q,c,cut,order,split)
                else:
                    msg,stats=endpoints(p,q,c,order,split)
            except (Limit,ValueError,TimeoutError,RecursionError,MemoryError) as e:
                hist.append(type(e).__name__)
                continue
            finally:
                signal.setitimer(signal.ITIMER_REAL,0)
            try:
                status=(replay(msg,stats,seconds=180) if cut else
                        check(b"".join(map(record,trials(msg))),stats,timeout=180))
            except subprocess.TimeoutExpired:
                status="timeout"
            hist.append(status)
            if status=="verified":
                wire=record(msg)
                with (out/(t["id"]+"-"+mode+".jsonl")).open("xb") as f:
                    f.write(wire)
                answer.update(stats,status=status,proof=sha256(wire).hexdigest(),
                              size=len(wire),python=1,js=1,damaged=4 if cut else 3)
                break
    answer.update(trials=" ".join(hist),us=(time.monotonic_ns()-start)//1000)
    print(answer["id"][:8],mode,answer["status"],answer["rule"],answer["method"],
          answer["k"],answer["low"],answer["high"],flush=True)
    return answer


def run(root,primary,out,n):
    out.mkdir(exist_ok=False,parents=True)
    cases=read(root/"inputs.jsonl")
    old=table(primary/"exposure.csv")
    lookup={(r["id"],r["mode"]):r for r in old}
    require(len(lookup)==len(old)==len(cases)*len(MODES),"incomplete baseline")
    todo=[]
    for t in cases:
        for m in MODES:
            result=lookup[t["id"],m]
            require(result["pair"]==t["pair"],"pair")
            if result["status"]!="verified":
                todo.append((root,t,m,out))
    with ProcessPoolExecutor(n) as pool:
        scores=list(pool.map(attempt,todo))
    write(out,"extension",DETAIL,scores)
    print(Counter((r["mode"],r["status"],r["rule"]) for r in scores))


if __name__=="__main__":
    ap=ArgumentParser(description=__doc__)
    for arg in ("root","primary","out"):
        ap.add_argument(arg,type=Path)
    ap.add_argument("--jobs",type=int,default=3)
    a=ap.parse_args()
    run(a.root,a.primary,a.out,a.jobs)
