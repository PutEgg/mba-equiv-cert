"""Predeclared endpoint tests for the selected runtime shifts of M."""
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
from tools.verify_diagram_set import LayerLimit
from .blind import prepare
from .cfg import parse
from .exposure_proof import METRICS, check, endpoints, record, trials
from .extract import fingerprint
from .ir import functions
from .observations import view
from .path_order import orders, priorities
from .publish import digest, read, require, write

MODES=("guarded","full")
FIELDS=("id pair mode augmented columns observed ops status trials method split "
        "proof size us python js damaged "+" ".join(METRICS)).split()


def statement(root,t,kind):
    p,q=t["left"],t["right"]
    require(fingerprint(p,q)==t["pair"],"statement")
    if kind=="full":
        return p,q,list(range(len(p["ops"])))
    require(kind=="guarded","observation")
    path=root/"modules"/(t["module"]+"-src.ll")
    require(digest(path)==t["src"],"source definition")
    flow=parse(functions(path.read_text("utf8"))[t["function"]])
    data,cols=view(flow,p,"guarded")
    return data,q,cols


def strategies(p):
    # First a plain count-first order. Avoid duplicate bit permutations.
    unique=set()
    first=priorities(p)
    ns=p["widths"]
    w=max([*ns,*(max(z[1],z[4])for z in p["ops"])])
    focus=(w-1).bit_length()
    base=list(orders(p))
    low=sorted([v for v in base[0] if v[0] in first and v[1]<focus],key=lambda v:(v[1],v[0]))
    options=[(base[0],0)]
    if low:
        for desc in (True,False):
            data=sorted([v for v in base[0] if v[0] not in first],
                        key=lambda v:(-v[1] if desc else v[1],v[0]))
            rest=[v for v in base[0] if v[0] in first and v not in low]
            options.append((low+data+rest,min(2,len(low))))
        options.extend([(low+data+rest,min(k,len(low))) for k in (4,6)])
    options.extend((s,0)for s in base[1:])
    for order,split in options:
        key=fingerprint(order,split)
        if key not in unique:
            unique.add(key)
            yield order,split


def one(args):
    root,t,mode,out=args
    prepare()
    resource.setrlimit(resource.RLIMIT_AS,(5<<30,resource.getrlimit(resource.RLIMIT_AS)[1]))
    start=time.monotonic_ns()
    p,q,c=statement(root,t,mode)
    result=dict(id=t["id"],pair=t["pair"],mode=mode,augmented=fingerprint(p,q),
                columns=fingerprint(c),observed=len(c),ops=len(p["ops"]),status="size",
                trials="",method=-1,split=-1,proof="",size=0,us=0,python=0,js=0,damaged=0,
                **{k:-1 for k in METRICS})
    attempts=[]
    if max(len(p["ops"]),len(q["ops"]))<=80:
        result["status"]="budget"
        for i,(order,split) in enumerate(strategies(p)):
            if time.monotonic_ns()-start>=150*10**9:
                break
            result.update(method=i,split=split)
            try:
                signal.setitimer(signal.ITIMER_REAL,30)
                msg,stats=endpoints(p,q,c,order,split)
            except (ValueError,RecursionError,Limit,LayerLimit,TimeoutError,MemoryError) as exc:
                attempts.append(type(exc).__name__)
                continue
            finally:
                signal.setitimer(signal.ITIMER_REAL,0)
            try:
                status=check(b"".join(map(record,trials(msg))),stats,timeout=90)
            except subprocess.TimeoutExpired:
                status="timeout"
            attempts.append(status)
            if status=="verified":
                content=record(msg)
                with (out/(t["id"]+"-"+mode+".jsonl")).open("xb") as f:
                    f.write(content)
                result.update(stats,status="verified",proof=sha256(content).hexdigest(),
                              size=len(content),python=1,js=1,damaged=3)
                break
    result.update(us=(time.monotonic_ns()-start)//1000,trials=" ".join(attempts))
    print(result["id"][:8],mode,result["status"],result["method"],result["k"],
          result["low"],result["high"],flush=True)
    return result


def run(root,out,n):
    out.mkdir(exist_ok=False,parents=True)
    todo=[(root,t,mode,out) for t in read(root/"inputs.jsonl") for mode in MODES]
    with ProcessPoolExecutor(n) as pool:
        rows=list(pool.map(one,todo))
    write(out,"exposure",FIELDS,rows)
    print(Counter((r["mode"],r["status"]) for r in rows))


if __name__=="__main__":
    ap=ArgumentParser(description=__doc__)
    ap.add_argument("root",type=Path)
    ap.add_argument("output",type=Path)
    ap.add_argument("--jobs",type=int,default=2)
    a=ap.parse_args()
    run(a.root,a.output,a.jobs)
