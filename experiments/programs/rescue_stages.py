"""Post-L checks of unresolved comparisons and row spans. No change to primary scores."""
from argparse import ArgumentParser
from copy import deepcopy
from hashlib import sha256
from pathlib import Path
import subprocess
import sys
import time

from tools.verify_diagram_set import at, LayerLimit
from tools.verify_transfer import cells
from .barrel import points
from .blind import record
from .extract import fingerprint
from .paired import table
from .path_order import orders, priorities
from .publish import read, require, write
from .run import ROOT
from .transfer import METRICS, actual, choose, propose, replay

DETAIL = "id pair kind proof size us negative1 negative2"
SCORE = DETAIL+" "+" ".join(METRICS)


def factor_plan(p,q):
    a,b = ([i for i,t in enumerate(side["ops"]) if t[0]=="mul"] for side in (p,q))
    require(len(a)==len(b)==1,"expected one product on each side")
    d,n = len(p["widths"]),p["ops"][a[0]][1]
    for x in points(p["widths"]):
        try:
            at(p,x)
            at(q,x)
        except ValueError:
            continue
        order = next(orders(p))+[[d,j] for j in reversed(range(n))]
        return dict(point=x,cut=[a[0],b[0]],order=order,split=0)
    raise ValueError("no shared input")


def check_factor(p,q,proof):
    data = record(dict(left=p,right=q,proof=proof))
    a = deepcopy(q)
    n,ret = a["ret"]
    a["ret"]=[n,"%t"+str(len(a["ops"]))]
    a["ops"].append(["xor",n,[ret,"1"],[],0])
    b = deepcopy(q)
    b["ops"].append(["lshr",1,["0","1"],[],0])
    stream = data+b"".join(record(dict(left=p,right=t,proof=proof)) for t in (a,b))
    for cmd in ([sys.executable,"-B","-O",ROOT/"tools/verify_factor.py"],["node",ROOT/"tools/verify_factor.mjs"]):
        r = subprocess.run(cmd,input=stream,capture_output=True,timeout=300,check=True)
        require(r.stdout.splitlines()==[b"VERIFIED",b"REJECTED",b"REJECTED"],"comparison control")
    return data


def count_last(p,full):
    i, = priorities(p)
    require(p["widths"][i]>=6,"short count")
    focus = [[i,k] for k in range(6)]
    # Put the data before the high bits of the count. Keep every high bit.
    return focus+sorted([bit for bit in full if bit not in focus],
                        key=lambda v:(v[0]==i,v[1],v[0]))


def low_six(p,q):
    return propose(p,q,count_last(p,next(orders(p))),6)


def lifted(p,q,plan):
    mode = ["factor",*plan["cut"]]
    order = plan["order"]
    split=0
    try:
        w,groups = cells(p,q,order,split,mode,plan["point"])
    except LayerLimit:
        split=6
        order=count_last(p,order)
        w,groups = cells(p,q,order,split,mode,plan["point"])
    rows = actual(p,q,groups,w)
    proof = choose(p,rows,w)
    proof["cut"]=[0]*(1<<split)
    return dict(order=order,split=split,mode=mode,**proof)


def save(folder,t,data,kind,start):
    row = dict(id=t["id"],pair=t["pair"],kind=kind,proof=sha256(data).hexdigest(),
               size=len(data),us=(time.monotonic_ns()-start)//1000,negative1=2,negative2=2)
    with (folder/(t["id"]+".jsonl")).open("xb") as f:
        f.write(data)
    return row


def run(src,out):
    sys.setrecursionlimit(10000)
    out.mkdir(exist_ok=False,parents=True)
    for label in ("factor","traces"):
        (out/label).mkdir()
    comparisons,metrics = [],[]
    reached = {r["id"] for route in ("transfer","assisted")
               for r in table(src/route/"transfer.csv") if r["proof"]}
    for t in read(src/"inputs.jsonl"):
        if t["id"] in reached:
            continue
        print(t["id"][:8],flush=True)
        p,q = t["left"],t["right"]
        require(t["pair"]==fingerprint(p,q),"source mismatch")
        kind = "low_six"
        if any(t[0]=="mul" for t in p["ops"]):
            start = time.monotonic_ns()
            plan = factor_plan(p,q)
            data = check_factor(p,q,plan)
            comparisons.append(save(out/"factor",t,data,"factor",start))
            kind = "lift" if any(x.isdecimal() for x in p["ops"][plan["cut"][0]][2]) else "free"
            print("comparison",kind,"verified",flush=True)
        start = time.monotonic_ns()
        proof = low_six(p,q) if kind=="low_six" else lifted(p,q,plan)
        status,answer,msg = replay(p,q,proof,seconds=600)
        require(status=="verified","trace "+status)
        metrics.append(dict(save(out/"traces",t,msg,kind,start),**answer))
        print("verified",answer,flush=True)
    write(out,"factor",DETAIL.split(),comparisons)
    write(out,"traces",SCORE.split(),metrics)


if __name__=="__main__":
    ap=ArgumentParser(description=__doc__)
    ap.add_argument("cases",type=Path)
    ap.add_argument("post",type=Path)
    args=ap.parse_args()
    run(args.cases,args.post)
