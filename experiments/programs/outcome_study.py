"""Count immediate UB, poison returns and concrete returns on scalar DAGs.

The input is a tuple of concrete integers. The contract keeps the return
noundef attribute. This model does not describe arbitrary call attributes
or memory. Retain the original module queries as a separate check.
"""
from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
import re
import signal
import subprocess
import sys
import time
import json

from tools.verify_barrel import Limit
from tools.verify_outcomes import audit
from .cfg import parse
from .distances import lookup
from .exposure_proof import record
from .extract import fingerprint
from .ir import functions
from .paired import table
from .path_order import orders
from .profile_study import expired
from .publish import require,digest,write,read
from .run import ROOT
from .runtime import read as decode
from .terminal_bridge import executed

MASKS="uu up uv pu pp pv vu vp same different".split()
FIELDS=("id pair record src tgt first second left_nd right_nd bits status plan split tries "
        "order proof size damaged python js solver reachable disproved unknown us").split()+MASKS


def endpoint(body,p):
    flow=parse(body)
    trace=executed(flow,p)
    pos=0
    arrivals=[]
    for b in flow.order:
        if b.term[0]=="ret":
            arrivals.append(trace[pos][0])
        pos+=1+len(b.phi)+len(b.ops)
    require(pos==len(trace) and arrivals,"return blocks")
    head=body[1].split("@",1)[0]
    return dict(program=p,returns=arrivals,noundef=bool(re.search(r"\bnoundef\b",head)))


def inputs(root):
    values={t["id"]:t for t in read(root/"inputs.jsonl")}
    refs={t['id']:t for t in read(root/'ledger.jsonl')}
    for r in table(root/"module/whole.csv"):
        if r["mode"]!="ssa":
            continue
        t=values[r["query"]]
        wanted=refs[r["record"]]
        inputs=[]
        for tag,side in (("src","left"),("tgt","right")):
            path=root/"module/modules"/(r[tag]+".ll")
            require(digest(path)==r[tag],"endpoint digest")
            body=functions(path.read_text())[wanted["symbol"]]
            inputs.append(endpoint(body,t[side]))
        require(fingerprint(*(ep["program"] for ep in inputs))==r["pair"]==t["pair"],"linked query")
        yield r,t,inputs


def solver(endpoints):
    import z3 as z
    from .runtime_z3 import interpret
    xs=[z.BitVec(f"x{i}",w)for i,w in enumerate(endpoints[0]["program"]["widths"])]
    def summary(ep):
        trace=[]
        v,err=interpret(decode(ep["program"]),xs,history=trace)
        g=z.Not(z.Or(*err))
        returns=z.Or(*(lookup(t,xs,trace,lambda b:z.BitVecVal(b,1))==1 for t in ep["returns"]))
        safe=g if ep["noundef"] else returns
        return (z.Not(safe),z.And(safe,z.Not(g)),g),v
    (a,x),(b,y)=map(summary,endpoints)
    events=[z.And(r,s) for r in a for s in b]
    final=events.pop()
    events.extend([z.And(final,x==y),z.And(final,x!=y)])
    verdicts=[]
    for expr in events:
        s=z.SolverFor("QF_BV")
        s.set(timeout=10000)
        s.add(expr)
        verdicts.append(str(s.check()))
    return verdicts


def replay(msg,want):
    data=record(msg)
    payload=data+record(dict(msg,order=msg["order"][:-1]))+record(dict(msg,left=dict(msg["left"],returns=[])))
    nodes=[]
    for cmd,ext in (([sys.executable,"-B","-O"],".py"),(["node"],".mjs")):
        x=subprocess.run([*cmd,ROOT/"tools"/("verify_outcomes"+ext)],input=payload,
                         capture_output=True,check=True,timeout=360)
        out=x.stdout.splitlines()
        require(len(out)==3 and out[1:]==[b"REJECTED",b"REJECTED"],"negative controls")
        if out[0]==b"REJECTED":
            return None
        result=json.loads(out[0])
        require(result["counts"]==want,"transition counts")
        nodes.append(result["nodes"])
    return data,nodes


def trial(task):
    dest,(r,t,ep)=task
    signal.signal(signal.SIGALRM,expired)
    sys.setrecursionlimit(10000)
    a,b=ep
    start=time.monotonic_ns()
    widths=t["left"]["widths"]
    row={k:"" for k in FIELDS}
    statuses=solver(ep)
    row.update({k:r[k]for k in ("record","pair","src","tgt")})
    row.update(id=t["id"],first=fingerprint(a),second=fingerprint(b),bits=sum(widths),
               left_nd=int(a["noundef"]),right_nd=int(b["noundef"]),status="unresolved",size=0,damaged=0,
               solver=fingerprint(statuses),reachable=statuses.count("sat"),disproved=statuses.count("unsat"),
               unknown=statuses.count("unknown"))
    attempts=[]
    proposals=list(orders(t["left"]))+list(orders(t["right"]))
    seen=[]
    for order in proposals:
        if order not in seen:
            seen.append(order)
    schedule=[(k,order)for k in (0,min(3,sum(widths)))for order in seen]
    begin=time.monotonic()
    for j,(split,order) in enumerate(schedule[:12]):
        if time.monotonic()-begin>=240:
            break
        msg=dict(left=a,right=b,order=order,split=split)
        signal.alarm(90)
        try:
            want=audit(msg)["counts"]
        except (ValueError,Limit,TimeoutError,RecursionError) as e:
            attempts.append(type(e).__name__)
            continue
        finally:
            signal.alarm(0)
        try:
            checked=replay(msg,want)
        except subprocess.TimeoutExpired:
            attempts.append("timeout")
            continue
        if not checked:
            attempts.append("refused")
            continue
        for count,verdict in zip(want,statuses,strict=True):
            require(verdict=="unknown" or bool(int(count))==(verdict=="sat"),"solver disagreement")
        blob,(py,js)=checked
        path=dest/(r["record"]+".jsonl")
        with path.open("xb") as f:
            f.write(blob)
        row.update(status="verified",proof=digest(path),size=len(blob),python=py,js=js,damaged=4,
                   plan=j,split=split,order=fingerprint(order),**dict(zip(MASKS,want,strict=True)))
        attempts.append("verified")
        break
    row.update(tries=" ".join(attempts),us=(time.monotonic_ns()-start)//1000)
    print(t["id"][:8],row["status"],row["up"],row["pv"],row["uv"],row["different"],flush=True)
    return row


def run(root,dest,n):
    dest.mkdir(parents=True,exist_ok=False)
    with ProcessPoolExecutor(n) as pool:
        data=list(pool.map(trial,[(dest,k) for k in inputs(root)]))
    write(dest,"outcomes",FIELDS,data)
    print(Counter(r["status"] for r in data))


if __name__=="__main__":
    ap=ArgumentParser(description=__doc__)
    ap.add_argument("root",type=Path)
    ap.add_argument("dest",type=Path)
    ap.add_argument("--jobs",type=int,default=2)
    args=ap.parse_args()
    run(args.root.resolve(),args.dest.resolve(),args.jobs)
