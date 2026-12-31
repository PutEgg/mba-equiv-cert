"""Post-study projection to executed SSA observations and a matched control.

First try the order of the full trace proof. If a layer overflows,
try a partition on the low count bits. The observed dictionary is a separate part of the
statement; neither selector changes the compared function's return.
"""
from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import json
from pathlib import Path
import subprocess
import sys
import time

from tools.verify_barrel import Limit
from tools.verify_diagram_set import LayerLimit
from tools.verify_transfer import cells, view_cells
from . import cfg
from .blind import record
from .defined_cfg import lower
from .extract import fingerprint
from .ir import functions
from .paired import table
from .publish import digest, read, require, write
from .rescue_stages import SCORE, save, count_last
from .run import ROOT
from .transfer import METRICS, actual, choose
from .wide import Product

HEADER = SCORE+" augmented columns first second ops_l ops_r mutated"
KINDS = ("guarded","ungated")


def mandatory(flow):
    """Single block, no joins, and every result used strictly on the way to ret.

    On a defined evaluation every such result is defined. This matters
    when the value of a product column will be restored algebraically.
    """
    if len(flow.blocks)!=1:
        return False
    block,=flow.blocks
    if block.phi or block.term[0]!="ret":
        return False
    used={block.term[1]}
    for name,z in reversed(block.ops):
        if name not in used or z.op=="select":
            return False
        used.update(z.args)
    return True


def view(flow,ref,kind):
    """Both dictionaries contain branch reachability and per-definition validity."""
    require(kind in KINDS,"unknown projection")
    events=[]
    builder=Product()
    original=lower(flow,builder=lambda:builder,observe=lambda *args:events.append(args))
    require(original==ref,"different lowering")
    straight=mandatory(flow)
    marked=[original["ret"][1]]
    for here,n,value,ok in events:
        live=builder.both(here,ok)
        marked.extend((live,builder.mux(n,live,value,"0") if kind=="guarded" and not straight else value))
    # Literal columns are scalar multiples of the intercept. Unchanged
    # inputs are always observed, and repeated coordinates need one copy.
    cols=sorted({int(s[2:]) for s in marked if s.startswith("%t")})
    require(builder.ops[:len(ref["ops"])]==ref["ops"],"changed prefix")
    return dict(original,ops=builder.ops),cols


def expand(root,t,kind):
    results=[]
    for side,key,suffix in [("left","src","src"),("right","tgt",t["track"])]:
        f=root/"modules"/(t["module"]+"-"+suffix+".ll")
        require(digest(f)==t[key],"module digest")
        flow=cfg.parse(functions(f.read_text("utf8"))[t["function"]])
        results.append(view(flow,t[side],kind))
    (p,a),(q,b)=results
    require(max(len(r["ops"]) for r in (p,q))<=80,"augmented size")
    return p,q,[a,b]


def check(p,q,cols,proof):
    msg=dict(left=p,right=q,columns=cols,proof=proof)
    data=record(msg)
    mutations=[dict(msg,proof=dict(proof,joint=proof["joint"][:-1])),
               dict(msg,proof=dict(proof,shared=[])),
               dict(msg,columns=[cols[0]+[len(p["ops"])],cols[1]])]
    stream=data+b"".join(map(record,mutations))
    answers=[]
    for command in ([sys.executable,"-B","-O",ROOT/"tools/verify_observed.py"],
                    ["node",ROOT/"tools/verify_observed.mjs"]):
        run=subprocess.run(command,input=stream,capture_output=True,check=True,timeout=600)
        result=run.stdout.splitlines()
        require(len(result)==4 and result[1:]==[b"REJECTED"]*3 and result[0]!=b"REJECTED","control")
        answers.append(json.loads(result[0]))
    require(answers[0]==answers[1] and set(answers[0])==set(METRICS),"independent replay")
    return answers[0],data


def solve(p,q,cols,previous):
    order,split,mode=(previous[k] for k in ("order","split","mode"))
    try:
        w,groups=cells(p,q,order,split,mode,previous["points"][0])
    except (LayerLimit,Limit):
        require(order and not (mode and mode[0]=="count"),"cannot repartition")
        order=count_last(p,order)
        split=6
        w,groups=cells(p,q,order,split,mode,previous["points"][0])
    if mode and mode[0] in ("product","factor"):
        groups=actual(p,q,groups,w)
    small=view_cells(p,q,groups,cols)
    # The proposal routine only needs the position at which to split rows.
    prefix=dict(p,ops=[p["ops"][i] for i in cols[0]])
    result=choose(prefix,small,w)
    if len(small)!=1<<split:
        result["cut"]=[0]*(1<<split)
    return dict(result,mode=mode,order=order,split=split)


def one(job):
    root,t,path,out,kind=job
    sys.setrecursionlimit(10000)
    start=time.monotonic_ns()
    prev,=read(path)
    require((prev["left"],prev["right"])==(t["left"],t["right"]),"unrelated proof")
    p,q,cols=expand(root,t,kind)
    proof=solve(p,q,cols,prev["proof"])
    score,data=check(p,q,cols,proof)
    row=save(out/kind,t,data,kind,start)
    row.update(score,augmented=fingerprint(p,q),columns=fingerprint(cols),
               first=len(cols[0]),second=len(cols[1]),ops_l=len(p["ops"]),ops_r=len(q["ops"]),mutated=2)
    print(t["id"][:8],kind,*(score[k] for k in METRICS[1:8]),flush=True)
    return row


def pool(locked,extra):
    available={}
    for folder,csv in [(locked/"transfer","transfer"),(locked/"assisted","transfer"),(extra,"traces")]:
        for r in table(folder/(csv+".csv")):
            if not r["proof"] or r["id"] in available:
                continue
            stem = folder/"traces" if csv=="traces" else folder
            f=stem/(r["id"]+".jsonl")
            require(digest(f)==r["proof"],"proof hash")
            available[r["id"]]=f
    return available


def run(root,extra,out,n):
    out.mkdir(exist_ok=False,parents=True)
    for k in KINDS:
        (out/k).mkdir()
    available=pool(root,extra)
    items=read(root/"inputs.jsonl")
    jobs=[(root,t,available[t["id"]],out,k) for t in items for k in KINDS]
    with ProcessPoolExecutor(n) as workers:
        rows=list(workers.map(one,jobs))
    write(out,"observations",HEADER.split(),rows)
    print(Counter((r["kind"],r["joint"]>max(r["source"],r["target"])) for r in rows))


if __name__=="__main__":
    ap=ArgumentParser(description=__doc__)
    for arg in ("locked","extra","out"):
        ap.add_argument(arg,type=Path)
    ap.add_argument("--jobs",type=int,default=2)
    a=ap.parse_args()
    run(a.locked,a.extra,a.out,a.jobs)
