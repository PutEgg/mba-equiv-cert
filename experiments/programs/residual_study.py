"""Preassigned post-study residual schedules for M.

Keep all proposals, suites, graphs and modules in the local run folder.
Reporting is conditional on agreement, exact lower and upper bounds and
the rejection of corrupted certificates by both consumers.
"""
from argparse import ArgumentParser
import csv
import json
from pathlib import Path
import resource
import subprocess
import sys
import time

from tools.verify_cofactors import regions
from tools.verify_colored import colored
from tools.verify_diagram_set import generators
from tools.verify_exposure import doubled, metrics, size

from .caller_audit import exclude, order as offset_first
from .cfg import parse
from .exposure_proof import record
from .extract import fingerprint
from .ir import functions
from .publish import digest, read, require
from .run import ROOT
from .terminal_bridge import executed
from .transfer import choose


def display(root,t):
    cols=[]
    for key,tag,raw in (("left","src","src"),("right","direct","tgt")):
        path=root/"modules"/(t["id"]+"-"+tag+".ll")
        require(digest(path)==t[raw],"statement")
        cols.append(executed(parse(functions(path.read_text())[t["function"]]),t[key]))
    return cols


def cases(sample,bridge,context):
    # The original queries are the immutable inputs, including the failed
    # isolated case. Its row below always names a separate restricted query.
    work=sample/"milestones"
    items=read(work/"inputs.jsonl")
    focus={"0223718c","1cf9a6e2","800a5759","fc942985","4853915d"}
    marked=[r for r in items if r["id"][:8] in focus]
    require({r["id"][:8] for r in marked}==focus and len(marked)==len(focus),"focus")
    dep=read(context/"inputs.jsonl")
    for rec in marked:
        signed=rec["kind"] in ("start","end")
        root=work/("signed" if signed else "optim")
        statement=display(root,rec)
        spec=dict(rec,views=statement)
        if rec["id"].startswith("800a5759"):
            a,b=exclude(rec["left"]),exclude(rec["right"])
            q,=[v for v in dep if v["parent"]==rec["id"] and v["kind"]=="restricted"]
            require(q["left"]==a and q["right"]==b,"missing context")
            spec.update(q)
        yield ("colored" if signed else "cofactors"),spec
    seen=read(bridge/"inputs.jsonl")
    require(len(seen)==4 and {v["project"] for v in seen}=={"m061","m065"},"coverage")
    for t in seen:
        require(fingerprint(t["views"])==t["augmented"],"event drift")
        yield "cofactors",t


def policy(task,t,mode):
    full=mode=="full"
    if t["project"]=="m045":
        o=[[j,i] for i in reversed(range(32)) for j in (1,2)]
        o+=[[0,i] for i in reversed(range(64))]
        return o,int(task=="colored" and not full),13 if full else 24
    if t["project"]=="m160":
        return offset_first(),0,7 if full else 4
    o=[[0,i] for i in reversed(range(32))]
    if t["project"]=="m061":
        if full and t["kind"]=="pipeline":
            # The first variable left shift has this count in the lowered source.
            require(t["left"]["ops"][131][0]=="shl" and
                    t["left"]["ops"][131][2][1]=="%t130","count")
            return o,1,130
        return o,1,-1
    require(t["project"]=="m065","unknown policy")
    return o,0,-1


def extreme(rows,k,n,w,priority):
    """Greedily extend an independent set in the mod-2 quotient."""
    two=doubled([r[:k] for r in rows])
    ids,vol=generators(two,w)
    active=[two[i] for i in ids]
    pts=[]
    for r in sorted(rows,key=lambda r:r[k+1]!=priority):
        if size(active+[r[:k]],w)>vol+len(pts):
            active.append(r[:k])
            pts.append(list(map(str,r[1:n+1])))
    return pts


def make(task,a,b,views,order,split,fiber):
    n=len(a["widths"])
    common=dict(left=a,right=b)
    proof=dict(order=order,split=split,fiber=fiber)
    if task=="cofactors":
        groups,pos,w,_=regions(a,b,views,order,split,a["ret"][0]==1,fiber)
        plan=dict(widths=a["widths"],ops=[None]*(pos-1-n))
        prop=choose(plan,groups,w)
        return dict(common,views=views,proof=dict(proof,**prop)),None
    rows,k,w,_=colored(a,b,views[0],order,split,fiber)
    prop=dict(low=extreme(rows,k,n,w,0),high=extreme(rows,k,n,w,1))
    return dict(common,view=views[0],proof=dict(proof,**prop)),metrics(rows,k,w)


def attempts(task,msg):
    p=msg["proof"]
    targets=(("source","joint","shared") if task=="cofactors" else ("low","high"))
    yield msg
    for label in targets:
        yield dict(msg,proof=dict(p,**{label:[] if task=="cofactors" else p[label][:-1]}))
    yield dict(msg,proof=dict(p,order=p["order"][:-1]))


def replay(task,msg):
    data=list(map(record,attempts(task,msg)))
    stats={}
    ref=None
    for lang in ("python","js"):
        path=ROOT/"tools"/("verify_"+task)
        argv=([sys.executable,"-B","-O",path.with_suffix(".py")] if lang=="python"
              else ["node",path.with_suffix(".mjs")])
        p=subprocess.run(argv,input=b"".join(data),capture_output=True,check=True,timeout=900)
        raw=p.stdout.splitlines()
        require(raw[1:]==[b"REJECTED"]*(len(data)-1) and raw[0]!=b"REJECTED","replay")
        result=json.loads(raw[0])
        require(ref is None or result["result"]==ref,"consumer disagreement")
        ref=result["result"]
        stats.update({lang+"_"+k:v for k,v in result["stats"].items()})
    if task=="cofactors":
        require(ref["lower"]==ref["shared"],"loose bound")
    return dict(ref,**stats,damaged=2*(len(data)-1)),data[0]


def run(sample,bridge,context,out):
    resource.setrlimit(resource.RLIMIT_CORE,(0,0))
    sys.setrecursionlimit(10000)
    out.mkdir(parents=True,exist_ok=False)
    for task,t in cases(sample,bridge,context):
        for mode in ("guarded","full"):
            start=time.monotonic_ns()
            a,b=t["left"],t["right"]
            require(fingerprint(a,b)==t["pair"],"query")
            views=t["views"] if mode=="guarded" else ["all","all"]
            order,split,fiber=policy(task,t,mode)
            msg,expect=make(task,a,b,views,order,split,fiber)
            report,blob=replay(task,msg)
            require(expect is None or all(report[k]==v for k,v in expect.items()),"exposures")
            path=out/(t["id"]+"-"+mode+".jsonl")
            with path.open("xb") as fp:
                fp.write(blob)
            row=dict(id=t["id"],parent=t.get("parent",t["id"]),project=t["project"],
                     kind=t["kind"],mode=mode,pair=t["pair"],views=fingerprint(views),
                     order=fingerprint(order),split=split,fiber=fiber,proof=digest(path),
                     size=len(blob),us=(time.monotonic_ns()-start)//1000,**report)
            dest=out/(task+".csv")
            first=not dest.exists()
            with dest.open("a",encoding="ascii",newline="") as f:
                wr=csv.DictWriter(f,fieldnames=list(row),lineterminator="\n")
                if first:
                    wr.writeheader()
                wr.writerow(row)
            print(task,t["id"][:8],mode,*(report.get(s,"-")for s in
                  ("source","target","joint","shared","k","low","high")),flush=True)


if __name__=="__main__":
    ap=ArgumentParser(description=__doc__)
    for k in ("sample","bridge","context","output"):
        ap.add_argument(k,type=Path)
    a=ap.parse_args()
    run(a.sample,a.bridge,a.context,a.output)
