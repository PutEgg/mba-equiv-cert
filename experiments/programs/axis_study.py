"""Post-study separation on the four remaining optimization pairs and controls."""
from argparse import ArgumentParser
import json
from pathlib import Path
import subprocess
import sys
import time

from tools.verify_axes import spans
from tools.verify_barrel import Diagram, constant, execute

from .exposure_proof import record
from .extract import fingerprint
from .publish import read, write, require, digest
from .residual_study import display, extreme
from .run import ROOT
from .transfer import choose


def proposal(a,pivot,count,ref):
    """Offset at a candidate cut. The verifier rechecks the full shift DAG."""
    n=len(a["widths"])
    w=a["widths"][0]
    other=[i for i in range(n) if i not in (pivot,count)]
    vals=[]
    for m in range(1<<len(other)):
        nums=[constant(w,0) for _ in range(n)]
        for j,i in enumerate(other):
            nums[i]=constant(w,-((m>>j)&1))
        d=Diagram([])
        trace=[]
        execute(d,a,nums,trace)
        vals.append(sum(t<<k for k,t in enumerate(trace[ref])))
        d.ite.cache_clear()
        del d.ite
    return [str((vals[0]-v)%(1<<w)) for v in vals]


def make(t,full):
    a,b=t["left"],t["right"]
    views=["all","all"] if full else t["views"]
    mode="transfer" if t["kind"]=="last" else "exposure"
    n=len(a["widths"])
    pivot,count=0,n-1
    op=next(op for op in a["ops"] if op[0]=="shl")
    ref=int(op[2][0][2:])
    offsets=proposal(a,pivot,count,ref)
    rows,pos,w,_,_=spans(a,b,views,pivot,count,offsets,mode=="exposure")
    if mode=="transfer":
        proof=choose(dict(widths=a["widths"],ops=[None]*(pos-n-1)),[rows],w)
        proof.pop("cut")
    else:
        proof=dict(low=extreme(rows,pos,n,w,0),high=extreme(rows,pos,n,w,1))
    return dict(left=a,right=b,views=views,mode=mode,pivot=pivot,count=count,offsets=offsets,proof=proof)


def verify(msg,folder,name):
    damaged=msg["offsets"][:]
    damaged[1]=str(int(damaged[1])^1)
    proof=msg["proof"]
    key="high" if msg["mode"]=="exposure" else "shared"
    cases=[msg,dict(msg,offsets=damaged),dict(msg,pivot=msg["count"]),
           dict(msg,proof=dict(proof,**{key:proof[key][:-1]}))]
    data=b"".join(map(record,cases))
    path=ROOT/"tools"/"verify_axes"
    stats={}
    ref=None
    for lang,cmd in (("python",[sys.executable,"-O","-B",path.with_suffix(".py")]),
                     ("js",["node",path.with_suffix(".mjs")])):
        run=subprocess.run(cmd,input=data,capture_output=True,timeout=240,check=True)
        rows=run.stdout.splitlines()
        require(rows[1:]==[b"REJECTED"]*3 and rows[0]!=b"REJECTED","consumer failed")
        response=json.loads(rows[0])
        require(ref is None or ref==response["result"],"disagreement")
        ref=response["result"]
        stats.update({lang+"_"+k:v for k,v in response["stats"].items()})
    saved=folder/(name+".jsonl")
    with saved.open("xb") as fp:
        fp.write(record(msg))
    return dict(ref,**stats,proof=digest(saved),damaged=6,size=saved.stat().st_size)


def run(sample,out):
    out.mkdir(parents=True,exist_ok=False)
    work=sample/"milestones"
    rows={"exposure":[],"transfer":[]}
    for t in read(work/"inputs.jsonl"):
        if t["project"]!="m107":
            continue
        require(fingerprint(t["left"],t["right"])==t["pair"],"original query")
        arm="optim" if t["kind"]=="last" else "signed"
        t["views"]=display(work/arm,t)
        for mode in ("guarded","full"):
            start=time.monotonic_ns()
            msg=make(t,mode=="full")
            data=verify(msg,out,t["id"]+"-"+mode)
            row=dict(id=t["id"],pair=t["pair"],mode=mode,views=fingerprint(msg["views"]),
                     offsets=fingerprint(msg["offsets"]),pivot=msg["pivot"],count=msg["count"],
                     us=(time.monotonic_ns()-start)//1000,**data)
            rows[msg["mode"]].append(row)
            print(t["id"][:8],mode,*(row.get(k,"-")for k in ("source","target","joint","k","low","high")),
                  flush=True)
    for name,items in rows.items():
        require(len(items)==8,"coverage")
        write(out,name,list(items[0]),items)


if __name__=="__main__":
    ap=ArgumentParser(description=__doc__)
    ap.add_argument("sample",type=Path)
    ap.add_argument("out",type=Path)
    a=ap.parse_args()
    run(a.sample,a.out)
