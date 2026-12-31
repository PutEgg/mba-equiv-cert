"""Compare both actual traces on their identical legal domain."""
from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import json
from pathlib import Path
import resource
import signal
import subprocess
import sys
import time

from tools.verify_axes import spans
from tools.verify_barrel import Limit
from tools.verify_cofactors import layout
from tools.verify_scaled import scale
from .exposure_proof import record
from .extract import fingerprint
from .profile_study import expired, plans
from .publish import digest, read, require, write
from .residual_study import display, make
from .run import ROOT
from .transfer import choose

FIELDS=("id pair mode views status trials method plan plan_hash proof size us damaged w "
        "source target joint lower shared add_target add_source volume left right").split()


def scaled(a,b,views,order,s,f,i,m):
    _,w=layout(a,b)
    op=a["ops"][m]
    coeff=next((v for v in op[2] if v.isdecimal()),"0")
    unit=int(coeff)
    require(unit&1,"even multiplier")
    x,y=scale(a,i,w,unit),scale(b,i,w,unit)
    goal,_=make("cofactors",x,y,views,order,s,f)
    inv=pow(unit,-1,1<<w)
    for pt in goal["proof"]["points"]:
        pt[i]=str((int(pt[i])*inv)%(1<<w))
    return dict(goal,left=a,right=b,input=i,factor=coeff)


def statement(a,b,views,order,s,f,transform):
    if not transform:
        return "cofactors",make("cofactors",a,b,views,order,s,f)[0]
    if transform[0]=="unit":
        return "scaled",scaled(a,b,views,order,s,f,*transform[1:])
    _,i,c,offsets=transform
    rows,pos,w,_,_=spans(a,b,views,i,c,offsets,False)
    n=len(a["widths"])
    proof=choose(dict(widths=a["widths"],ops=[None]*(pos-n-1)),[rows],w)
    proof.pop("cut")
    return "axes",dict(left=a,right=b,views=views,mode="transfer",pivot=i,count=c,
                       offsets=offsets,proof=proof)


def replay(name,msg):
    p=msg["proof"]
    # An incomplete joint set, and either a shortened order, a wrong
    # scaling or a collision of the pivot and count indices.
    bad=dict(msg,proof=dict(p,joint=p["joint"][:-1]))
    damage=(dict(msg,count=msg["pivot"]) if name=="axes" else
            dict(msg,factor="2") if name=="scaled" else dict(msg,proof=dict(p,order=p["order"][:-1])))
    raw=record(msg)
    data=raw+record(bad)+record(damage)
    ref=None
    for cmd,ext in (([sys.executable,"-O","-B"],".py"),(["node"],".mjs")):
        script=ROOT/"tools"/("verify_"+name+ext)
        r=subprocess.run([*cmd,script],capture_output=True,input=data,timeout=360,check=True)
        rows=r.stdout.splitlines()
        require(len(rows)==3 and rows[1:]==[b"REJECTED"]*2,"accepted damaged control")
        if rows[0]==b"REJECTED":
            return None
        values=json.loads(rows[0])["result"]
        require(ref is None or values==ref,"disagreement")
        ref=values
    if name=="axes":
        require(int(ref.pop("live"))>0 and int(ref.pop("different"))==0,"return")
        ref["lower"]=max(ref["source"],ref["target"])
    return raw,ref


def job(args):
    root,out,t,mode=args
    sys.setrecursionlimit(10000)
    resource.setrlimit(resource.RLIMIT_CORE,(0,0))
    signal.signal(signal.SIGALRM,expired)
    start=time.monotonic_ns()
    a,b=t["left"],t["right"]
    views=["all","all"] if mode=="full" else display(root,t)
    require(fingerprint(a,b)==t["pair"],"changed query")
    record_={k:"" for k in FIELDS}
    record_.update(id=t["id"],pair=t["pair"],views=fingerprint(views),mode=mode,
                   status="unresolved",size=0,damaged=0)
    index=next((i for i,(op,n,v,_,_) in enumerate(a["ops"])
                if n>1 and op=="lshr" and v[1].startswith("%")),-1)
    seen=set()
    log=[]
    for j,(order,s,f,transform) in enumerate(plans(a,views[0],index)):
        key=fingerprint(order,s,f,transform)
        if key in seen:
            continue
        if len(log)>=12 or time.monotonic_ns()-start>=240*10**9:
            break
        seen.add(key)
        signal.alarm(90)
        try:
            name,msg=statement(a,b,views,order,s,f,transform)
        except (Limit,ValueError,TimeoutError,RecursionError) as exc:
            log.append(type(exc).__name__)
            continue
        finally:
            signal.alarm(0)
        try:
            result=replay(name,msg)
        except subprocess.TimeoutExpired:
            log.append("timeout")
            continue
        if result is None:
            log.append("refused")
            continue
        raw,values=result
        path=out/(t["id"]+"-"+mode+".jsonl")
        with path.open("xb") as fp:
            fp.write(raw)
        record_.update(status="verified",method=name,plan=j,plan_hash=key,
                       proof=digest(path),size=len(raw),damaged=4,**values)
        log.append("verified")
        break
    record_.update(us=(time.monotonic_ns()-start)//1000,trials=" ".join(log))
    print(record_["id"][:8],mode,record_["method"],record_["trials"],flush=True)
    return record_


def run(root,out,n):
    out.mkdir(parents=True,exist_ok=False)
    jobs=[(root,out,t,k) for t in read(root/"inputs.jsonl")for k in ("guarded","full")]
    with ProcessPoolExecutor(n) as pool:
        rows=list(pool.map(job,jobs))
    write(out,"suites",FIELDS,rows)
    print(Counter((r["mode"],r["status"],r["method"]) for r in rows))


if __name__=="__main__":
    ap=ArgumentParser(description=__doc__)
    ap.add_argument("root",type=Path)
    ap.add_argument("output",type=Path)
    ap.add_argument("--jobs",type=int,default=2)
    a=ap.parse_args()
    run(a.root.resolve(),a.output.resolve(),a.jobs)
