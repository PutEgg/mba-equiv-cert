"""Measure the simultaneous detection frontier of all retained logical shifts."""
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

from tools.verify_barrel import Limit
from .axis_study import proposal
from .exposure_proof import record
from .extract import fingerprint
from .path_order import orders, priorities
from .profile_proof import propose
from .publish import read, write, require, digest
from .residual_study import display
from .run import ROOT

METRICS=("k w volume pairs patterns balanced repair universal lower top n0 n1 n2 n3 lost add_a add_e add_any add_two add_three "
         +" ".join(f"r{m}" for m in range(16))).split()
FIELDS=("id pair exact both mode views observed status trials plan transform order split fiber "
        "proof size us damaged python_nodes python_cells python_probes js_nodes js_cells js_probes").split()+METRICS


def plans(a,view,site):
    ns=a["widths"]
    n=len(ns)
    w=max(ns)
    fields=(w-1).bit_length()
    prefix=priorities(a)
    common,zipper,up,mix=orders(a)
    rev=[[i,j]for i in reversed(range(n))for j in reversed(range(ns[i]))]
    if not prefix:
        prefix=set(range(n))
    focus=sorted(prefix)
    first=focus[0]
    low=sorted(common,key=lambda t: (t[0]!=first,t[1]>=fields if t[0]==first else False,
                                     t[0],-t[1]))
    # A supplied fiber identifies an observed column. Empty choices are
    # harmless. The consumers check coverage, including off the chosen cell.
    def ref(ord_):
        if view=="all":
            return ord_
        while True:
            key="%t"+str(ord_)
            seen=next((2*j+2 for j,t in enumerate(view) if t[2]==key),-1)
            if seen!=-1:
                return seen
            op,_,args,_,_=a["ops"][ord_]
            src=args[1] if op=="select" and args[2]=="0" else args[0] if op=="zext" else ""
            if not src.startswith("%t"):
                return -1
            ord_=int(src[2:])
    def source(j):
        if str(j).startswith("%t"):
            return ref(int(j[2:]))
        return -1
    selectors=[source(t[2][1])for t in a["ops"] if t[0] in ("shl","lshr") and t[1]>1]
    sel=source(a["ops"][site][2][1]) if site>=0 else -1
    alt=next((j for j in selectors if j!=-1 and j!=sel),sel)
    if a["ops"] and n>=3 and ns==[w]*n and n<=9:
        # The only proposed axes are argument zero, the last argument,
        # and the word entering the first left shift.
        cut=next((op[2][0] for op in a["ops"] if op[0]=="shl"),"")
        if cut.startswith("%t"):
            offsets=proposal(a,0,n-1,int(cut[2:]))
            trans=["axes",0,n-1,offsets]
            yield rev,0,alt,trans
            yield rev,0,-1,trans
    for i,t in enumerate(a["ops"][:2]):
        if t[0]=="mul" and n>1:
            trans=["unit",0,i]
            yield rev,0,-1,trans
            yield common,0,sel,trans
    if len(prefix)==2 and n>=3:
        if any(t[0]=="add" for t in a["ops"][:2]):
            yield low,0,sel,[]
            yield low,1,alt,[]
        yield zipper,0,sel,[]
        yield zipper,0,alt,[]
    for schedule in (common,rev,zipper,up,mix):
        yield schedule,0,-1,[]
    for k in (sel,alt):
        yield common,0,k,[]
        yield low,1,k,[]
    yield low,3,-1,[]


def replay(msg,expected):
    p=msg["proof"]
    # An incomplete suite and a malformed permutation are both refusals.
    neg=[dict(msg,proof=dict(p,balanced=p["balanced"][:-1])),
         dict(msg,proof=dict(p,order=p["order"][:-1]))]
    blob=record(msg)
    raw=blob+b"".join(map(record,neg))
    stats={}
    for lang,command in (("python",[sys.executable,"-B","-O",ROOT/"tools/verify_profile.py"]),
                         ("js",["node",ROOT/"tools/verify_profile.mjs"])):
        run=subprocess.run(command,input=raw,capture_output=True,timeout=360,check=True)
        data=run.stdout.splitlines()
        require(len(data)==3 and data[1:]==[b"REJECTED"]*2,"damaged control")
        if data[0]==b"REJECTED":
            return None
        item=json.loads(data[0])
        require(item["result"]==expected,"consumers disagree")
        stats.update({lang+"_"+k:v for k,v in item["stats"].items()})
    return blob,stats


def matrix(m):
    cols=dict(m)
    counts=cols.pop("counts")
    extra=cols.pop("extra")
    ranks=cols.pop("ranks")
    for fields,values in (("n0 n1 n2 n3 lost".split(),counts),
                          ("add_a add_e add_any add_two add_three".split(),extra),
                          (["r"+str(j) for j in range(16)],ranks)):
        cols.update(dict(zip(fields,values,strict=True)))
    require(set(cols)==set(METRICS),"results")
    return cols


def expired(*args):
    raise TimeoutError()


def followup(a,view,site):
    """Fixed schedules carried forward from Study N, in addition to its base search."""
    from .profile_extension import recipe
    if len(a["widths"]) in (2,3,4):
        try:
            yield recipe(a,site)
        except (ValueError,IndexError,TypeError):
            pass
    for order in orders(a):
        yield order,0,-1,["guard"]


def attempt(task):
    root,dest,t,mode,*post=task
    resource.setrlimit(resource.RLIMIT_CORE,(0,0))
    signal.signal(signal.SIGALRM,expired)
    sys.setrecursionlimit(10000)
    programs=[t[k]for k in ("left","right","exact_term","both_term")]
    for k,p in zip(("pair","exact","both"),programs[1:],strict=True):
        require(fingerprint(t["left"],p)==t[k],"statement")
    a=programs[0]
    view="all" if mode=="full" else display(root,t)[0]
    obs=len(a["ops"]) if mode=="full" else 1+2*len(view)
    start=time.monotonic_ns()
    log=[]
    seen=set()
    result={k:"" for k in FIELDS}
    result.update({k:t[k] for k in ("id","pair","exact","both")})
    result.update(mode=mode,status="unresolved",observed=obs,views=fingerprint(view),size=0,damaged=0)
    candidates=(followup if post else plans)(a,view,t["site"])
    for j,(order,split,fiber,change) in enumerate(candidates):
        key=fingerprint(order,split,fiber,change)
        if key in seen:
            continue
        if len(log)>=12 or time.monotonic_ns()-start>=240*10**9:
            break
        seen.add(key)
        signal.alarm(90)
        try:
            msg,expect,_=propose(programs,view,order,split,fiber,change)
        except (ValueError,Limit,TimeoutError,RecursionError) as exc:
            log.append(type(exc).__name__)
            continue
        finally:
            signal.alarm(0)
        try:
            replayed=replay(msg,expect)
        except subprocess.TimeoutExpired:
            log.append("timeout")
            continue
        if not replayed:
            log.append("refused")
            continue
        blob,stats=replayed
        path=dest/(t["id"]+"-"+mode+".jsonl")
        with path.open("xb") as fp:
            fp.write(blob)
        result.update(status="verified",plan=j,order=fingerprint(order),split=split,fiber=fiber,
                      transform=change[0] if change else "direct",size=len(blob),proof=digest(path),
                      damaged=4,**matrix(expect),**stats)
        log.append("verified")
        break
    result.update(us=(time.monotonic_ns()-start)//1000,trials=" ".join(log))
    print(result["id"][:8],mode,result["k"],result["trials"],flush=True)
    return result


def run(root,dest,n,remaining=None):
    dest.mkdir(parents=True,exist_ok=False)
    items=read(root/"inputs.jsonl")
    todo=[(root,dest,t,mode) for t in items for mode in ("guarded","full")]
    if remaining is not None:
        from .paired import table
        left={(t["id"],t["mode"]) for t in table(remaining) if t["status"]=="unresolved"}
        todo=[(*x,True) for x in todo if (x[2]["id"],x[3]) in left]
    with ProcessPoolExecutor(n) as pool:
        rows=list(pool.map(attempt,todo))
    write(dest,"profile",FIELDS,rows)
    print(Counter((r["mode"],r["status"],r["transform"])for r in rows))


if __name__=="__main__":
    ap=ArgumentParser(description=__doc__)
    ap.add_argument("root",type=Path)
    ap.add_argument("dest",type=Path)
    ap.add_argument("--jobs",type=int,default=2)
    ap.add_argument("--remaining",type=Path)
    opt=ap.parse_args()
    run(opt.root.resolve(),opt.dest.resolve(),opt.jobs,opt.remaining)
