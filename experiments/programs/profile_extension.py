"""Post-study N, separate from the frozen search. Revisit only its refusals."""
from argparse import ArgumentParser
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
import csv
import sys
import time

from .profile_study import (FIELDS,display,fingerprint,matrix,propose,read,
                            replay,require,digest,write)


def recipe(a,site):
    widths=a["widths"]
    w=widths[0]
    if len(widths)==2:
        # Small control word before value, low bits first for the carry.
        order=[[i,j]for i in (1,0) for j in range(widths[i])]
        return order,min(3,widths[1]),-1,[]
    if len(widths)==3 and widths[1]==widths[2]:
        s=min(6,(w-1).bit_length(),widths[1])
        order=[[1,i]for i in range(s)]
        order.extend([[j,i]for i in reversed(range(s,widths[1])) for j in (1,2)])
        order.extend([[2,i]for i in reversed(range(s))])
        order.extend([[0,i]for i in reversed(range(w))])
        return order,s,-1,["guard"]

    # Guess a quotient/remainder decomposition with the last input as
    # count and a possible round-up on the first. Trace dependencies of
    # the changed numerator and its multiplication partner, if any.
    require(widths==[w]*4,"no box plan")
    deps={"%a"+str(i):{i} for i in range(3)}
    partner=-1
    for j,(op,_,terms,_,_) in enumerate(a["ops"]):
        parts=[deps.get(v,set()) for v in terms]
        deps["%t"+str(j)]=set().union(*parts)
        if site==j:
            focus,=parts[0]
        if site<j and op=="mul":
            for i in range(2):
                if focus in parts[i] and len(parts[1-i])==1:
                    partner,=parts[1-i]
    order=[[i,j] for i in range(4) for j in range(w)]
    return order,0,-1,["boxes",0,focus,partner]


def solve(job):
    root,dest,t,mode=job
    sys.setrecursionlimit(10000)
    ps=[t[k]for k in ("left","right","exact_term","both_term")]
    for k,q in zip(("pair","exact","both"),ps[1:],strict=True):
        require(t[k]==fingerprint(ps[0],q),"edited statement")
    view="all" if mode=="full" else display(root,t)[0]
    order,split,fiber,change=recipe(ps[0],t["site"])
    start=time.monotonic_ns()
    msg,want,_=propose(ps,view,order,split,fiber,change)
    blob,stats=replay(msg,want)
    path=dest/(t["id"]+"-"+mode+".jsonl")
    with path.open("xb") as f:
        f.write(blob)
    r={k:t[k] for k in ("id","pair","exact","both")}
    observed=len(ps[0]["ops"]) if mode=="full" else 1+2*len(view)
    r.update(mode=mode,status="verified",plan=0,order=fingerprint(order),split=split,fiber=fiber,
             views=fingerprint(view),observed=observed,transform=change[0] if change else "direct",
             size=len(blob),proof=digest(path),damaged=4,trials="verified",**matrix(want),**stats)
    r["us"]=(time.monotonic_ns()-start)//1000
    print(t["id"][:8],mode,r["transform"],r["k"],r["us"],flush=True)
    return r


def run(base,dest,workers):
    root=base/"sites"
    dest.mkdir(parents=True,exist_ok=False)
    items={t["id"]:t for t in read(root/"inputs.jsonl")}
    with (base/"profiles/profile.csv").open(newline="") as f:
        tasks=[(root,dest,items[r["id"]],r["mode"]) for r in csv.DictReader(f)
               if r["status"]=="unresolved"]
    with ProcessPoolExecutor(workers) as pool:
        rows=list(pool.map(solve,tasks))
    write(dest,"profile",FIELDS,rows)


if __name__=="__main__":
    ap=ArgumentParser(description=__doc__)
    ap.add_argument("roots",type=Path)
    ap.add_argument("dest",type=Path)
    ap.add_argument("--jobs",type=int,default=2)
    opt=ap.parse_args()
    run(opt.roots.resolve(),opt.dest.resolve(),opt.jobs)
