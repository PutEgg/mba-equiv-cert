"""Propose exposure certificates for affine changes of variable or product cuts."""
from copy import deepcopy
import json
from pathlib import Path
from random import Random
import subprocess
import sys

from tools.verify_diagram_set import generators
from tools.verify_exposure import concrete, doubled, metrics, size
from tools.verify_relaxed import relax, upper

from .exposure_proof import record, trials
from .path_order import orders, priorities

ROOT=Path(__file__).resolve().parents[2]


def cuts(p,q):
    for target in ("mul","sub","add"):
        for i,v in enumerate(p["ops"]):
            if v[0]!=target:
                continue
            for j in ((-1,) if target=="mul" else (0,1)):
                try:
                    relax(p,q,[i,j])
                    yield [i,j]
                except ValueError:
                    continue


def plans(p,q):
    for cut in cuts(p,q):
        a,b=relax(p,q,cut)
        first=priorities(a)
        base=list(orders(a))
        mixed=base[1]
        low=[t for t in base[3] if t[0] in first and t[1]<6]
        data=[t for t in mixed if t[0] not in first]
        rest=[t for t in mixed if t[0] in first and t not in low]
        seen=set()
        for order,split in [(mixed,0),(low+data+rest,min(2,len(low))),
                            (base[3],0),(low+data+rest,len(low[:6]))]:
            key=tuple(map(tuple,order)),split
            if key not in seen:
                seen.add(key)
                yield cut,order,split


def pool(p,q,c,rows,k):
    ns=p["widths"]
    first=priorities(p)

    def proposals():
        for r in rows:
            yield r[1:1+len(ns)]
        rng=Random(1729)
        for i in range(384):
            v=[]
            for j,n in enumerate(ns):
                x=rng.getrandbits(n)
                if i<128 and j in first:
                    x=i%64
                elif i<256 and j in first:
                    x=rng.randrange(64)
                elif i<320 and j in first:
                    x=255-i
                elif i<32:
                    x=(0,-1,1,1<<(n-1))[i%4]
                v.append(x%(1<<n))
            yield v

    classified={}
    for v in proposals():
        if tuple(v) in classified:
            continue
        try:
            r=concrete(p,q,c,list(map(str,v)))
        except ValueError:
            continue
        classified[tuple(v)]=r
    return list(classified.values())


def solve(p,q,c,cut,order,split):
    rows,k,w=upper(p,q,c,cut,order,split)
    stats=metrics(rows,k,w)
    actual=rows if cut[1]!=-1 else pool(p,q,c,rows,k)
    if not actual or metrics(actual,k,w)!=stats:
        raise ValueError("upper and lower bounds differ")

    def point(r):
        return [str(x) for x in r[1:1+len(p["widths"])]]

    proof=dict(cut=cut,order=order,split=split,extra=[])
    reduced=doubled([r[:k] for r in rows])
    pivots,volume=generators(reduced,w)
    for tag,preferred in (("low",0),("high",1)):
        retained=[]
        basis=[reduced[i] for i in pivots]
        for r in sorted(actual,key=lambda v:v[k+1]!=preferred):
            if size(basis+[r[:k]],w)>volume+len(retained):
                retained.append(r)
                basis.append(r[:k])
                if len(retained)==stats["k"]:
                    break
        proof[tag]=list(map(point,retained))
    # At most one additional actual assignment per new coordinate.
    for j in (k,k+1):
        old=[r[:k]+[r[j]] for r in retained]
        enlarged=[r[:k]+[r[j]] for r in actual]
        volume_now=size(old,w)
        if volume_now<size(enlarged,w):
            ids,_=generators(enlarged,w)
            best=max(ids,key=lambda i:size(old+[enlarged[i]],w))
            proof["extra"].append(point(actual[best]))
    return dict(left=p,right=q,columns=c,proof=proof),stats


def replay(msg,stats,seconds=120):
    a=deepcopy(msg)
    a["proof"]["cut"]=[len(msg["left"]["ops"]),-1]
    stream=b"".join(map(record,[*trials(msg),a]))
    for cmd in ([sys.executable,"-B","-O",ROOT/"tools/verify_relaxed.py"],
                ["node",ROOT/"tools/verify_relaxed.mjs"]):
        r=subprocess.run(cmd,input=stream,capture_output=True,timeout=seconds)
        out=r.stdout.splitlines()
        if r.returncode or len(out)!=5:
            return "process"
        if out[1:]!=[b"REJECTED"]*4:
            raise ValueError("accepted an invalid claim")
        if out[0]==b"REJECTED":
            return "rejected"
        if json.loads(out[0])!=stats:
            raise ValueError("inconsistent result")
    return "verified"
