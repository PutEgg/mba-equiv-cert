#!/usr/bin/env python3
"""Projection and exact error exposure on the entire defined source domain.

Propagate the row [P, f, e P]. Here e marks a different return or loss
of definedness, f is the new return with zero outside its domain.
The eP and (1-e)P images recover BOTH colored spans before counting ranks.
"""
import json
import sys

if __package__:
    from .verify_barrel import check_inputs, constant, Diagram, execute, numeral, require
    from .verify_diagram_set import generators, represent, widths
else:
    from verify_barrel import check_inputs, constant, Diagram, execute, numeral, require
    from verify_diagram_set import generators, represent, widths


def project(p,q,keep,d,xs):
    trace=list(xs)
    a,v,g=execute(d,p,xs,trace)
    b,y,h=execute(d,q,xs)
    require(len(a)==len(b))
    live=d.both(v,g)
    legal=d.both(y,h)
    bad=d.inv(d.both(legal,d.equal(a,b)))
    original=xs+[trace[len(xs)+i] for i in keep]
    target=tuple(d.both(legal,t) for t in b)
    colored=[tuple(d.both(bad,t) for t in word) for word in original]
    return live,[*original,target,(bad,),*colored]


def table(p,q,keep,order,split):
    ns=check_inputs(p,q)
    w=max(widths(p)[1],widths(q)[1])
    require(type(keep) is list and all(type(i) is int and 0<=i<len(p["ops"]) for i in keep))
    require(keep==sorted(set(keep)))
    require(type(order) is list and len(order)==sum(ns))
    require(all(type(t) is list and len(t)==2 and all(type(i) is int for i in t) for t in order))
    require(sorted(order)==[[i,b] for i,n in enumerate(ns) for b in range(n)])
    require(type(split) is int and 0<=split<=min(6,len(order)))
    rows=[]
    for fixed in range(1<<split):
        d=Diagram(order)
        vars_={tuple(bit):(fixed>>j)&1 if j<split else d.intern(j,0,1) for j,bit in enumerate(order)}
        xs=[tuple(vars_[i,b] for b in range(n)) for i,n in enumerate(ns)]
        live,signals=project(p,q,keep,d,xs)
        _,basis,_=represent(d,live,signals,w,len(ns))
        rows.extend(basis)
    require(rows)
    k=1+len(ns)+len(keep)
    for row in rows:
        require(len(row)==2*k+1 and row[k+1] in (0,1) and
                row[k+1:]==[row[k+1]*v for v in row[:k]])
    return rows,k,w


def size(rows,w):
    return generators(rows,w)[1]


def doubled(rows):
    return [[2*x for x in r] for r in rows]


def metrics(rows,k,w):
    source=[r[:k] for r in rows]
    two=doubled(source)
    base=size(two,w)
    total=size(source,w)
    a=total-base
    selected=[r[k+1:] for r in rows]
    missed=[[x-y for x,y in zip(left,right,strict=True)] for left,right in zip(source,selected,strict=True)]
    left=size(two+missed,w)-base
    right=size(two+selected,w)-base

    def added(j):
        ext=[r[:k]+[r[j]] for r in rows]
        return size(ext,w)-size(doubled(ext),w)

    word,flag=added(k),added(k+1)
    require(max(left,right)<=a<=left+right and a<=min(word,flag)<=max(word,flag)<=a+1)
    return dict(w=w,k=a,volume=total,word=word,flag=flag,low=a-left,high=right)


def concrete(p,q,keep,point):
    require(type(point) is list and len(point)==len(p["widths"]))
    xs=[constant(n,numeral(v,n)) for v,n in zip(point,p["widths"],strict=True)]
    d=Diagram([])
    try:
        live,signals=project(p,q,keep,d,xs)
        require(live==1)
        return [1]+[sum(x<<i for i,x in enumerate(t)) for t in signals]
    finally:
        d.ite.cache_clear()
        del d.ite


def audit(msg):
    require(type(msg) is dict and set(msg)=={"left","right","columns","proof"})
    p,q,c,z=msg["left"],msg["right"],msg["columns"],msg["proof"]
    require(type(z) is dict and set(z)=={"split","order","low","high"})
    require(type(z["low"]) is type(z["high"]) is list and len(z["low"])==len(z["high"]))
    rows,k,w=table(p,q,c,z["order"],z["split"])
    report=metrics(rows,k,w)
    for side in ("low","high"):
        pts=z[side]
        require(type(pts) is list and len(pts)==report["k"])
        seen=[concrete(p,q,c,t) for t in pts]
        require(len({tuple(t) for t in pts})==len(pts))
        require(size([r[:k] for r in seen],w)==report["volume"])
        require(sum(r[k+1] for r in seen)==report[side])
    return report


if __name__=="__main__":
    sys.setrecursionlimit(10000)
    for line in sys.stdin:
        try:
            print(json.dumps(audit(json.loads(line)),sort_keys=True),flush=True)
        except Exception:
            print("REJECTED",flush=True)
