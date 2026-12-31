#!/usr/bin/env python3
"""Endpoint certificates on retracted diagrams of the original observations.

The two colors are source-defined inputs on which the target does or
does not return the same defined value. The compressed rows include a
projection isolating the hit rows, also recovering all miss rows.
"""
import json
import sys

if __package__:
    from .verify_barrel import Diagram, constant, execute, numeral, require
    from .verify_cofactors import cells, layout, retract, unfold, words
    from .verify_diagram_set import generators
    from .verify_exposure import metrics, size
else:
    from verify_barrel import Diagram, constant, execute, numeral, require
    from verify_cofactors import cells, layout, retract, unfold, words
    from verify_diagram_set import generators
    from verify_exposure import metrics, size


def marked(d,a,b,xs,view):
    v,g,s=words(d,a,xs,view)
    u,h,c=execute(d,b,xs)
    require(len(v)==len(u))
    ok=d.both(h,c)
    bad=d.inv(d.both(ok,d.equal(v,u)))
    original=[(1,),*xs,*s]
    target=tuple(d.both(ok,k) for k in u)
    side=[tuple(d.both(bad,k) for k in col) for col in original]
    return g,[*original,target,*side],len(original)


def colored(a,b,view,order,split,fiber):
    ns,w=layout(a,b)
    require(type(order) is list and len(order)==sum(ns))
    require(all(type(v) is list and len(v)==2 and all(type(x) is int for x in v) for v in order))
    require(sorted(order)==[[i,j] for i,n in enumerate(ns) for j in range(n)])
    require(type(split) is int and 0<=split<=min(6,len(order)))
    rows=[]
    stats=dict(nodes=0,probes=0,cells=0)
    for fixed in range(1<<split):
        d=Diagram(order)
        var={tuple(t):(fixed>>i)&1 if i<split else d.intern(i,0,1) for i,t in enumerate(order)}
        xs=[tuple(var[i,j] for j in range(n)) for i,n in enumerate(ns)]
        live,cols,k=marked(d,a,b,xs,view)
        require(type(fiber) is int and -1<=fiber<k-1-len(ns))
        selector=cols[1+len(ns)+fiber] if fiber>=0 else ()
        if live:
            for g in cells(d,live,selector):
                data,count=unfold(d,retract(d,g,cols))
                selected,_=generators(data,w)
                rows.extend(data[j] for j in selected)
                stats["probes"]+=count
                stats["cells"]+=1
        stats["nodes"]=max(stats["nodes"],len(d.nodes))
        d.ite.cache_clear()
        del d.ite
    require(rows)
    for row in rows:
        require(len(row)==2*k+1 and row[k+1] in (0,1) and
                row[k+1:]==[row[k+1]*v for v in row[:k]])
    # A second reduction keeps only concrete points spanning the colored rows.
    keep,_=generators(rows,w)
    return [rows[j] for j in keep],k,w,stats


def concrete(a,b,view,pt):
    ns,_=layout(a,b)
    require(type(pt) is list and len(pt)==len(ns))
    xs=[constant(n,numeral(t,n)) for n,t in zip(ns,pt,strict=True)]
    d=Diagram([])
    try:
        valid,cols,k=marked(d,a,b,xs,view)
        require(valid==1)
        return [sum(bit<<i for i,bit in enumerate(field)) for field in cols],k
    finally:
        d.ite.cache_clear()
        del d.ite


def audit(msg):
    require(type(msg) is dict and set(msg)=={"left","right","view","proof"})
    a,b,view,c=msg["left"],msg["right"],msg["view"],msg["proof"]
    require(type(c) is dict and set(c)=={"split","order","fiber","low","high"})
    require(type(c["low"]) is type(c["high"]) is list and
            0<len(c["low"])==len(c["high"])<=1024)
    measured={}
    _,w=layout(a,b)
    for label in ("low","high"):
        pts=c[label]
        require(len({tuple(t) for t in pts})==len(pts))
        data=[]
        for point in pts:
            row,k=concrete(a,b,view,point)
            data.append(row)
        measured[label]=sum(r[k+1] for r in data),size([r[:k] for r in data],w)
    rows,k,w,stats=colored(a,b,view,c["order"],c["split"],c["fiber"])
    report=metrics(rows,k,w)
    for label in ("low","high"):
        require(len(c[label])==report["k"] and measured[label]==(report[label],report["volume"]))
    return dict(result=report,stats=stats)


if __name__=="__main__":
    sys.setrecursionlimit(10000)
    for line in sys.stdin:
        try:
            print(json.dumps(audit(json.loads(line)),sort_keys=True),flush=True)
        except Exception:
            print("REJECTED",flush=True)
