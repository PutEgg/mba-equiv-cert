#!/usr/bin/env python3
"""Verify optimal class monitors, including concrete points in the original trace."""
import sys
import json

if __package__:
    from .verify_profile import audit,masks,normalize
    from .verify_barrel import Diagram,constant,numeral,require
    from .verify_diagram_set import generators
else:
    from verify_profile import audit,masks,normalize
    from verify_barrel import Diagram,constant,numeral,require
    from verify_diagram_set import generators


def concrete(profile,point):
    ps=profile["programs"]
    ns=ps[0]["widths"]
    d=Diagram([])
    try:
        require(type(point) is list and len(point)==len(ns))
        xs=[constant(n,numeral(v,n)) for n,v in zip(ns,point,strict=True)]
        regions,_,data=masks(d,ps,xs,profile["view"])
        require(sum(regions)==1)
        return regions.index(1),[1,*map(int,point),*(sum(t<<k for k,t in enumerate(v)) for v in data)]
    finally:
        d.ite.cache_clear()
        del d.ite


def restore(profile,bag,w):
    """Undo a private unit substitution on observed data, then check
    each retained generator by evaluating the original programs."""
    trans=profile["proof"]["transform"]
    ns=profile["programs"][0]["widths"]
    view=profile["view"]
    n=len(ns)
    if trans and trans[0]=="unit":
        _,factor=normalize(profile["programs"],w,trans)
        _,arg,j=trans
        inverse=pow(factor,-1,1<<w)
        columns=[arg+1]
        if view=="all":
            if j:
                columns.append(n+1)
        else:
            names={"%a"+str(arg)}
            if j:
                names.add("%t0")
            columns.extend(n+3+2*i for i,t in enumerate(view) if t[2] in names)
        bag=[[row.copy() for row in g] for g in bag]
        for group in bag:
            for row in group:
                for i in columns:
                    row[i]=row[i]*inverse%(1<<w)
    for i,g in enumerate(bag):
        for row in g:
            require(concrete(profile,list(map(str,row[1:n+1])))==(i,row))
    return bag


def check(profile,bag,r,extra):
    w,k,u=r["w"],r["k"],r["universal"]
    require(type(extra) is dict and set(extra)=={"points","gates"})
    gates=extra["gates"]
    require(type(gates) is list and len(gates)==u)
    weights=[]
    for gate in gates:
        require(type(gate) is dict and set(gate)=={"group","weights"})
        j,coeff=gate["group"],gate["weights"]
        require(type(j) is int and 0<=j<4 and bag[j] and type(coeff) is list)
        require(len(coeff)==len(bag[j][0]))
        weights.append((j,[numeral(v,w) for v in coeff]))
    require(len({i for i,_ in weights})==u)

    def lift(i,row):
        code=[sum(a*b for a,b in zip(row,c,strict=True))%(1<<w) if i==j else 0 for j,c in weights]
        require(all(v in (0,1<<(w-1)) for v in code))
        return row+code

    groups=[[lift(i,row) for row in g] for i,g in enumerate(bag)]
    rows=[row for g in groups for row in g]
    chosen,volume=generators(rows,w)
    require(len(chosen)==k+u and volume==r["volume"]+u)
    for j,g in enumerate(groups):
        if g:
            others=[row for i,items in enumerate(groups) if i!=j for row in items]
            require(generators(others,w)[1]<volume)
    pts=extra["points"]
    require(type(pts) is list and len(pts)==k+u)
    sample=[lift(*concrete(profile,point)) for point in pts]
    require(generators(sample,w)[1]==volume)
    return dict(k=k,cost=u,size=k+u,volume=volume,groups=sum(bool(g)for g in bag))


def inspect(profile,bag,report,extra):
    data=check(profile,bag,report,extra)
    # Exercise the same checker on a truncated basis and a zeroed gate.
    damaged=[dict(extra,points=extra["points"][:-1])]
    gates=extra["gates"]
    if gates:
        first=dict(gates[0],weights=["0"]*len(gates[0]["weights"]))
        damaged.append(dict(extra,gates=[first,*gates[1:]]))
    else:
        damaged.append(dict(extra,gates=[{}]))
    for bad in damaged:
        try:
            check(profile,bag,report,bad)
        except ValueError:
            continue
        raise ValueError("bad monitor accepted")
    return dict(data,refused=len(damaged))


def certify(msg,details=False):
    require(type(msg) is dict and set(msg)=={"profile","extension"})
    profile=msg["profile"]
    store=[]
    def verify(groups,r):
        store.append(inspect(profile,restore(profile,groups,r["w"]),r,msg["extension"]))
    report=audit(profile,verify)
    return dict(marker=store[0],**report) if details else store[0]


if __name__=="__main__":
    sys.setrecursionlimit(10000)
    for line in sys.stdin:
        try:
            print(json.dumps(certify(json.loads(line),sys.argv[1:]==["--details"])),flush=True)
        except Exception:
            print("REJECTED",flush=True)
