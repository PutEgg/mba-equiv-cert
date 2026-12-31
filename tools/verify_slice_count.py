#!/usr/bin/env python3
"""Exact counts for a guarded runtime shift and a product or a window.

Reconstruct the claim from the typed DAGs. No statistical estimation or
unverified model-count inputs. The two DAGs must differ at just one shift.
"""
import json
import sys

if __package__:
    from .verify_barrel import Diagram, check_inputs, constant, execute, require
else:
    from verify_barrel import Diagram, check_inputs, constant, execute, require


def floor_sum(n,m,a,b):
    """Sum floor((a*i+b)/m) from 0 through n-1 by Euclidean reciprocity."""
    require(n>=0 and m>0 and a>=0 and b>=0)
    q,a=divmod(a,m)
    r,b=divmod(b,m)
    term=q*n*(n-1)//2+r*n
    if not n or not a:
        return term
    h=(a*(n-1)+b)//m
    return term+n*h-floor_sum(h,a,m,m-b+a-1)


def window(w,c,k,b,r,d):
    """Count x with different d-bit slices starting at bit r.

    Compute (k*(x >> c)+b) modulo 2^w. The other expression uses
    sign fill. Only inputs with sign bit one and a nonzero shift matter.
    """
    require(1<=w<=64 and 0<=c<w and 0<=r<w and 1<=d<=w-r)
    require(0<=k<1<<w and 0<=b<1<<w)
    n=1<<(w-c-1)
    cell=1<<r
    limit=cell<<d
    delta=(-k*(1<<(w-c)))%limit
    if not delta:
        return 0
    if cell<=delta<=limit-cell:
        return 1<<(w-1)
    # For a negative input, its logical reading is n+i, i in [0,n).
    # A positive small displacement crosses a boundary on the final
    # delta residues. A small negative displacement crosses on the first.
    start=b+k*n
    if delta<cell:
        count=floor_sum(n,cell,k,start+delta)-floor_sum(n,cell,k,start)
    else:
        slip=limit-delta
        count=n+floor_sum(n,cell,k,start)-floor_sum(n,cell,k,start+cell-slip)
    require(0<=count<=n)
    return count<<c


def opcode(p,v):
    if v.startswith("%t"):
        return p["ops"][int(v[2:])]
    return (None,None,[],[],0)


def var(v):
    require(v.startswith("%a"))
    return int(v[2:])


def apart(p,v,c):
    """The preimage count and the unique argument used by a legal count."""
    if v.startswith("%a"):
        i=var(v)
        return i,int(c<1<<p["widths"][i])
    op,n,args,_,_=opcode(p,v)
    if op=="zext":
        i,m=apart(p,args[0],c%(1<<n))
        return i,m*int(c<1<<n)
    require(op in ("add","sub"))
    a,b=args
    if a.isdecimal():
        value=c-int(a) if op=="add" else int(a)-c
        return apart(p,b,value%(1<<n))
    require(b.isdecimal())
    value=c-int(b) if op=="add" else c+int(b)
    return apart(p,a,value%(1<<n))


def times_const(args):
    a,b=args
    if a.isdecimal():
        a,b=b,a
    require(b.isdecimal())
    return a,int(b)


def product_sign(p,x,w):
    """Return the data variables and the number of tuples setting the top bit."""
    op,n,args,_,_=opcode(p,x)
    if op=="mul" and all(t.startswith("%") for t in args):
        a,b=args
        if b.startswith("%t"):
            a,b=b,a
        code,_,factors,_,_=opcode(p,a)
        require(code=="and")
        uses=[var(s) for s in factors+[b]]
        require(len(set(uses))==3)
        return uses,(4**w-3**w)<<(w-1)
    k=1
    if op=="mul":
        x,k=times_const(args)
    code,n,args,_,_=opcode(p,x)
    if code=="shl":
        x,s=args
        k<<=int(s)
    return [var(x)],(1<<(w-1)) if k%(1<<w) else 0


def shape(p,q):
    ns=check_inputs(p,q)
    # Validate references, widths and spelling before doing structural reasoning.
    for side in (p,q):
        d=Diagram([])
        try:
            execute(d,side,[constant(n,0) for n in ns])
        finally:
            d.ite.cache_clear()
            del d.ite
    require(p["ret"]==q["ret"])
    i,=[j for j,(a,b) in enumerate(zip(p["ops"],q["ops"],strict=True)) if a!=b]
    op,w,(x,c),flags,_=p["ops"][i]
    require(op=="lshr" and w>1 and q["ops"][i]==["ashr",*p["ops"][i][1:]])
    for j,(code,n,args,fs,_) in enumerate(p["ops"]):
        require(not fs)
        if code in ("lshr","ashr","shl") and j not in (i,len(p["ops"])-1):
            require(args[1].isdecimal() and int(args[1])<n)
    code,n,(guard,amount,z),_,_=opcode(p,c)
    require(code=="select" and z=="0" and opcode(p,guard)==["cmp_ult",w,[amount,str(w)],[],1])
    last=p["ops"][-1]
    require(last==["lshr",1,["0",last[2][1]],[],0] and
            opcode(p,last[2][1])==["xor",1,[guard,"1"],[],0])
    return i,w,x,amount


def analyze(p,q):
    i,w,x,amount=shape(p,q)
    source=p["widths"]
    counts=[apart(p,amount,c) for c in range(w)]
    j,={a for a,b in counts}
    copies=1<<(sum(source)-source[j])
    eligible=[c for c,(_,n) in enumerate(counts) if n]
    require(eligible)
    if x.isdecimal() and int(x)<1<<(w-1):
        # Both candidate instructions are identical functions. Later
        # operations may depend on their result in any way.
        hits={c:0 for c in eligible}
        kind="clear"
    else:
        d,t=p["ret"]
        code,n,args,_,_=opcode(p,t)
        if code=="trunc":
            require(n==w)
            t=args[0]
        else:
            require(d==w)
        if t=="%t"+str(i):
            data,negative=product_sign(p,x,w)
            require(j not in data)
            factor=1<<(sum(source)-source[j]-len(data)*w)
            hits={c:(factor*negative if c+d>w else 0) for c in eligible}
            kind="sign"
        else:
            idx=var(x)
            require(idx!=j)
            code,n,args,_,_=opcode(p,t)
            r=0
            while code=="lshr":
                require(n==w and args[1].isdecimal())
                t=args[0]
                r+=int(args[1])
                code,n,args,_,_=opcode(p,t)
            require(r<w)
            d=min(w-r,d)
            b=0
            if code=="add":
                t,b=times_const(args)
                code,n,args,_,_=opcode(p,t)
            k=1
            if code=="mul":
                t,k=times_const(args)
            require(t=="%t"+str(i))
            hits={c:window(w,c,k,b,r,d)*(copies>>w) for c in eligible}
            kind="slice"
    live=copies*len(eligible)
    require(all(0<=v<=copies for v in hits.values()))
    return dict(rule=kind,bits=sum(source),width=w,counts=eligible,by_count=[str(v) for v in hits.values()],
                live=str(live),target=str(live),lost="0",gain="0",different=str(sum(hits.values())))


if __name__=="__main__":
    for line in sys.stdin:
        try:
            item=json.loads(line)
            require(type(item) is dict and set(item)=={"left","right"})
            print(json.dumps(analyze(item["left"],item["right"]),sort_keys=True),flush=True)
        except Exception:
            print("REJECTED",flush=True)
