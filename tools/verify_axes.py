#!/usr/bin/env python3
"""Certificates for a translated input word and a separate bitwise context.

A proposed table is never assumed to describe the programs. Any offset
table with zero at row 0 induces a permutation. Check the resulting
additive separation instruction by instruction on both original DAGs.
"""
from functools import lru_cache
import json
import sys

if __package__:
    from .verify_barrel import Diagram, numeral, require
    from .verify_cofactors import at, cells, layout, retract, unfold, words
    from .verify_colored import concrete
    from .verify_diagram_set import generators
    from .verify_exposure import metrics
    from .verify_transfer import double, pick, volume
else:
    from verify_barrel import Diagram, numeral, require
    from verify_cofactors import at, cells, layout, retract, unfold, words
    from verify_colored import concrete
    from verify_diagram_set import generators
    from verify_exposure import metrics
    from verify_transfer import double, pick, volume


def context(n,w,pivot,count,offsets):
    require(3<=n<=9 and type(pivot) is type(count) is int and
            0<=count<n and 0<=pivot<n and count!=pivot)
    r=1<<(n-2)
    require(type(offsets) is list and len(offsets)==r)
    delta=tuple(numeral(v,w) for v in offsets)
    require(not delta[0])
    blank=(0,)*r
    mask=(1<<w)-1
    table=[]
    bit=0
    for i in range(n):
        if i==pivot:
            table.append((delta,None))
        elif i==count:
            table.append((blank,None))
        else:
            vals=tuple(mask*((j>>bit)&1) for j in range(r))
            table.append((vals,vals))
            bit+=1
    return table


def offsets_for(a,w,start):
    """Pairs consist of variations and an optional single-bit truth table.

    Nonlinear processing of a mixed word is forbidden. A zero variation
    table is the identically zero variation by bit-slice linearity.
    """
    env={"%a"+str(i):v for i,v in enumerate(start)}
    blank=(0,)*len(start[0][0])
    mask=(1<<w)-1

    def get(s):
        if s in env:
            return env[s]
        # The typed interpreter already ruled out other operands.
        val=int(s)
        return blank, (val,)*len(blank) if val in (0,mask) else None

    variation=[]
    for k,(op,n,terms,flags,_) in enumerate(a["ops"]):
        require(not flags)
        operands=[get(t) for t in terms]
        truth=None
        if n==w and op in ("and","or","xor") and all(t[1] is not None for t in operands):
            combine={"and":int.__and__,"or":int.__or__,"xor":int.__xor__}[op]
            truth=tuple(map(combine,operands[0][1],operands[1][1]))
            delta=tuple((t-truth[0])&mask for t in truth)
        elif n==w and op in ("add","sub"):
            s=1 if op=="add" else -1
            delta=tuple((x+s*y)&mask for x,y in zip(operands[0][0],operands[1][0],strict=True))
        else:
            require(all(not any(v) for v,_ in operands))
            delta=blank
        variation.append(delta)
        env["%t"+str(k)]=delta,truth
    return get(a["ret"][1])[0],variation,lambda x:get(x)[0]


def project(d,program,xs,view,w,start):
    answer,g,data=words(d,program,xs,view)
    delta,all_,get=offsets_for(program,w,start)
    if view=="all":
        return answer,g,data,delta,all_
    nil=(0,)*len(delta)
    out=[delta]
    for i,(here,n,term,valid) in enumerate(view):
        require(not any(get(here)) and not any(get(valid)))
        v=get(term)
        # A nonconstant offset needs an always-active observation.
        if any(v):
            require(n==w and not d.both(g,d.inv(data[1+2*i][0])))
        out.extend((nil,v))
    return answer,g,data,delta,out


def models(d,node):
    @lru_cache(None)
    def count(t):
        if t<=1:
            return t
        i,l,h=d.nodes[t]
        return sum(count(x)<<(d.nodes[x][0]-i-1) for x in (l,h))
    return count(node)<<d.nodes[node][0]


def spans(a,b,views,pivot,count,offsets,exposure):
    ns,w=layout(a,b)
    n=len(ns)
    require(ns==[w]*n and type(views) is list and len(views)==2)
    start=context(n,w,pivot,count,offsets)
    order=[(i,j) for i in (count,pivot) for j in reversed(range(w))]
    d=Diagram(order)
    inp={bit:d.intern(k,0,1) for k,bit in enumerate(order)}
    xs=[tuple(inp.get((i,j),0) for j in range(w)) for i in range(n)]
    u,g,left,du,dl=project(d,a,xs,views[0],w,start)
    v,h,right,dv,dr=project(d,b,xs,views[1],w,start)
    require(g==h and g and len(u)==len(v) and du==dv)
    hit=d.both(g,d.inv(d.equal(u,v)))
    require(exposure or not hit)
    total=models(d,g)<<(w*(n-2))
    errors=models(d,hit)<<(w*(n-2))
    pos=1+n+len(left)
    cols=[(1,),*xs,*left]
    ds=[(0,)*len(du),*(z[0] for z in start),*dl]
    if exposure:
        cols.append(v)
        ds.append(dv)
    else:
        cols.extend(right)
        ds.extend(dr)
    mask=(1<<w)-1
    rows=[]
    probes=parts=0
    for color,guard in enumerate((d.both(g,d.inv(hit)),hit)):
        if not guard:
            continue
        core=[]
        for group in cells(d,guard,xs[count]):
            data,amount=unfold(d,retract(d,group,cols))
            probes+=amount
            parts+=1
            keep,_=generators(data,w)
            core.extend(data[i] for i in keep)
        ids,_=generators(core,w)
        base=[core[i] for i in ids]
        # The anchor plus all broadcasts generates every context difference.
        for col in list(zip(*ds,strict=True))[1:]:
            base.append([(x+v)&mask for x,v in zip(base[0],col,strict=True)])
        if exposure:
            base=[r+[color*v for v in r[:pos]] for r in base]
        rows.extend(base)
    d.ite.cache_clear()
    del d.ite
    require(len({tuple(r[1:n+1])for r in rows})==len(rows))
    return rows,pos,w,dict(live=str(total),different=str(errors)),dict(
        nodes=len(d.nodes),probes=probes,cells=parts,contexts=len(du))

def sharing(a,b,views,proof,upper,pos,w):
    require(set(proof)=={"points","source","target","joint","shared"})
    pts=proof["points"]
    require(type(pts) is list and 0<len(pts)<=1024 and len(pts)==len(set(map(tuple,pts))))
    rows=[]
    for pt in pts:
        row,check=at(a,b,views,pt)
        require(check==pos)
        rows.append(row)
    d=1+len(a["widths"])
    x=[r[:pos] for r in rows]
    y=[r[:d]+r[pos:] for r in rows]

    def basis(data,name):
        chosen=pick(data,proof[name])
        v=volume(data,w)
        require(volume(chosen,w)==v and len(chosen)==v-volume(double(data),w))
        return len(chosen),v

    joint,v=basis(rows,"joint")
    require(volume(upper,w)==v)
    source,r=basis(x,"source")
    target,s=basis(y,"target")
    both=proof["shared"]
    require(volume(pick(x,both),w)==r and volume(pick(y,both),w)==s)
    require(len(both)==max(source,target))
    return dict(source=source,target=target,shared=len(both),joint=joint,volume=v,left=r,right=s,
                add_target=s-volume(double(y)+pick(y,proof["source"]),w),
                add_source=r-volume(double(x)+pick(x,proof["target"]),w))


def audit(m):
    require(type(m) is dict and set(m)=={"left","right","views","proof","mode","pivot","count","offsets"})
    a,b,views,p=m["left"],m["right"],m["views"],m["proof"]
    mode=m["mode"]
    require(mode in ("exposure","transfer") and type(p) is dict)
    rows,pos,w,counts,stats=spans(a,b,views,m["pivot"],m["count"],m["offsets"],mode=="exposure")
    if mode=="exposure":
        require(set(p)=={"low","high"})
        result=metrics(rows,pos,w)
        for side in ("low","high"):
            pts=p[side]
            require(type(pts) is list and len(pts)==len(set(map(tuple,pts)))==result["k"])
            data=[concrete(a,b,views[0],pt)[0] for pt in pts]
            require(volume([r[:pos] for r in data],w)==result["volume"])
            require(sum(r[pos+1] for r in data)==result[side])
    else:
        result=sharing(a,b,views,p,rows,pos,w)
    return dict(result=dict(result,w=w,**counts),stats=stats)


if __name__=="__main__":
    sys.setrecursionlimit(10000)
    for line in sys.stdin:
        try:
            print(json.dumps(audit(json.loads(line)),sort_keys=True),flush=True)
        except Exception:
            print("REJECTED",flush=True)
