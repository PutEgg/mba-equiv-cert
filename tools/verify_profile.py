#!/usr/bin/env python3
"""Bivariate hit counts for four fixed programs, on the original legal domain.

There is no assumption that the signed variant is defined everywhere.
The exact variant may lose inputs, but must agree on its remaining domain.
The fourth program must have the intersection domain there and agree with
the signed variant on it. All of these conditions are checked.
"""
from functools import lru_cache
import json
import sys

if __package__:
    from .monitor import price
    from .verify_barrel import Diagram, constant, execute, numeral, require
    from .verify_cofactors import cells, layout, retract, unfold, words
    from .verify_diagram_set import generators
else:
    from monitor import price
    from verify_barrel import Diagram, constant, execute, numeral, require
    from verify_cofactors import cells, layout, retract, unfold, words
    from verify_diagram_set import generators


def masks(d,allp,xs,view):
    src,sgn,ex,both=allp
    y,g,columns=words(d,src,xs,view)
    def answer(program):
        v,h,flags=execute(d,program,xs,fold_back=bool(d.order))
        require(len(v)==len(y))
        return v,d.both(h,flags)
    a,u=answer(sgn)
    b,v=answer(ex)
    c,t=answer(both)
    require(not d.both(d.both(g,v),d.inv(d.equal(b,y))))
    require(not d.both(g,d.xor(t,d.both(u,v))))
    require(not d.both(d.both(g,t),d.inv(d.equal(c,a))))
    match=d.both(u,d.equal(y,a))
    regions=[d.every([g,d.inv(match) if i&1 else match,d.inv(v) if i&2 else v])
             for i in range(4)]
    unsafe=d.both(g,d.inv(u))
    return regions,unsafe,columns


def census(d,x,skip):
    @lru_cache(None)
    def go(q):
        if q<2:
            return q
        j,a,b=d.nodes[q]
        return sum(go(r)<<(d.nodes[r][0]-1-j) for r in (a,b))
    return go(x)<<(d.nodes[x][0]-skip)



def normalize(programs,w,change):
    """Replace an odd multiplication of a private input (or constant
    left shift thereof) by one. The original argument and any observed
    shifted version are then rescaled by a unit; no other value changes.
    """
    _,idx,j=change
    require(type(idx) is type(j) is int and j in (0,1) and w>=2)
    require(0<=idx<len(programs[0]["widths"]) and programs[0]["widths"][idx]==w)
    x="%a"+str(idx)
    factor=0
    out=[]
    for p in programs:
        ops=p["ops"].copy()
        wire=x
        if j:
            op,n,a,f,b=ops[0]
            require(op=="shl" and n==w and not f and b==0 and len(a)==2 and a[0]==x
                    and numeral(a[1],w)<w)
            wire="%t0"
        op,n,a,f,b=ops[j]
        require(op=="mul" and n==w and not f and b==0 and len(a)==2 and a.count(wire)==1)
        pos=1-a.index(wire)
        k=numeral(a[pos],w)
        require(k&1 and (not factor or factor==k))
        factor=k
        for value in {x,wire}:
            require(all(value not in terms for _,_,terms,_,_ in ops[j+1:]) and p["ret"][1]!=value)
        repl=a.copy()
        repl[pos]="1"
        ops[j]=[op,n,repl,f,b]
        out.append(dict(p,ops=ops))
    return out,factor


def broadcasts(d,programs,view,xs,w,change):
    if __package__:
        from .verify_axes import context, project
    else:
        from verify_axes import context, project
    _,pivot,count,table=change
    ns=programs[0]["widths"]
    require(ns==[w]*len(ns))
    start=context(len(ns),w,pivot,count,table)
    left=project(d,programs[0],xs,view,w,start)
    for p in programs[1:]:
        require(project(d,p,xs,"all",w,start)[3]==left[3])
    variation=[(0,)*len(table),*(t[0]for t in start),*left[4]]
    return list(zip(*variation,strict=True))[1:]


def remap(source,roots,columns):
    """Keep only live decision nodes across a proof phase boundary."""
    dest=Diagram(source.order)
    memo={0:0,1:1}
    def clone(t):
        if t not in memo:
            k,l,h=source.nodes[t]
            memo[t]=dest.intern(k,clone(l),clone(h))
        return memo[t]
    return dest,[clone(r) for r in roots],[tuple(clone(t) for t in v) for v in columns]


def collect(d,g,cols,k,stats,w):
    # The per-manager limits still apply, including to each retraction.
    manager,parts,raw=remap(d,[g],cols)
    rows=[]
    try:
        for r in cells(manager,parts[0],raw[k] if k is not None else ()):
            child=manager
            if len(manager.nodes)>=125000:
                child,(r,),view=remap(manager,[r],raw)
            else:
                view=raw
            try:
                data,n=unfold(child,retract(child,r,view))
                stats["probes"]+=n
                stats["cells"]+=1
                stats["nodes"]=max(stats["nodes"],len(child.nodes))
                take,_=generators(data,w)
                rows.extend(data[j] for j in take)
            finally:
                if child is not manager:
                    child.ite.cache_clear()
                    del child.ite
        stats["nodes"]=max(stats["nodes"],len(manager.nodes))
    finally:
        manager.ite.cache_clear()
        del manager.ite
    return rows


def domain_slice(p):
    """Preserve the validity of every shift, including unused shifts.

    This fast path declines instruction flags. The ordinary interpreter
    still validates the complete input before the slice is used.
    """
    d=Diagram([])
    try:
        execute(d,p,[constant(n,0) for n in p["widths"]])
    finally:
        d.ite.cache_clear()
        del d.ite
    ops=p["ops"].copy()
    want=set()
    for j in reversed(range(len(ops))):
        op,n,args,flags,_=ops[j]
        require(not flags)
        if "%t"+str(j) in want:
            want.update(args)
        elif op in ("ashr","lshr","shl"):
            want.add(args[1])
            ops[j]=["lshr",n,["0",args[1]],[],0]
        else:
            ops[j]=["xor",1,["0","0"],[],0]
    return dict(p,ops=ops,ret=[1,"0"])


def derive(programs,view,order,split,fiber,change=None):
    a=programs[0]
    ns,w=layout(a,a)
    for other in programs[1:]:
        require(layout(a,other)==(ns,w))
    require(type(split) is int and 0<=split<=min(6,sum(ns)))
    require(type(order) is list and len(order)==sum(ns) and all(
        type(t) is list and len(t)==2 and all(type(i) is int for i in t) for t in order))
    require(sorted(order)==[[i,j]for i,n in enumerate(ns) for j in range(n)])
    if change is None:
        change=[]
    require(type(change) is list)
    require(all(type(p["ops"]) is list and len(p["ops"])<=256 for p in programs))
    if change and change[0]=="boxes":
        require(split==0 and type(fiber) is int and fiber==-1)
        if __package__:
            from .verify_boxes import summarize
        else:
            from verify_boxes import summarize
        return summarize(programs,view,change,w)
    product=change==["product"]
    if product:
        require(all(t[0]==len(ns)-1 for t in order[:split]))
        if __package__:
            from .product_rows import prepare,mass,lift
        else:
            from product_rows import prepare,mass,lift
        original=programs
        programs,factor,delta=prepare(original,view,w,change)
    guard=domain_slice(a) if change==["guard"] else None
    if change and change[0]=="unit":
        programs,_=normalize(programs,w,change)
    elif change and guard is None and not product:
        require(len(change)==4 and change[0]=="axes" and not split)
    bag=[[] for _ in range(4)]
    totals=[0]*5
    stats=dict(nodes=0,probes=0,cells=0)
    for fixed in range(1<<split):
        d=Diagram(order)
        try:
            vars={tuple(t):(fixed>>j)&1 if j<split else d.intern(j,0,1) for j,t in enumerate(order)}
            xs=[tuple(vars[i,j] for j in range(n)) for i,n in enumerate(ns)]
            adds=[]
            if change and change[0]=="axes":
                xs=[z if i in change[1:3] else (0,)*len(z) for i,z in enumerate(xs)]
                adds=broadcasts(d,programs,view,xs,w,change)
            live=1
            if guard is not None:
                _,live,_=execute(d,guard,xs)
                stats["nodes"]=max(stats["nodes"],len(d.nodes))
                if not live:
                    continue
                xs=retract(d,live,xs)
            parts,unsafe,data=masks(d,programs,xs,"all")
            if guard is not None:
                parts=[d.both(live,x) for x in parts]
                unsafe=d.both(live,unsafe)
            for k,root in enumerate([*parts,unsafe]):
                totals[k]+=(mass(d,root,xs,split,census) if product and not factor else census(d,root,split))
            if view!="all":
                # Hold the class roots fixed. Rebuild just the source and
                # its instrumented trace without the three target DAGs.
                stats["nodes"]=max(stats["nodes"],len(d.nodes))
                prev=d
                d,parts,xs=remap(prev,parts,xs)
                prev.ite.cache_clear()
                del prev.ite,prev
                _,_,data=words(d,programs[0],xs,view)
            require(type(fiber) is int and -1<=fiber<len(data))
            cols=[(1,),*xs,*data]
            for i,g in enumerate(parts):
                if not g:
                    continue
                k=1+len(ns)+fiber if fiber>=0 else None
                bag[i].extend(collect(d,g,cols,k,stats,w))
            stats["nodes"]=max(stats["nodes"],len(d.nodes))
        finally:
            d.ite.cache_clear()
            del d.ite
    require(any(bag))
    for j,group in enumerate(bag):
        require(bool(group)==bool(totals[j]))
        take,_=generators(group,w)
        bag[j]=[group[i]for i in take]
        if bag[j]:
            for delta in adds:
                bag[j].append([(x+y)%(1<<w) for x,y in zip(bag[j][0],delta,strict=True)])
    if product:
        bag=lift(original,view,bag,w,factor,delta,masks)
    return bag,w,totals,stats


def measure(bag,w,totals):
    """Ranks of images in M/2M, not the minimum sizes of the submodules."""
    rows=[r for group in bag for r in group]
    def size(v):
        return generators(v,w)[1]
    chosen,vol=generators(rows,w)
    twice=[[2*x for x in rows[i]] for i in chosen]
    base=size(twice)
    k=vol-base
    require(k==len(chosen))
    rank=[]
    for subset in range(16):
        part=[r for j,g in enumerate(bag) if subset>>j&1 for r in g]
        rank.append(size(twice+part)-base)
    extra=[]
    for bits in (1,2,4,3,7):
        enlarged=[]
        for j,g in enumerate(bag):
            tags=(j&1,j>>1,int(j!=0))
            flag=[t for i,t in enumerate(tags) if bits>>i&1]
            enlarged.extend(row+flag for row in g)
        extra.append(len(generators(enlarged,w)[0])-k)
    info=profile(k,rank)
    info.update(price(bag,k,w,rank,extra[-1]))
    require(rank[0]==0 and rank[-1]==k and all(bool(rank[1<<j])==bool(bag[j]) for j in range(4)))
    require(info["repair"]<=extra[-1]<=3)
    return dict(k=k,w=w,volume=vol,ranks=rank,counts=list(map(str,totals)),extra=extra,**info)


def quotas(k,ranks):
    # a,b are marginal counts, z is the overlap. Every subset bound gives
    # one lower or upper bound on z, or a test independent of z.
    signs=[sum((1,-1,-1,1)[i] for i in range(4) if m>>i&1) for m in range(16)]
    for a in range(k-ranks[5],ranks[10]+1):
        for b in range(k-ranks[3],ranks[12]+1):
            c=[k-a-b,a,b,0]
            lo=max(0,a+b-k)
            hi=min(a,b)
            for m in range(1,15):
                v=ranks[m]-sum(c[i] for i in range(4) if m>>i&1)
                s=signs[m]
                if s>0:
                    hi=min(hi,v//s)
                elif s<0:
                    lo=max(lo,-((-v)//s))
                elif v<0:
                    hi=-1
                if lo>hi:
                    break
            if lo<=hi:
                yield a,b,lo,hi


def profile(k,ranks):
    # Maximum shortfall for one representative of each nonempty class.
    require(0<k<=256)
    support=sum(1<<i for i in range(4) if ranks[1<<i])
    repair=max((mask&support).bit_count()-ranks[mask] for mask in range(16))
    pairs=joint=0
    balance=-1
    for a,b,lo,hi in quotas(k,ranks):
        pairs+=1
        joint+=hi-lo+1
        balance=max(balance,min(a,b))
    require(pairs>0)
    return dict(pairs=pairs,patterns=joint,balanced=balance,repair=repair)


def audit(msg,visit=None):
    require(type(msg) is dict and set(msg)=={"programs","view","proof"})
    programs,view,p=msg["programs"],msg["view"],msg["proof"]
    require(type(programs) is list and len(programs)==4)
    require(type(p) is dict and set(p)=={"order","split","fiber","balanced","cover","transform"})
    require(type(p["transform"]) is list)
    groups,w,counts,stats=derive(programs,view,p["order"],p["split"],p["fiber"],p["transform"])
    result=measure(groups,w,counts)
    if visit is not None:
        visit(groups,result)
    d=Diagram([])
    try:
        ns=programs[0]["widths"]
        for label in ("balanced","cover"):
            points=p[label]
            require(type(points) is list and
                    len(points)==result["k"]+(result["repair"] if label=="cover" else 0))
            require(len({tuple(x) for x in points})==len(points))
            rows=[]
            hits=[0]*4
            for point in points:
                require(type(point) is list and len(point)==len(ns))
                xs=[constant(n,numeral(x,n)) for n,x in zip(ns,point,strict=True)]
                parts,_,data=masks(d,programs,xs,view)
                require(sum(parts)==1)
                hits[parts.index(1)]+=1
                rows.append([1,*map(int,point),*(sum(x<<j for j,x in enumerate(t)) for t in data)])
            require(generators(rows,w)[1]==result["volume"])
            if label=="balanced":
                require(hits[3]+min(hits[1],hits[2])==result["balanced"])
            else:
                require(all(bool(h)==bool(g)for h,g in zip(hits,groups,strict=True)))
    finally:
        d.ite.cache_clear()
        del d.ite
    return dict(result=result,stats=stats)


if __name__=="__main__":
    sys.setrecursionlimit(10000)
    for line in sys.stdin:
        try:
            print(json.dumps(audit(json.loads(line)),sort_keys=True),flush=True)
        except Exception:
            print("REJECTED",flush=True)
