#!/usr/bin/env python3
"""Spanning by one input per nonconstant residual of a vector diagram.

Both domains and returns must agree. An observation is a tuple of block
reachability, word width, operand, operand validity. All four come from
the statement, never from an untrusted proposal about that statement.
"""
import json
import sys

if __package__:
    from .verify_barrel import Diagram, bits, check_inputs, constant, execute, numeral, require
    from .verify_diagram_set import generators
    from .verify_transfer import double, pick, volume
else:
    from verify_barrel import Diagram, bits, check_inputs, constant, execute, numeral, require
    from verify_diagram_set import generators
    from verify_transfer import double, pick, volume


def words(d,p,xs,view):
    values=[]
    answer,domain,flags=execute(d,p,xs,values,max_ops=512)
    if view=="all":
        return answer,d.both(domain,flags),values
    require(type(view) is list and len(view)<=256)

    def get(name,n):
        require(type(name) is str)
        for prefix,items in (("%a",xs),("%t",values)):
            if name.startswith(prefix):
                j=int(name[2:])
                require(name==prefix+str(j) and 0<=j<len(items) and len(items[j])==n)
                return items[j]
        return constant(n,numeral(name,n))

    data=[answer]
    for entry in view:
        require(type(entry) is list and len(entry)==4)
        here,n,s,valid=entry
        active=d.both(get(here,1)[0],get(valid,1)[0])
        require(bits(n))
        data.extend(((active,),tuple(d.both(active,t) for t in get(s,n))))
    return answer,d.both(domain,flags),data


def joint(d,a,b,xs,views):
    require(type(views) is list and len(views)==2)
    v,g,left=words(d,a,xs,views[0])
    u,h,right=words(d,b,xs,views[1])
    require(len(u)==len(v) and g==h and not d.both(g,d.inv(d.equal(v,u))))
    return g,[(g,),*xs,*left,*right],1+len(xs)+len(left),v


def representatives(d,roots):
    """An absent slot is constant, so its value has zero suffix difference."""
    key=tuple(enumerate(sorted(set(roots)-{0,1})))
    todo=[(key,0)]
    visited=set()
    size=0
    points=[0]
    while todo:
        state,prefix=todo.pop()
        if not state or state in visited:
            continue
        visited.add(state)
        size+=len(state)
        require(len(visited)<=50000 and size<=2000000)
        level=min(d.nodes[t][0]for _,t in state)
        points.append(prefix | (1<<level))
        for v in (1,0):
            child=[]
            for pos,t in state:
                j,lo,hi=d.nodes[t]
                nxt=(hi if v else lo) if j==level else t
                if nxt>1:
                    child.append((pos,nxt))
            todo.append((tuple(child),prefix|(v<<level)))
    return points


def unfold(d,words):
    """Evaluate all roots in parallel, including the intercept."""
    roots={x for field in words for x in field}
    points=representatives(d,roots)
    columns={}
    memo={0:0,1:(1<<len(points))-1}

    def expand(x):
        if x not in memo:
            i,low,high=d.nodes[x]
            if i not in columns:
                columns[i]=sum(((p>>i)&1)<<j for j,p in enumerate(points))
            a,b=expand(low),expand(high)
            memo[x]=a ^ ((a^b)&columns[i])
        return memo[x]

    vectors={x:expand(x) for x in roots}
    require(len(memo)*len(points)<=400_000_000)
    # Each distinct bit function is extracted once per assignment.
    ones=words[0][0]
    slots=[]
    for word in words:
        base=sum(1<<b for b,x in enumerate(word) if x==1)
        slots.append((base,[(x,1<<b) for b,x in enumerate(word) if x>1]))
    rows=[]
    for j in range(len(points)):
        if not (vectors[ones]>>j)&1:
            continue
        digits={x:(v>>j)&1 for x,v in vectors.items()}
        rows.append([base+sum(b for x,b in col if digits[x]) if col else base for base,col in slots])
    return rows,len(points)


def layout(a,b):
    ns=check_inputs(a,b)
    w=max([*ns,*(max(t[1],t[4]) for p in (a,b) for t in p["ops"])])
    return ns,bits(w)


def cells(d,g,bits,limit=128):
    """Disjoint nonempty fibers of a supplied word, including its zero value."""
    need=[g]
    for x in bits:
        layer=[]
        for u in need:
            high=d.both(u,x)
            if high!=u:
                layer.append(d.both(u,d.inv(x)))
            if high:
                layer.append(high)
        require(len(layer)<=limit)
        need=layer
    return need


def retract(d,g,columns):
    """Map all inputs onto g, fixing legal ones. Force an edge only if needed.

    Each original bit function is pulled back by the *same* map, even when
    different functions skip different tests. In particular input columns
    give the actual admitted point, which can differ from the probe.
    """
    memo={}

    def fix(t,v):
        if t<2 or v==1:
            return t
        if (t,v) in memo:
            return memo[t,v]
        i=min(d.nodes[t][0],d.nodes[v][0])
        a,b=d.nodes[t][1:] if d.nodes[t][0]==i else (t,t)
        lo,hi=d.nodes[v][1:] if d.nodes[v][0]==i else (v,v)
        if not lo:
            x=fix(b,hi)
        elif not hi:
            x=fix(a,lo)
        else:
            x=d.intern(i,fix(a,lo),fix(b,hi))
        memo[t,v]=x
        require(len(memo)<=2_000_000)
        return x

    require(g)
    return [tuple(fix(t,g) for t in col) for col in columns]


def regions(a,b,views,order,split,by_return,fiber=-1):
    ns,w=layout(a,b)
    require(type(order) is list and len(order)==sum(ns))
    require(all(type(v) is list and len(v)==2 and all(type(x) is int for x in v) for v in order))
    require(sorted(order)==[[i,j] for i,n in enumerate(ns) for j in range(n)])
    require(type(split) is int and 0<=split<=min(6,len(order)))
    require(type(by_return) is bool)
    groups=[[],[]] if by_return else [[]]
    stats=dict(nodes=0,probes=0,live=0,cells=0)
    for fixed in range(1<<split):
        d=Diagram(order)
        vars_={tuple(t):(fixed>>i)&1 if i<split else d.intern(i,0,1) for i,t in enumerate(order)}
        xs=[tuple(vars_[i,j] for j in range(n)) for i,n in enumerate(ns)]
        live,columns,stop,answer=joint(d,a,b,xs,views)
        require(type(fiber) is int and -2<=fiber<stop-1-len(ns))
        selector=columns[1+len(ns)+fiber] if fiber>=0 else ()
        guards=[live]
        if by_return:
            require(len(answer)==1)
            guards=[d.both(live,d.inv(answer[0])),d.both(live,answer[0])]
        for rows,g in zip(groups,guards,strict=True):
            if not g:
                continue
            for part in cells(d,g,selector):
                stats["cells"]+=1
                guarded=(retract(d,part,columns) if fiber!=-1 else
                         [tuple(d.both(part,x) for x in col) for col in columns])
                data,count=unfold(d,guarded)
                selected,_=generators(data,w)
                rows.extend(data[j] for j in selected)
                stats["probes"]+=count
                stats["live"]+=len(data)
        stats["nodes"]=max(stats["nodes"],len(d.nodes))
        d.ite.cache_clear()
        del d.ite
    require(any(groups))
    return groups,stop,w,stats


def basis(a,b,views,order):
    groups,stop,w,stats=regions(a,b,views,order,0,False)
    rows=groups[0]
    return rows,stop,w,volume(rows,w),stats

def at(a,b,views,pt):
    ns,_=layout(a,b)
    require(type(pt) is list and len(pt)==len(ns))
    xs=[constant(n,numeral(v,n)) for v,n in zip(pt,ns,strict=True)]
    d=Diagram([])
    try:
        live,columns,stop,_=joint(d,a,b,xs,views)
        require(live==1)
        return [sum(x<<j for j,x in enumerate(t)) for t in columns],stop
    finally:
        d.ite.cache_clear()
        del d.ite


def audit(item):
    require(type(item) is dict and set(item)=={"left","right","views","proof"})
    a,b,views,c=item["left"],item["right"],item["views"],item["proof"]
    require(type(c) is dict and set(c)=={"order","split","cut","points","source","target","joint","shared","fiber"})
    pts=c["points"]
    require(type(pts) is list and 1<=len(pts)<=1024)
    require(len(set(map(tuple,pts)))==len(pts) and len(c["shared"])>0)
    rows=[]
    for pt in pts:
        row,stop=at(a,b,views,pt)
        rows.append(row)
    ns,w=layout(a,b)
    d=1+len(ns)
    left=[r[:stop] for r in rows]
    right=[r[:d]+r[stop:] for r in rows]

    def covers(data,key):
        kept=pick(data,c[key])
        log=volume(data,w)
        require(volume(kept,w)==log and log-volume(double(kept),w)==len(kept))
        return len(kept),log

    k,log=covers(rows,"joint")
    x,u=covers(left,"source")
    y,v=covers(right,"target")
    extra_y=v-volume(double(right)+pick(right,c["source"]),w)
    extra_x=u-volume(double(left)+pick(left,c["target"]),w)
    shared=c["shared"]
    require(volume(pick(left,shared),w)==u and volume(pick(right,shared),w)==v)
    require(max(x,y)<=len(shared)<=min(k,x+extra_y,y+extra_x))
    cut=c["cut"]
    require(type(cut) is list and len(cut) in (1,2) and all(type(i) is int and i in (0,1) for i in cut))
    groups,bound,_,stats=regions(a,b,views,c["order"],c["split"],len(cut)==2,c["fiber"])
    require(bound==stop and volume(sum(groups,[]),w)==log)
    lo,hi=[],[]
    for side,group in zip(cut,groups,strict=True):
        if side:
            hi.extend(r[:d]+r[stop:] for r in group)
        else:
            lo.extend(r[:stop] for r in group)
    rx=volume(double(left)+lo,w)-volume(double(left),w)
    ry=volume(double(right)+hi,w)-volume(double(right),w)
    lower=max(x,y,x+y-rx-ry)
    require(lower<=len(shared))
    report=dict(w=w,source=x,target=y,joint=k,lower=lower,shared=len(shared),
                add_target=extra_y,add_source=extra_x,volume=log,left=u,right=v)
    return dict(result=report,stats=stats)


if __name__=="__main__":
    sys.setrecursionlimit(10000)
    for line in sys.stdin:
        try:
            print(json.dumps(audit(json.loads(line)),sort_keys=True),flush=True)
        except Exception:
            print("REJECTED",flush=True)
