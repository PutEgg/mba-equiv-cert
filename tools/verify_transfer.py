#!/usr/bin/env python3
"""A joint minimum, two projected minima and a common suite on shared inputs.

The two programs are supplied separately, as in verify_barrel. We make no
equivalence assumption. Every quantity is on the intersection of domains.
"""
import json
import sys

if __package__:
    from .verify_factor import replace, restore
    from .verify_barrel import check_inputs, require
    from .verify_diagram_set import at, generators, partition, widths
else:
    from verify_factor import replace, restore
    from verify_barrel import check_inputs, require
    from verify_diagram_set import at, generators, partition, widths


def joint(a,b):
    # Both original programs must also be checked separately. In particular
    # no invalid reference in b can gain a definition by this renaming.
    ns=check_inputs(a,b)
    w=max(widths(a)[1],widths(b)[1])
    ops=list(a["ops"])
    rename={}
    for j,(op,n,args,flags,dest) in enumerate(b["ops"]):
        terms=[rename.get(t,t) for t in args]
        rename["%t"+str(j)]="%t"+str(len(ops))
        ops.append([op,n,terms,flags,dest])
    return dict(widths=ns,ops=ops,ret=a["ret"]),w


def transform(a,b,mode):
    require(type(mode) is list)
    w=max(widths(a)[1],widths(b)[1])
    if not mode:
        return a,b,None
    require(len(mode)==3 and type(mode[1]) is int)
    name,arg,param=mode
    if name=="count":
        if __package__:
            from .verify_trace import partition_bound
        else:
            from verify_trace import partition_bound
        return a,b,partition_bound(a,[arg,param])
    if name=="unit":
        require(0<=arg<len(a["widths"]) and a["widths"][arg]==w)
        require(type(param) is str and param.isdecimal() and len(param)<=20)
        factor=int(param)
        require(str(factor)==param and 0<factor<1<<w and factor&1)
        inv=pow(factor,-1,1<<w)
        def replace(p):
            ops=[]
            x="%a"+str(arg)
            for op,n,args,marks,dest in p["ops"]:
                if x in args:
                    require(op=="mul" and n==w and not marks and not dest and args.count(x)==1)
                    k=args[1-args.index(x)]
                    require(k.isdecimal())
                    args=[x,str((int(k)*inv)%(1<<w))]
                ops.append([op,n,args,marks,dest])
            return dict(p,ops=ops)
        return replace(a),replace(b),None
    require(name=="product" and type(param) is int and len(a["widths"])<12)
    def cut(p,i):
        require(0<=i<len(p["ops"]))
        op,n,args,marks,dest=p["ops"][i]
        require(op=="mul" and not marks and not dest)
        def key(s):
            if s.startswith("%a"):
                return (s,n)
            require(s.startswith("%t"))
            j=int(s[2:])
            require(0<=j<i)
            code,m,terms,fs,res=p["ops"][j]
            require(code=="zext" and terms[0].startswith("%a") and not fs and res==n)
            return (terms[0],m)
        match=sorted(key(s) for s in args)
        ops=list(p["ops"])
        ops[i]=["or",n,["%a"+str(len(p["widths"])),"0"],[],0]
        return (n,match),dict(p,widths=p["widths"]+[n],ops=ops)
    s,l=cut(a,arg)
    t,r=cut(b,param)
    require(s==t)
    return l,r,None


def cells(a,b,order,split,mode,point=None):
    if type(mode) is list and mode and mode[0]=="factor":
        require(len(mode)==3 and point is not None)
        left,right=replace(a,b,mode[1],mode[2],order,point)
        bound=None
    else:
        left,right,bound=transform(a,b,mode)
    program,w=joint(left,right)
    ns=program["widths"]
    require(type(split) is int and 0<=split<=min(6,sum(ns)))
    require(type(order) is list)
    if bound is None:
        require(len(order)==sum(ns))
        require(all(type(t) is list and len(t)==2 and all(type(v) is int for v in t) for t in order))
        require(sorted(order)==[[i,j] for i,n in enumerate(ns) for j in range(n)])
    else:
        require(not order and split==bound[1])
        if __package__:
            from .verify_trace import grouped
        else:
            from verify_trace import grouped
    groups=[]
    for fixed in range(1<<split):
        use=order
        if bound is not None:
            arg,k=bound
            use=[(arg,j) for j in range(ns[arg])]+grouped(ns,arg,fixed)
        _,rows,_=partition(program,use,split,fixed,bound,w)
        if mode and mode[0]=="unit":
            scale=pow(int(mode[2]),-1,1<<w)
            for row in rows:
                row[1+mode[1]]=row[1+mode[1]]*scale%(1<<w)
        if mode and mode[0] in ("product","factor"):
            # Project away only the auxiliary input. Keep its copies in
            # the two operation lists. The actual rows form a submodule.
            for row in rows:
                row.pop(len(ns))
                if mode[0]=="factor":
                    restore(row,a,mode[1],len(ns),w)
                    restore(row,b,mode[2],len(ns)+len(a["ops"]),w)
        groups.append(rows)
    return w,groups


def project(a,rows):
    d=1+len(a["widths"])
    first=d+len(a["ops"])
    return [r[:first] for r in rows],[r[:d]+r[first:] for r in rows]


def volume(rows,w):
    return generators(rows,w)[1]


def double(rows):
    return [[2*x for x in r] for r in rows]


def dimension(rows,w):
    return volume(rows,w)-volume(double(rows),w)


def pick(data,indices):
    require(type(indices) is list and all(type(i) is int and 0<=i<len(data) for i in indices))
    require(len(indices)==len(set(indices)))
    return [data[i] for i in indices]


def observed(p,rows,columns):
    """Keep the intercept, arguments and the named operation results."""
    if columns is None:
        return rows
    d=1+len(p["widths"])
    require(type(columns) is list and all(type(i) is int and 0<=i<len(p["ops"]) for i in columns))
    require(columns==sorted(set(columns)))
    return [r[:d]+[r[d+i] for i in columns] for r in rows]


def view_cells(a,b,groups,columns):
    if columns is None:
        return groups
    d=1+len(a["widths"])
    ans=[]
    for g in groups:
        u,v=project(a,g)
        x,y=observed(a,u,columns[0]),observed(b,v,columns[1])
        ans.append([p+q[d:] for p,q in zip(x,y,strict=True)])
    return ans


def audit(a,b,c,columns=None):
    require(type(c) is dict and set(c)=={"mode","order","split","points","joint","source","target","shared","cut"})
    pts=c["points"]
    require(type(pts) is list and 1<=len(pts)<=384)
    require(type(c["shared"]) is list and c["shared"])
    # Validate both programs in isolation, including all return operands.
    x=[at(a,p) for p in pts]
    y=[at(b,p) for p in pts]
    require(len({tuple(p) for p in pts})==len(pts))
    w=max(widths(a)[1],widths(b)[1])
    d=1+len(a["widths"])
    if columns is not None:
        require(type(columns) is list and len(columns)==2)
        x,y=observed(a,x,columns[0]),observed(b,y,columns[1])
    combined=[u+v[d:] for u,v in zip(x,y,strict=True)]
    total=volume(combined,w)
    k=dimension(combined,w)
    require(len(c["joint"])==k and volume(pick(combined,c["joint"]),w)==total)
    actual_w,groups=cells(a,b,c["order"],c["split"],c["mode"],pts[0])
    groups=view_cells(a,b,groups,columns)
    require(w==actual_w and volume(sum(groups,[]),w)==total)
    # All joint rows are concrete. The caller may include extra rows for
    # the independent projections and the shared suite.
    source,target,both=(c[t] for t in ("source","target","shared"))
    r,s=dimension(x,w),dimension(y,w)
    vx,vy=volume(x,w),volume(y,w)
    require(0<max(r,s)<=k<=r+s)
    require(len(source)==r and volume(pick(x,source),w)==vx)
    require(len(target)==s and volume(pick(y,target),w)==vy)
    require(volume(pick(x,both),w)==vx and volume(pick(y,both),w)==vy)
    need_y=vy-volume(double(y)+pick(y,source),w)
    need_x=vx-volume(double(x)+pick(x,target),w)
    # A partition gives a lower bound on the size of any shared suite.
    # The projected generators of each cell span the whole cell, so no
    # classification of unobserved inputs is assumed.
    cut=c["cut"]
    require(type(cut) is list and len(cut)==len(groups) and
            all(type(v) is int and v in (0,1) for v in cut))
    parts=[[],[]]
    left=len(x[0])
    for v,g in zip(cut,groups,strict=True):
        parts[v].extend((row[:d]+row[left:] if v else row[:left]) for row in g)
    rho=volume(double(x)+parts[0],w)-volume(double(x),w)
    rho+=volume(double(y)+parts[1],w)-volume(double(y),w)
    lower=max(r,s,r+s-rho)
    require(lower<=len(both)<=min(k,r+need_y,s+need_x))
    return dict(w=w,source=r,target=s,joint=k,lower=lower,shared=len(both),
                add_target=need_y,add_source=need_x,volume=total,left=vx,right=vy)


if __name__=="__main__":
    sys.setrecursionlimit(10000)
    for line in sys.stdin:
        try:
            q=json.loads(line)
            require(type(q) is dict and set(q)=={"left","right","proof"})
            print(json.dumps(audit(q["left"],q["right"],q["proof"]),sort_keys=True),flush=True)
        except Exception:
            print("REJECTED",flush=True)
