#!/usr/bin/env python3
"""Exact exposure from a relaxation, with matching original input witnesses.

No containment assumption is taken from the producer. Materialize the
relaxed statement from the two original DAGs and a cut index. Endpoints
must span the full projected module. Extra-column ranks are sandwiched
between actual samples and the overapproximation.
"""
import json
import sys

if __package__:
    from .verify_barrel import check_inputs, require
    from .verify_diagram_set import widths
    from .verify_exposure import concrete, metrics, size, table
else:
    from verify_barrel import check_inputs, require
    from verify_diagram_set import widths
    from verify_exposure import concrete, metrics, size, table


def correction(p,q,i,u,changed,literal):
    """The target product is the source product plus K*(target-source)."""
    ops=q["ops"][:i]
    n=p["ops"][i][1]
    a=p["ops"][changed]
    require(a[1]==n and not a[3])
    # Insert four instructions and put the corrected product at i+4.
    prefix=u, a, ["sub",n,["%t"+str(changed),"%t"+str(i+1)],[],0], [
        "mul",n,["%t"+str(i+2),literal],[],0], ["add",n,["%t"+str(i),"%t"+str(i+3)],[],0]
    ops.extend(prefix)

    def shift(x):
        if x.startswith("%t") and int(x[2:])>=i:
            return "%t"+str(int(x[2:])+4)
        return x

    for code,bits,args,fs,d in q["ops"][i+1:]:
        ops.append([code,bits,list(map(shift,args)),fs,d])
    return dict(q,ops=ops,ret=[q["ret"][0],shift(q["ret"][1])])


def relax(p,q,cut):
    ns=check_inputs(p,q)
    w=max(widths(p)[1],widths(q)[1])
    require(type(cut) is list and len(cut)==2 and all(type(v) is int for v in cut))
    i,j=cut
    require(0<=i<min(len(p["ops"]),len(q["ops"])) and p["ops"][i]==q["ops"][i])
    op,n,args,flags,d=p["ops"][i]
    require(not flags and not d)
    changes=[k for k in range(i) if p["ops"][k]!=q["ops"][k]]

    def put(t,u):
        return dict(t,ops=t["ops"][:i]+[u]+t["ops"][i+1:])

    if op in ("add","sub"):
        # Change variables using a private argument with coefficient +/-1.
        require(not changes and n==w and j in (0,1))
        v=args[j]
        require(v in {"%a"+str(k) for k in range(len(ns))})
        for r in (p,q):
            require(r["ret"][1]!=v and sum(z[2].count(v) for z in r["ops"])==1)
        u=["or",n,[v,"0"],[],0]
        return put(p,u),put(q,u)
    require(op=="mul" and j==-1 and len(ns)<12)
    u=["or",n,["%a"+str(len(ns)),"0"],[],0]
    a,b=put(p,u),put(q,u)
    if changes:
        h,=changes
        before,after=p["ops"][h],q["ops"][h]
        require(before[0]=="lshr" and after==["ashr",*before[1:]])
        x=before[2][0]
        if x.startswith("%") or int(x)>=(1<<(before[1]-1)):
            idx=args.index("%t"+str(h))
            literal=args[1-idx]
            require(literal.isdecimal())
            b=correction(p,q,i,u,h,literal)
        # With a literal clear sign bit, both shifts and flags agree.
    return dict(a,widths=ns+[n]),dict(b,widths=ns+[n])


def restore(row,p,cut,keep,w):
    """Apply a linear map to a row of all relaxed signals."""
    i,j=cut
    op,n,args,_,_=p["ops"][i]
    end=1+len(p["widths"])
    terms=row[end+int(j==-1):]
    x=row[:end]

    def lookup(t):
        if t.startswith("%a"):
            return x[1+int(t[2:])]
        if t.startswith("%t"):
            return terms[int(t[2:])]
        return int(t)

    if j!=-1:
        other=lookup(args[1-j])
        v=terms[i]
        actual=v-other if op=="add" else (v+other if j==0 else other-v)
        x[1+int(args[j][2:])]=actual%(1<<w)
    elif n==w and any(t.isdecimal() for t in args):
        terms[i]=(lookup(args[0])*lookup(args[1]))%(1<<w)
    return x+[terms[t] for t in keep]


def upper(p,q,c,cut,order,split):
    require(type(c) is list and c==sorted(set(c)) and
            all(type(i) is int and 0<=i<len(p["ops"]) for i in c))
    a,b=relax(p,q,cut)
    rows,k,w=table(a,b,list(range(len(a["ops"]))),order,split)
    result=[]
    for r in rows:
        source=restore(r[:k],p,cut,c,w)
        result.append(source+[r[k]]+[r[k+1]*v for v in source])
    return result,len(source),w


def audit(item):
    require(type(item) is dict and set(item)=={"left","right","columns","proof"})
    p,q,c,z=item["left"],item["right"],item["columns"],item["proof"]
    require(type(z) is dict and set(z)=={"cut","order","split","low","high","extra"})
    require(type(z["low"]) is type(z["high"]) is list and len(z["low"])==len(z["high"]))
    # Validate untransformed programs and forbid e.g. unbound auxiliary names.
    concrete(p,q,c,z["low"][0])
    rows,k,w=upper(p,q,c,z["cut"],z["order"],z["split"])
    report=metrics(rows,k,w)
    pool=[]
    for tag in ("low","high"):
        pts=z[tag]
        require(type(pts) is list and len(pts)==report["k"] and len(set(map(tuple,pts)))==len(pts))
        actual=[concrete(p,q,c,v) for v in pts]
        require(size([r[:k] for r in actual],w)==report["volume"])
        require(sum(r[k+1] for r in actual)==report[tag])
        pool.extend(actual)
    require(type(z["extra"]) is list and len(z["extra"])<=2)
    pool.extend(concrete(p,q,c,v) for v in z["extra"])
    require(metrics(pool,k,w)==report)
    return report


if __name__=="__main__":
    sys.setrecursionlimit(10000)
    for line in sys.stdin:
        try:
            print(json.dumps(audit(json.loads(line)),sort_keys=True),flush=True)
        except Exception:
            print("REJECTED",flush=True)
