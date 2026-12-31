#!/usr/bin/env python3
"""Verify a pair after a shared odd rescaling of a private input.

The only wires whose values change along the input bijection differ by
the same unit factor. Account for them in both projections and all inputs.
"""
import json
import sys

if __package__:
    from .verify_barrel import numeral, require
    from .verify_cofactors import layout, at, audit as inspect
else:
    from verify_barrel import numeral, require
    from verify_cofactors import layout, at, audit as inspect


def scale(p,i,w,unit):
    require(type(i) is int and 0<=i<len(p["widths"]) and p["widths"][i]==w>=2)
    require(0<unit<(1<<w) and unit&1)
    inv=pow(unit,-1,1<<w)
    changed={"%a"+str(i)}
    ops=[]
    for j,(op,n,terms,marks,dest) in enumerate(p["ops"]):
        if changed.intersection(terms):
            require(not marks and not dest and n==w and len(terms)==2)
            if op=="shl":
                require(terms[0] in changed and terms[1] not in changed)
                changed.add("%t"+str(j))
            else:
                require(op=="mul" and (terms[0] in changed)!=(terms[1] in changed))
                pos=int(terms[0] in changed)
                k=numeral(terms[pos],w)
                terms=terms.copy()
                terms[pos]=str((k*inv)%(1<<w))
        ops.append([op,n,terms,marks,dest])
    require(p["ret"][1] not in changed)
    return dict(p,ops=ops)


def audit(msg):
    require(type(msg) is dict and set(msg)=={"left","right","views","proof","factor","input"})
    a,b,c,views=(msg[k] for k in ("left","right","proof","views"))
    ns,w=layout(a,b)
    unit=numeral(msg["factor"],w)
    j=msg["input"]
    left,right=(scale(t,j,w,unit) for t in (a,b))
    require(type(c["points"]) is list and 1<=len(c["points"])<=1024)
    pts=[]
    for x in c["points"]:
        at(a,b,views,x)
        y=x.copy()
        y[j]=str(unit*int(y[j])%(1<<w))
        pts.append(y)
    return inspect(dict(left=left,right=right,views=views,proof=dict(c,points=pts)))


if __name__=="__main__":
    sys.setrecursionlimit(10000)
    for line in sys.stdin:
        try:
            print(json.dumps(audit(json.loads(line)),sort_keys=True),flush=True)
        except Exception:
            print("REJECTED",flush=True)
