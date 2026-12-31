#!/usr/bin/env python3
"""Check a pair of products before cutting their value out of the diagram.

For transfer, affine products can be put back as linear combinations of
earlier trace coordinates. This is a linear projection only at full width.
"""
import json
import sys

if __package__:
    from .verify_barrel import require, verify as universal
    from .verify_congruence import inspect
else:
    from verify_barrel import require, verify as universal
    from verify_congruence import inspect


def replace(a, b, i, j, order, point):
    # Inspect both original DAGs first, before introducing any new name.
    _, x, y = inspect(a,b,point)
    d = len(a["widths"])
    require(d < 12 and type(order) is list)
    for p,k in ((a,i),(b,j)):
        require(type(k) is int and 0 <= k < len(p["ops"]))
        op,n,_,fs,t = p["ops"][k]
        require(op=="mul" and not fs and not t)
    require(a["ops"][i][1]==n)
    if x[i] != y[j]:
        # A source-defined execution reaches the end of the first prefix.
        # Prove target prefix validity and congruence of both factors,
        # allowing the two factors to occur in the opposite order.
        plan = dict(order=[v for v in order if v[0]!=d], split=0, guarded=True)
        def prefix(p, k, arg):
            return dict(widths=p["widths"],ops=p["ops"][:k],ret=[n,p["ops"][k][2][arg]])
        def equivalent(s, t):
            return universal(prefix(a,i,s),prefix(b,j,t),plan)
        require(any(equivalent(0,h) and equivalent(1,1-h) for h in (0,1)))

    def free(p, k):
        ops = p["ops"].copy()
        ops[k] = ["or",n,["%a"+str(d),"0"],[],0]
        return dict(p,widths=p["widths"]+[n],ops=ops)
    return free(a,i),free(b,j)


def restore(row, p, k, base, w):
    _,n,args,_,_ = p["ops"][k]
    if n!=w or all(t.startswith("%") for t in args):
        return
    def value(t):
        if t.startswith("%t"):
            return row[base+int(t[2:])]
        if t.startswith("%a"):
            return row[1+int(t[2:])]
        return int(t)
    row[base+k] = (value(args[0])*value(args[1])) % (1<<w)


def verify(left, right, proof):
    try:
        require(type(proof) is dict and set(proof)=={"point","cut","order","split"})
        i,j = proof["cut"]
        require(type(proof["cut"]) is list)
        a,b = replace(left,right,i,j,proof["order"],proof["point"])
        return universal(a,b,dict(order=proof["order"],split=proof["split"],guarded=True))
    except Exception:
        return False


if __name__=="__main__":
    sys.setrecursionlimit(10000)
    for line in sys.stdin:
        try:
            item = json.loads(line)
            ok = type(item) is dict and set(item)=={"left","right","proof"} and verify(**item)
        except Exception:
            ok = False
        print("VERIFIED" if ok else "REJECTED",flush=True)
