#!/usr/bin/env python3
"""A congruence proof for the data with a separate exact domain check.

Keep every ordinary count, including unused results. Once equality on
the common legal domain is established algebraically, the diagram needs
only the instructions computing those counts. No user-supplied liveness.
"""
import json
import sys

if __package__:
    from .verify_barrel import SHIFT, require, verify as replay
    from .verify_congruence import genuine, normalize
else:
    from verify_barrel import SHIFT, require, verify as replay
    from verify_congruence import genuine, normalize


def canonical(p):
    # A fixed syntactic orientation suffices. Missed matches are harmless.
    ops = [[k,n,sorted(xs) if k=="mul" else xs,f,m] for k,n,xs,f,m in p["ops"]]
    return dict(p,ops=ops)


def cone(p):
    need = set()
    ops = p["ops"].copy()
    for i in reversed(range(len(ops))):
        k,n,xs,f,m = ops[i]
        require(not f)
        if "%t"+str(i) in need:
            need.update(xs)
        elif k in SHIFT:
            need.add(xs[1])
            ops[i] = ["lshr",n,["0",xs[1]],[],0]
        else:
            ops[i] = ["or",m or n,["0","0"],[],0]
    return dict(widths=p["widths"],ops=ops,ret=[1,"0"])


def same(a,b,point):
    genuine(a,point)
    genuine(b,point)
    require(a["widths"]==b["widths"] and a["ret"][0]==b["ret"][0])
    symbols = {}
    x = normalize(canonical(a),symbols)[-1]
    y = normalize(canonical(b),symbols)[-1]
    return x==y


def verify(left,right,proof):
    try:
        require(type(proof) is dict and set(proof)=={"point","order","split"})
        require(same(left,right,proof["point"]))
        p = dict(order=proof["order"],split=proof["split"])
        return replay(cone(left),cone(right),p)
    except Exception:
        return False


if __name__=="__main__":
    sys.setrecursionlimit(10000)
    for line in sys.stdin:
        try:
            t = json.loads(line)
            ok = type(t) is dict and set(t)=={"left","right","proof"} and verify(**t)
        except Exception:
            ok = False
        print("VERIFIED" if ok else "REJECTED",flush=True)
