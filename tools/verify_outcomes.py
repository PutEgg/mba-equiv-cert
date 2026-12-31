#!/usr/bin/env python3
"""Three outcomes per concrete argument tuple for two lowered, pure CFGs.

A final one-bit marker encodes the concrete domain. The disjunction of
the return-block entry guards distinguishes immediate UB from returning
poison. The statement supplier binds the guards and the return contracts.
"""
import json
import sys

if __package__:
    from .verify_barrel import Diagram,execute,require
    from .verify_profile import census
else:
    from verify_barrel import Diagram,execute,require
    from verify_profile import census


def classes(d,endpoint,xs):
    require(type(endpoint) is dict and set(endpoint)=={"program","returns","noundef"})
    p,reached,nd=endpoint["program"],endpoint["returns"],endpoint["noundef"]
    require(type(reached) is list and 1<=len(reached)<=32 and type(nd) is bool)
    require(p["widths"]==list(map(len,xs)) and all(type(n) is int for n in p["widths"]))
    data=[]
    y,live,ok=execute(d,p,xs,data)
    require(ok==1 and all(not op[3] for op in p["ops"]))
    shift=p["ops"][-1]
    require(shift[0:2]==["lshr",1] and shift[2][0]=="0")
    def wire(key):
        if key in ("0","1"):
            return int(key)
        require(type(key) is str and key[:2] in ("%t","%a"))
        j=int(key[2:])
        wires=xs if key.startswith("%a") else data[:-1]
        require(key[2:]==str(j) and 0<=j<len(wires) and len(wires[j])==1)
        return wires[j][0]
    arrive=d.inv(d.every(d.inv(wire(t)) for t in reached))
    require(not d.both(live,d.inv(arrive)) and d.inv(wire(shift[2][1]))==live)
    safe=live if nd else arrive
    return [d.inv(safe),d.both(safe,d.inv(live)),live],y


def audit(msg):
    require(type(msg) is dict and set(msg)=={"left","right","order","split"})
    order,split=msg["order"],msg["split"]
    ns=msg["left"]["program"]["widths"]
    require(type(ns) is list and 1<=len(ns)<=12 and all(type(n) is int and 0<n<=64 for n in ns))
    require(type(split) is int and 0<=split<=min(6,sum(ns)))
    require(type(order) is list and len(order)==sum(ns) and
            all(type(t) is list and len(t)==2 and all(type(k) is int for k in t) for t in order))
    require(sorted(order)==[[i,j]for i,n in enumerate(ns)for j in range(n)])
    counts=[0]*10
    peak=0
    for fixed in range(1<<split):
        d=Diagram(order)
        try:
            v={tuple(t):(fixed>>i)&1 if i<split else d.intern(i,0,1) for i,t in enumerate(order)}
            xs=[tuple(v[i,k] for k in range(n)) for i,n in enumerate(ns)]
            a,x=classes(d,msg["left"],xs)
            b,y=classes(d,msg["right"],xs)
            require(len(x)==len(y))
            parts=[d.both(r,s) for r in a for s in b]
            concrete=parts.pop()
            equal=d.equal(x,y)
            parts.extend([d.both(concrete,equal),d.both(concrete,d.inv(equal))])
            for j,g in enumerate(parts):
                counts[j]+=census(d,g,split)
            peak=max(peak,len(d.nodes))
        finally:
            d.ite.cache_clear()
            del d.ite
    require(sum(counts)==1<<sum(ns))
    return dict(counts=list(map(str,counts)),nodes=peak)


if __name__=="__main__":
    sys.setrecursionlimit(10000)
    for line in sys.stdin:
        try:
            print(json.dumps(audit(json.loads(line))),flush=True)
        except Exception:
            print("REJECTED",flush=True)
