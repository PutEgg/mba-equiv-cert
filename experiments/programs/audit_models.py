"""Check both exact counters against integer truth tables, including skipped bits."""
from itertools import product
import json
import subprocess
from pathlib import Path

from .count_models import exact
from .run import dumps
from .typed import check


def instance(n,mode):
    op, flag = mode
    return dict(widths=[n,n,n],ops=[[op,n,["%a0","%a1"],[flag] if flag else [],0],
                                  ["shl",n,["%t0","%a2"],[],0]],ret=[n,"%t1"])


def runs(n,mode):
    op, flag = mode
    size = 1 << n
    for x,c,s in product(range(size), repeat=3):
        signed = x if 2*x < size else x-size
        base = x if op=="lshr" else signed
        if op=="and":
            yield (s<n, ((x&c)<<s)%size)
        else:
            ok = c<n and s<n and (not flag or x%(1<<c)==0)
            yield (ok, ((base>>c)<<s)%size)


def brute(left,right):
    pairs = list(zip(left,right,strict=True))
    return dict(live=sum(v for (v,_),_ in pairs),target=sum(w for _,(w,_) in pairs),
                lost=sum(v and not w for (v,_),(w,_) in pairs),
                gain=sum(w and not v for (v,_),(w,_) in pairs),
                different=sum(v and w and a!=b for (v,a),(w,b) in pairs))


def audit():
    modes = [("lshr",""),("ashr",""),("lshr","exact"),("ashr","exact"),("and","")]
    queries, expected, size = [], [], 0
    for n in range(1,6):
        values = [list(runs(n,m)) for m in modes]
        items = [instance(n,m) for m in modes]
        for i,a in enumerate(items):
            for j,b in enumerate(items):
                order = [[k,t] for t in range(n) for k in (2,0,1)]
                if i%2:
                    order.reverse()
                split = (i+3*j) % (min(6,len(order))+1)
                counts = brute(values[i],values[j])
                size += len(values[i])
                check(exact(a,b,order,split)[0]==counts,"Python model count")
                expected.append(counts)
                queries.append(dumps(dict(left=a,right=b,order=order,split=split))+"\n")
    proc = subprocess.run(["node",str(Path(__file__).with_name("count_models.mjs"))],
                          input="".join(queries),text=True,capture_output=True,timeout=120,check=True)
    for truth, line in zip(expected,proc.stdout.splitlines(),strict=True):
        ans = json.loads(line)
        check(ans["status"]=="counted" and {k:int(v) for k,v in ans["counts"].items()}==truth,
              "JS model count")
    return len(queries),size


if __name__ == "__main__":
    print("paired checks and assignments", *audit())
