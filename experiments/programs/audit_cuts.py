"""Exhaustive checks of the local trace rule on small generated programs.

The expected answers use unsigned Python integers and explicit signed
conversion. No circuit, certificate search, pivot routine or solver is used
for the ground truth. Test *both* directions on every full cut. For partial
cuts and affine folding only soundness is claimed.
"""
from collections import Counter
from itertools import combinations, product
import json
from pathlib import Path
import subprocess

from tools.trace_cut import verify_cut
from tools.verify_trace import equations, substitute


def check(v,context):
    if not v:
        raise ValueError(context)


LEFT = ("add","square","neg","mask","smax","count","widen")
RIGHT = ("return","and","guard","add","sub","lshr","ashr","shl","mul","less","trunc")


def program(n,first,last,exact):
    h = 1<<(n-1)
    step = {
        "add":["add",n,["%a0","1"],[],0],
        "square":["mul",n,["%a0","%a0"],[],0],
        "neg":["xor",n,["%a0",str(2*h-1)],[],0],
        "mask":["and",n,["%a0",str(h-1)],[],0],
        "smax":["smax",n,["%a0","0"],[],0],
        "count":["add",n,["%a1","%a0"],[],0],
        "widen":["zext",n-1,["%a1"],[],n],
    }[first]
    args = ["%a0","%t0"] if first in ("count","widen") else ["%t0","%a1"]
    shift = ["lshr",n,args,["exact"] if exact else [],0]
    ops = [step,shift]
    ret = [n,"%t1"]
    if last!="return":
        op = {
            "and":["and",n,["%t1","1"],[],0],
            "guard":["or",n,["%t1",str(h)],["disjoint"],0],
            "add":["add",n,["%t1","1"],["nuw"],0],
            "sub":["sub",n,["%t1","1"],["nsw"],0],
            "lshr":["lshr",n,["%t1","%a0"],["exact"],0],
            "ashr":["ashr",n,["%t1","%a0"],[],0],
            "shl":["shl",n,["%t1","%a0"],["nsw"],0],
            "mul":["mul",n,["%t1",str(2*h-1)],[],0],
            "less":["cmp_ult",n,["%t1","%a0"],[],1],
            "trunc":["trunc",n,["%t1"],[],n-1]
        }[last]
        ops.append(op)
        ret = [n,"0"] if last=="guard" else [op[4] or n,"%t2"]
    return dict(widths=[n,n-int(first=="widen")],ops=ops,ret=ret)


def truth(n,first,last,exact):
    w,h = 1<<n,1<<(n-1)
    def signed(x):
        return x if x<h else x-w
    for x,y in product(range(w),range(h if first=="widen" else w)):
        a = {"add":x+1,"square":x*x,"neg":w-1-x,"mask":x%h,
             "smax":max(0,signed(x)),"count":x+y,"widen":y}[first]%w
        u,c = (x,a) if first in ("count","widen") else (a,y)
        if c>=n or (exact and u%(1<<c)):
            continue
        s,t = u>>c,(signed(u)>>c)%w

        def tail(z):
            if last=="return":
                return True,z
            if last=="guard":
                return z<h,z|h
            if last=="and":
                return True,z%2
            if last=="add":
                return z+1<w,(z+1)%w
            if last=="sub":
                # At width one the signed literal 1 denotes -1.
                return -h<=signed(z)-signed(1)<h,(z-1)%w
            if last=="lshr":
                return x<n and z%(1<<x)==0,z>>x
            if last=="ashr":
                return x<n,(signed(z)>>x)%w
            if last=="shl":
                num = signed(z)*(1<<x)
                return x<n and -h<=num<h,num%w
            if last=="mul":
                return True,(-z)%w
            if last=="less":
                return True,int(z<x)
            if last=="trunc":
                return True,z%h
            raise ValueError(last)
        live,l = tail(s)
        ok,r = tail(t)
        if live:
            row = [1,x,y,a,s]+([l] if last!="return" else [])
            yield row,t,not ok or (last!="guard" and l!=r)


def columns(n,points):
    m = len(points[0][0])
    size,h = 1<<n,1<<(n-1)
    yield "safe",None,not any(b for _,_,b in points)
    for kind in ("base","extension","pass","fail"):
        values = [r+([v] if kind=="extension" else []) for r,v,b in points
                  if kind not in ("pass","fail") or (kind=="fail")==b]
        dim = m+int(kind=="extension")
        # Full-precision and parity constraints, including a wrong constant.
        options = []
        for i,j in combinations(range(dim),2):
            if kind=="extension" and j!=dim-1:
                continue
            for a in (1,h):
                col = [0]*dim
                col[i],col[j] = a,size-a
                options.append(col)
        options.append([1]+[0]*(dim-1))
        found = Counter()
        for col in reversed(options):
            holds = all(sum(x*y for x,y in zip(r,col,strict=True))%size==0 for r in values)
            if found[holds]<2:
                found[holds]+=1
                yield kind,col,holds
            if min(found[True],found[False])==2:
                break


def plans(m,kind):
    all_steps = list(range(m))
    for mode in (0,1,2,3,5,6,7,8):
        yield [mode,all_steps],True
    # Every proper subset of eligible retained instructions, with
    # a fixed rotation of the orders and split policies.
    for mask in range((1<<m)-1):
        if kind!="base" and not mask&2:
            continue
        steps = [i for i in all_steps if mask>>i&1]
        yield [(mask%4)+(5 if mask&2 else 0),steps],False
    if kind in ("base","extension","safe"):
        yield [4,[]],False


def audit(widths=range(1,6)):
    totals = Counter()
    batches = []
    for n,a,b,f in product(widths,LEFT,RIGHT,(False,True)):
        if n==1 and (a=="widen" or b=="trunc"):
            continue
        p = program(n,a,b,f)
        t = substitute(p,1)
        points = list(truth(n,a,b,f))
        totals["inputs"] += 1<<sum(p["widths"])
        if not points:
            totals["empty"] += 1
            continue
        totals["programs"] += 1
        totals["live"] += len(points)
        tests = []
        for kind,col,want in columns(n,points):
            for plan,full in plans(len(p["ops"]),kind):
                try:
                    verify_cut(p,t,1,n,(kind,col),plan,equations)
                    proved = True
                except ValueError:
                    proved = False
                check((not proved or want) and (not full or proved==want),
                      (n,a,b,f,kind,col,want,plan))
                totals["full" if full else "sufficient"] += 1
                totals["verified" if proved else "open"] += 1
                totals["false"] += int(not want)
                tests.append([kind,col,plan,proved])
        batches.append(json.dumps([n,p,tests],separators=(",",":"))+"\n")
    run = subprocess.run(["node",str(Path(__file__).with_suffix(".mjs"))],
                         input="".join(batches),text=True,capture_output=True,timeout=360)
    check(run.returncode==0,run.stderr[-1400:])
    check(int(run.stdout)==totals["verified"]+totals["open"],"test count")
    return dict(totals)


if __name__=="__main__":
    print(json.dumps(audit(),sort_keys=True))
