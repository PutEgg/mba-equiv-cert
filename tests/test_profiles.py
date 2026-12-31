"""Finite checks of the overlap profile and the worst-case monitoring price."""
from copy import deepcopy
from itertools import combinations, product
import json
from pathlib import Path
from random import Random
import subprocess
import sys

from experiments.programs.profile_proof import propose
from tools.verify_diagram_set import generators
from tools.verify_profile import measure, quotas

TOOLS=Path(__file__).parents[1]/"tools"


def profiles(bag,w):
    rows=[(c,x)for c,g in enumerate(bag) for x in g]
    r=measure(bag,w,[*map(len,bag),0])
    k=r["k"]
    observed=set()
    for choice in combinations(rows,k):
        if generators([t for _,t in choice],w)[1]==r["volume"]:
            observed.add(tuple(sum(a==b for b,_ in choice) for a in range(4)))
    expected={(k-a-b+j,a-j,b-j,j) for a,b,lo,hi in quotas(k,r["ranks"]) for j in range(lo,hi+1)}
    assert observed==expected
    assert len(observed)==r["patterns"]
    assert r["repair"]==min(sum(bool(g) and not v for g,v in zip(bag,x)) for x in observed)
    return r


def direct(n):
    bag=[[]for _ in range(4)]
    for x,c in product(range(1<<n),range(n)):
        hit=(c>0 and x>=1<<(n-1))+2*bool(x%(1<<c))
        bag[hit].append([1,x,c,x>>c])
    return bag


def test_raw_profiles():
    for n in range(1,9):
        g=direct(n)
        r=profiles(g,n) if n<=3 else measure(g,n,[*map(len,g),0])
        if n==1:
            assert (r["k"],r["pairs"])==(2,1)
        elif n==2:
            assert r["pairs"]==6 and r["universal"]==2
        else:
            assert (r["k"],r["patterns"],r["pairs"],r["balanced"])==(4,34,24,4)
            assert r["ranks"]==[0,4,3]+[4]*13
            assert r["repair"]==0 and r["universal"]==3 and r["extra"]==[1,1,1,2,3]


def restricted():
    # The order within a class is immaterial.
    dom={(4,0),(0,1),(0,0),(4,2),(1,2),(2,2),(7,1)}
    return [[row for row in g if tuple(row[1:3]) in dom]for g in direct(3)]


def test_actual_shift_restriction():
    g=restricted()
    r=profiles(g,3)
    assert r["k"]==4 and r["repair"]==0
    assert (r["universal"],r["top"],r["extra"][-1])==(1,2,3)
    # Appending only the signedness-only indicator forces all four classes.
    rows=[(j,x+[int(j==1)])for j,z in enumerate(g)for x in z]
    optimum,total=generators([x for _,x in rows],3)
    assert len(optimum)==5
    bases=[c for c in combinations(rows,5) if generators([x for _,x in c],3)[1]==total]
    assert len(bases)==3
    assert all({i for i,_ in c}==set(range(4))for c in bases)


def brute_price(g,w,k):
    masks=[range(1,1<<len(v)) if v else [0] for v in g]
    prices=[]
    for selection in product(*masks):
        data=[]
        for j,v in enumerate(g):
            for t,x in enumerate(v):
                values=[(1<<(w-1))*int(i==j and (selection[j]>>t)&1) for i in range(4)]
                data.append(x+values)
        prices.append(len(generators(data,w)[0])-k)
    return min(prices)


def all_binary_extensions(bag):
    # Enumerate *every* extra binary column, unrestricted by its support,
    # then extend the entire attainable column space at each step.
    order=[(c,x)for c,g in enumerate(bag)for x in g]
    def closure(space,v):
        return space|frozenset(x^v for x in space)
    first=frozenset([0])
    for col in zip(*(x for _,x in order)):
        first=closure(first,sum(b<<j for j,b in enumerate(col)))
    support=[sum(1<<j for j,(k,_) in enumerate(order)if k==i) for i in range(4) if bag[i]]
    frontier={first}
    for cost in range(4):
        for space in frontier:
            if all(any(v and not v&~mask for v in space)for mask in support):
                return cost
        frontier={closure(space,x)for space in frontier for x in range(1,1<<len(order))
                  if x not in space}
    raise AssertionError("no marking scheme")


def test_small_monitors():
    rng=Random(79)
    cases=[(3,restricted())]
    for j in range(180):
        w=1+j%4
        n=4+j%5
        cols=rng.randint(1,5)
        bag=[[]for _ in range(4)]
        for i in range(n):
            c=i if i<4 and j%3 else rng.randrange(4)
            bag[c].append([1]+[rng.randrange(1<<w)for _ in range(cols)])
        cases.append((w,bag))
    # An example for which counting missed classes alone is insufficient.
    cases.append((1,[[[1,0,0,0,1]],[[1,0,0,1,0],[1,0,1,1,0],[1,0,0,0,0],[1,1,1,1,0]],
                     [[1,1,1,1,1],[1,0,1,1,1],[1,0,0,0,1]],[[1,0,1,0,0],[1,0,0,1,1],[1,1,1,1,0]]]))
    tests=[]
    for w,bag in cases:
        r=profiles(bag,w)
        assert r["universal"]==brute_price(bag,w,r["k"])
        if w==1 and sum(map(len,bag))<=6:
            assert r["universal"]==all_binary_extensions(bag)
        tests.append([bag,r])
    assert r["universal"]>r["lower"]
    script="""import {charge} from './monitor.mjs';
import fs from 'node:fs';
for(const [bag,t] of JSON.parse(fs.readFileSync(0,'utf8'))){
 const xs=bag.map(g=>g.map(r=>r.map(BigInt)));
 console.log(JSON.stringify(charge(xs,t.k,t.w,t.ranks,t.extra[4])));
}"""
    out=subprocess.run(["node","--input-type=module","-e",script],cwd=TOOLS,
                       input=json.dumps(tests).encode(),capture_output=True,check=True,timeout=45)
    for (_,r),test in zip(tests,map(json.loads,out.stdout.splitlines()),strict=True):
        assert all(r[k]==test[k] for k in ("lower","universal","top"))


def examples(n,style):
    apps=[]
    for exact,sign in product((False,True),repeat=2):
        xs=[n,n]
        data="%a0"
        first=[]
        if style=="axes":
            xs=[n,n,n]
            first=[["add",n,["%a0","%a1"],[],0]]
            data="%t0"
        if style=="unit":
            first=[["shl",n,["%a0","1"],[],0],["mul",n,["%t0","3"],[],0]]
            data="%t1"
        count="%a"+str(len(xs)-1)
        out="%t"+str(len(first))
        ops=first+[["ashr" if sign else "lshr",n,[data,count],[],0]]
        if exact:
            k=len(ops)
            ops.extend([["shl",n,[out,count],[],0],["cmp_eq",n,["%t"+str(k),data],[],1],
                        ["xor",1,["%t"+str(k+1),"1"],[],0],["lshr",1,["0","%t"+str(k+2)],[],0]])
        apps.append(dict(widths=xs,ops=ops,ret=[n,out]))
    return apps


def test_independent_profiles():
    records=[]
    expected=[]
    for style in ("direct","unit","axes"):
        for n in (2,3,4):
            ps=examples(n,style)
            order=[[i,j] for i in reversed(range(len(ps[0]["widths"]))) for j in range(n)]
            variant={"direct":[],"unit":["unit",0,1],"axes":["axes",0,2,["0","1"]]}[style]
            for view in ("all",[["1",n,ps[0]["ret"][1],"1"]]):
                b=propose(ps,view,order,int(style!="axes"))[1]
                msg,r,_=propose(ps,view,order,0,-1,variant)
                assert r==b
                if style=="direct":
                    assert r==measure(direct(n),n,[*map(len,direct(n)),0])
                records.append(msg)
                expected.append(r)
                for k in ("balanced","cover","order"):
                    bad=deepcopy(msg)
                    bad["proof"][k].pop()
                    records.append(bad)
                    expected.append(None)
                bad=deepcopy(msg)
                bad["programs"][3]=ps[0]
                records.append(bad)
                expected.append(None)
                bad=deepcopy(msg)
                bad["proof"]["transform"]=["unit",1,1]
                records.append(bad)
                expected.append(None)
    raw=b"".join(json.dumps(t).encode()+b"\n"for t in records)
    for cmd in ([sys.executable,"-O","-B",TOOLS/"verify_profile.py"],["node",TOOLS/"verify_profile.mjs"]):
        data=subprocess.run(cmd,input=raw,capture_output=True,check=True,timeout=50).stdout
        for j,(line,v) in enumerate(zip(data.splitlines(),expected,strict=True)):
            result=json.loads(line)["result"] if line!=b"REJECTED" else None
            assert result==v,(j,result,v)


def test_transfer_transforms_and_miss_counts():
    """Check the entire reduced row space against direct evaluation on a tiny cube."""
    import pytest
    pytest.importorskip("resource")  # the experiment drivers set POSIX resource limits
    from experiments.programs.root_suites import statement
    from experiments.programs.residual_study import extreme, make
    from tools.verify_axes import spans
    from tools.verify_colored import concrete
    from tools.verify_exposure import metrics
    from tools.verify_cofactors import at
    cases={k:[] for k in ("axes","scaled","cofactors","colored")}

    def append(name,msg,damaged,want):
        cases[name].append((msg,want))
        for test in damaged:
            cases[name].append((test,None))

    for style,change in (("direct",[]),("axes",["axes",0,2,["0","1"]]),("unit",["unit",0,1])):
        n=3
        a,sign,_,_=examples(n,style)
        b=deepcopy(a)
        b["ops"].append(["xor",n,[b["ret"][1],"0"],[],0])
        b["ret"]=[n,"%t"+str(len(b["ops"])-1)]
        d=len(a["widths"])
        order=[[i,j] for i in reversed(range(d)) for j in reversed(range(n))]
        for view in ("all",[["1",n,a["ret"][1],"1"]]):
            views=[view,view]
            inputs=[list(map(str,[*v,c])) for v in product(range(8),repeat=d-1) for c in range(3)]
            marked=[concrete(a,sign,view,x)[0] for x in inputs]
            pos=(len(marked[0])-1)//2
            target=metrics(marked,pos,n)
            name,msg=statement(a,b,views,order,1,0,change)
            joint=[at(a,b,views,x)[0] for x in inputs]
            chosen,volume=generators(joint,n)
            bad=deepcopy(msg)
            bad["proof"]["points"][0][-1]="3"  # out-of-range counts are never legal here
            wrong=deepcopy(msg)
            wrong["right"]["ops"][-1][2][-1]="1"
            short=deepcopy(msg)
            short["proof"]["joint"].pop()
            extra=[]
            if style=="axes":
                extra=[dict(msg,offsets=["0","0"]),dict(msg,pivot=msg["count"])]
                rows,k,w,hits,_=spans(a,sign,views,0,2,change[3],True)
                proof={key:extreme(rows,k,d,w,j) for j,key in enumerate(["low","high"])}
                exp=dict(left=a,right=sign,views=views,pivot=0,count=2,offsets=change[3],
                         proof=proof,mode="exposure")
                assert int(hits["different"])==sum(r[pos+1] for r in marked)
                append(name,exp,[dict(exp,offsets=["0","0"]),dict(exp,proof=dict(proof,low=[]))],
                       dict(target,**hits))
            if style=="unit":
                extra=[dict(msg,input=d-1),dict(msg,factor="2")]
            append(name,msg,[bad,wrong,short,*extra],dict(joint=len(chosen),volume=volume))
            cm,_=make("colored",a,sign,views,order,1,0)
            cold=deepcopy(cm)
            cold["proof"]["high"].pop()
            append("colored",cm,[cold,dict(cm,proof=dict(cm["proof"],fiber=9999))],target)

    for name,values in cases.items():
        raw=b"".join(json.dumps(obj).encode()+b"\n" for obj,_ in values)
        for cmd in ([sys.executable,"-B","-O",TOOLS/f"verify_{name}.py"],["node",TOOLS/f"verify_{name}.mjs"]):
            data=subprocess.run(cmd,input=raw,capture_output=True,check=True,timeout=45).stdout
            for j,(line,(_,expect)) in enumerate(zip(data.splitlines(),values,strict=True)):
                res=json.loads(line)["result"] if line!=b"REJECTED" else None
                if expect is None:
                    assert res is None,(name,j,res)
                else:
                    assert res is not None and all(res[k]==v for k,v in expect.items()),(name,j,res,expect)


def test_joint_polynomial():
    from collections import Counter
    from fractions import Fraction
    from experiments.programs.dual_counts import census, leading, report, weights
    for w in range(3,9):
        counts=[Counter(x%2+2*(c%2)+4*(y%2) for _,x,c,y in g) for g in direct(w)]
        assert counts==weights(w)
        by_class=census(counts)
        assert len(by_class)==34 and (0,4,0,0) not in by_class
        if w<=4:
            # Enumerate every concrete four-set. Compute the dimension of
            # the space of linear relations via 4-bit Gaussian elimination.
            trials=[(k,1+2*(x%2)+4*(c%2)+8*(y%2))
                    for k,g in enumerate(direct(w)) for _,x,c,y in g]
            population=Counter()
            for case in combinations(trials,4):
                basis={}
                sizes=[0]*4
                for k,t in case:
                    sizes[k]+=1
                    while t and t.bit_length() in basis:
                        t^=basis[t.bit_length()]
                    if not t:
                        break
                    basis[t.bit_length()]=t
                else:
                    population[tuple(sizes)]+=1
            assert population==by_class
    assert leading()==(Fraction(92,21),Fraction(9,2),Fraction(15,16))
    raw=report(64)
    assert 0.93362<float(Fraction(raw["flags"]))<0.93363
    assert 0.0010126<float(Fraction(raw["classes"]))<0.0010127
