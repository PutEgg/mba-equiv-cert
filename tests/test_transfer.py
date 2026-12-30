"""Exhaustive controls for shared suites, mixed relations, and prefix cuts."""
from copy import deepcopy
from itertools import combinations
import json
from pathlib import Path
from random import Random
import subprocess
import sys

import pytest

from experiments.programs.transfer import complete, maximum, propose
from experiments.programs.transfer_example import demo
from tools.verify_diagram_set import at, generators
from tools.verify_transfer import audit

ROOT=Path(__file__).resolve().parents[1]


def subsets(n):
    for k in range(n+1):
        yield from combinations(range(n),k)


def rank(a):
    s={0}
    for v in a:
        s.update([v^t for t in s])
    return len(s).bit_length()-1


def test_augmentation_matches_exhaustion():
    rng=Random(134932)
    for n in range(1,9):
        for _ in range(14):
            x,y=([rng.randrange(32) for i in range(n)] for _ in range(2))
            best=max(len(s) for s in subsets(n)
                     if rank(x[i] for i in s)==len(s)==rank(y[i]for i in s))
            common,side=maximum(x,y)
            assert len(common)==best
            assert len(set(complete(x,common)+complete(y,common)))==rank(x)+rank(y)-best
            assert rank(x[i] for i in range(n) if i not in side)+rank(y[i] for i in side)==best


def test_tensor_representatives():
    rng=Random(42024)
    for _ in range(30):
        x,y=([rng.randrange(1,8) for _ in range(20)] for _ in range(2))
        keep=[]
        vecs=[]
        for i,(u,v) in enumerate(zip(x,y,strict=True)):
            t=sum(v<<(3*j) for j in range(3) if u>>j&1)
            if rank(vecs+[t])>len(vecs):
                keep.append(i)
                vecs.append(t)
        assert len(vecs)<=9
        a,b=([z[i] for i in keep]for z in (x,y))
        assert len(maximum(x,y)[0])==len(maximum(a,b)[0])


def test_three_different_minima():
    q=demo()
    c=q["proof"]
    r=audit(q["left"],q["right"],c)
    assert (r["source"],r["target"],r["lower"],r["shared"],r["joint"])==(5,5,6,6,8)
    assert (r["left"],r["right"],r["volume"])==(15,15,22)
    assert (r["add_target"],r["add_source"])==(2,1)
    # For the joint question test the
    # independent singleton separators directly, including the last two.
    rows=[[at(q[t],[str(i)]) for i in range(8)] for t in ("left","right")]
    a,b=rows
    join=[u+v[2:] for u,v in zip(a,b,strict=True)]
    # A high-bit indicator for the two exceptional inputs 3 and 7 is formed
    # by x minus the other exceptional input, canceled on every other point.
    for j in range(8):
        if j not in (3,7):
            v=[0,0]+[4*int(i==j) for i in (0,1,2,4,5,6)]
        else:
            k=10-j
            v=[-k,1]+[k-i for i in (0,1,2,4,5,6)]
        assert [sum(x*y for x,y in zip(v,z,strict=True))%8 for z in join]==[4*int(i==j)for i in range(8)]
    # Independent truth table for all coefficient choices, packed as the
    # set of points at which each affine column is nonzero.
    masks=[]
    for offset in (0,4):
        kinds=set()
        for v in range(8**5):
            c0,s,t,u,z=((v>>(3*j))&7 for j in range(5))
            kinds.add(sum(1<<i for i in range(8)
                          if (c0+s*i+(t,u,z)[i-offset] if offset<=i<offset+3 else c0+s*i)%8))
        masks.append(kinds-{0})
    valid=[{sum(1<<i for i in s)for s in subsets(8)if all(sum(1<<i for i in s)&m for m in needed)}
           for needed in masks]
    for sets,k in zip([*valid,valid[0]&valid[1]],(5,5,6),strict=True):
        assert min(int.bit_count(m)for m in sets)==k


def test_domain_is_intersection():
    def program(op):
        return dict(widths=[3,3],ops=[[op,3,["%a0","%a1"],[],0]],ret=[3,"%t0"])
    a,b=program("lshr"),program("add")
    order=[[j,i] for j in (1,0) for i in range(2,-1,-1)]
    proof=propose(a,b,order,0)
    got=audit(a,b,proof)
    live=[[str(i),str(j)] for i in range(8)for j in range(3)]
    rows=[at(a,p)+at(b,p)[3:]for p in live]
    assert all(int(p[1])<3 for p in proof["points"])
    assert got["volume"]==generators(rows,3)[1]
    assert got["joint"]==len(generators(rows,3)[0])
    assert got["shared"]==got["lower"]
    # A missing old register in the second program must not bind to the
    # first program's output during concatenation.
    b["ops"][0][2][0]="%t0"
    with pytest.raises(ValueError):
        audit(a,b,proof)


def test_replay_and_mutations():
    q=demo()
    mutations=[]
    for key in ("joint","source","target","shared","points","order","cut"):
        t=deepcopy(q)
        t["proof"][key].pop()
        mutations.append(t)
    for key in ("joint","source","target","shared"):
        t=deepcopy(q)
        t["proof"][key][0]=t["proof"][key][-1]
        mutations.append(t)
    a=deepcopy(q)
    a["right"]["ret"]=[3,"%t42"]
    mutations.append(a)
    stream="".join(json.dumps(t)+"\n" for t in [q,*mutations])
    expected=audit(q["left"],q["right"],q["proof"])
    for cmd in ([sys.executable,"-B","-O",ROOT/"tools/verify_transfer.py"],
                ["node",ROOT/"tools/verify_transfer.mjs"]):
        proc=subprocess.run(cmd,input=stream,text=True,capture_output=True,check=True,timeout=20)
        yes,*no=proc.stdout.splitlines()
        assert json.loads(yes)==expected and no==["REJECTED"]*len(mutations)

def test_assisted_and_direct():
    def literal(k):
        return dict(widths=[4,4],ops=[["mul",4,["%a0",str(k)],[],0],
                     ["lshr",4,["%t0","%a1"],[],0]],ret=[4,"%t1"])
    def product(reverse):
        args=["%a0","%a1"]
        if reverse:
            args.reverse()
        return dict(widths=[3,3,3],ops=[["mul",3,args,[],0],
                     ["lshr",3,["%t0","%a2"],[],0]],ret=[3,"%t1"])
    def pair(a,b,order,mode):
        base=propose(a,b,order,0)
        if mode[0]=="product":
            order=order+[[3,j]for j in range(3)]
        assist=propose(a,b,order if mode[0]!="count" else [],2 if mode[0]=="count" else 0,mode)
        one,two=audit(a,b,base),audit(a,b,assist)
        for key in ("source","target","joint","left","right","volume"):
            assert one[key]==two[key]
        return dict(left=a,right=b,proof=assist)
    o=[[i,j]for i in [1,0] for j in range(4)]
    unit=pair(literal(3),literal(6),o,["unit",0,"3"])
    count=pair(literal(1),literal(1),o,["count",1,2])
    product_case=pair(product(False),product(True),
                      [[i,j] for i in [2,0,1] for j in range(3)],["product",0,0])
    good=[unit,count,product_case]
    bad=deepcopy(good)
    bad[0]["proof"]["mode"][2]="2"
    bad[1]["proof"]["mode"][1]=0
    bad[2]["right"]["ops"][0][2][0]="%a2"
    invalid=deepcopy(unit)
    invalid["left"]["ops"][1][2][0]="%a0"
    bad.append(invalid)
    raw="".join(json.dumps(t)+"\n" for t in good+bad)
    for cmd in ([sys.executable,"-B","-O",ROOT/"tools/verify_transfer.py"],
                ["node",ROOT/"tools/verify_transfer.mjs"]):
        proc=subprocess.run(cmd,input=raw,text=True,capture_output=True,check=True,timeout=20)
        reply=proc.stdout.splitlines()
        assert [json.loads(line)for line in reply[:3]]==[audit(t["left"],t["right"],t["proof"])for t in good]
        assert reply[3:]==["REJECTED"]*len(bad)


def test_no_point():
    from experiments.programs.transfer import NoSharedInput
    u=dict(widths=[3],ops=[["lshr",3,["%a0","3"],[],0]],ret=[3,"%t0"])
    with pytest.raises(NoSharedInput):
        propose(u,u,[[0,j]for j in range(3)],0)


def test_unit_does_not_lift_to_larger_ring():
    p=dict(widths=[3,4],ops=[["mul",3,["%a0","3"],[],0]],ret=[3,"%t0"])
    with pytest.raises(ValueError):
        propose(p,p,[[i,j] for i,n in enumerate(p["widths"])for j in range(n)],0,["unit",0,"3"])
