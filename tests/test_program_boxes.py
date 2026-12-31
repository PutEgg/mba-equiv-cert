"""Small independent oracles for post-study complete-domain refinements."""
from copy import deepcopy
from itertools import product
import json
from pathlib import Path
import subprocess

import pytest

from experiments.programs.profile_proof import propose
from tools.verify_boxes import partition,Cell
from tools.verify_profile import audit,measure

ROOT=Path(__file__).resolve().parents[1]


def miniature(n):
    # A synthetic word product with an unobserved argument. The source
    # admits 0 <= c < n, the exact variants additionally require 2^c | x.
    w=2*n
    def terms(s,e):
        ops=[]
        def emit(op,n,*args,out=0):
            ops.append([op,n,list(args),[],out])
            return "%t"+str(len(ops)-1)
        ok=emit("cmp_ult",n,"%a3",str(n),out=1)
        dist=emit("select",n,ok,"%a3","0")
        a=emit("ashr" if s else "lshr",n,"%a0",dist)
        b=emit("lshr",n,"%a2",dist)
        p=emit("mul",w,emit("zext",n,a,out=w),emit("zext",n,b,out=w))
        if e:
            back=emit("shl",n,a,dist)
            ok=emit("and",1,ok,emit("cmp_eq",n,back,"%a0",out=1))
        emit("lshr",1,"0",emit("xor",1,"1",ok))
        return dict(widths=[n]*4,ops=ops,ret=[w,p])
    return [terms(i&1,i&2) for i in range(4)]


def tiny_expected(n):
    bag=[[] for _ in range(4)]
    for x,y,z,c in product(*([range(1<<n)]*3),range(n)):
        a,b=x>>c,z>>c
        case=int(c>0 and x>=1<<(n-1) and b!=0)+2*bool(x%(1<<c))
        bag[case].append([1,x,y,z,c,a*b,1,a,1,b])
    return measure(bag,2*n,[*map(len,bag),0])


def twin(msgs):
    raw="".join(json.dumps(x)+"\n" for x in msgs)
    r=subprocess.run(["node",ROOT/"tools/verify_profile.mjs"],input=raw,text=True,
                     check=True,capture_output=True,timeout=90)
    return [json.loads(s)["result"] if s!="REJECTED" else None for s in r.stdout.splitlines()]


def test_auxiliary_certificates():
    n=3
    ps=miniature(n)
    order=[[i,k]for i in (3,0,2,1) for k in range(n)]
    view=[["%t0",n,t,"1"]for t in ("%t2","%t3")]
    expected=tiny_expected(n)
    msgs=[]
    for tag in ([],["guard"],["boxes",-1,0,2]):
        msg,out,_=propose(ps,view,order,int(tag==["guard"]),-1,tag)
        assert audit(msg)["result"]==out==expected
        msgs.append(msg)

    # Omitting a split mixes zero and nonzero multipliers. Three other
    # corruptions change a program, introduce a repeated variable, or
    # invalidate the claimed suite. Neither checker may accept any.
    broken=[deepcopy(msg) for _ in range(5)]
    broken[0]["proof"]["transform"][-1]=-1
    broken[1]["programs"][2]["ret"][1]="1"
    broken[2]["programs"][0]["ops"][6][2][1]="%t4"
    broken[3]["proof"]["cover"].pop()
    broken[4]=deepcopy(msgs[1])
    broken[4]["programs"][0]["ops"][2][3]=["exact"]
    for bad in broken:
        with pytest.raises(ValueError):
            audit(bad)
    assert twin(msgs+broken)==[expected]*len(msgs)+[None]*len(broken)


def test_box_full_trace():
    for n in (2,3):
        order=[[i,j]for i in range(4)for j in range(n)]
        ps=miniature(n)
        baseline=propose(ps,"all",order)[1]
        m,r,_=propose(ps,"all",order,transform=["boxes",-1,0,2])
        assert audit(m)["result"]==r==baseline
        assert twin([m])==[baseline]


def test_small_partition_is_bijective():
    n=3
    for bias in (-1,0,1,2):
        seen=set()
        for c,box in partition(n,bias,0,2):
            cell=Cell(n,box,c,bias)
            for v in product(*(range(b-a)for a,b in box)):
                point=tuple(x.get(0,0)+sum(x.get(1<<j,0)*a for j,a in enumerate(v))
                            for x in cell.args)
                assert point not in seen and all(0<=z<1<<n for z in point)
                seen.add(point)
        assert len(seen)==1<<(4*n)
