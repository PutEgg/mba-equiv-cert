"""Tiny truth tables checked independently of the diagram and row algorithms."""
from copy import deepcopy
from itertools import combinations, product
from pathlib import Path
import json
import subprocess
import sys

import pytest

from experiments.programs.exposure_proof import endpoints,record
from experiments.programs.relaxed_proof import solve
from tools.verify_exposure import audit
from tools.verify_relaxed import audit as relaxed, relax

ROOT=Path(__file__).resolve().parents[1]


def compare(items,name,answers):
    for cmd in ([sys.executable,"-B","-O",ROOT/("tools/verify_"+name+".py")],
                ["node",ROOT/("tools/verify_"+name+".mjs")]):
        got=subprocess.run(cmd,input=b"".join(map(record,items)),check=True,
                           timeout=45,capture_output=True).stdout.splitlines()
        assert [json.loads(s) if s!=b"REJECTED" else None for s in got]==answers


def truth(rows):
    """All undetected coefficient vectors over Z/4, then all minimum sets."""
    masks={sum(1<<j for j,r in enumerate(rows) if sum(x*y for x,y in zip(r,c))%4)
           for c in product(range(4),repeat=len(rows[0]))}-{0}
    for k in range(len(rows)+1):
        choices=[]
        for ids in combinations(range(len(rows)),k):
            flag=sum(1<<i for i in ids)
            if all(flag&s for s in masks):
                choices.append(ids)
        if choices:
            return k,choices
    raise AssertionError


def test_full_domain_exact_exposure():
    # Unsigned source defined for c=0 or 1. Try agreement, conditional
    # overshift, source/target exactness, and a final low mask.
    items,answers=[],[]
    for mode,keep in product(range(5),[[],[0]]):
        src=["lshr",2,["%a0","%a1"],["exact"] if mode==3 else [],0]
        p=dict(widths=[2,2],ops=[src],ret=[2,"%t0"])
        dst=["ashr" if mode else "lshr",2,["%a0","%a1"],["exact"] if mode==2 else [],0]
        q=dict(p,ops=[dst])
        if mode==1:
            q=dict(p,ops=[["lshr",2,["%a1","%a0"],[],0]])
        if mode==4:
            for side in (p,q):
                side["ops"].append(["and",2,["%t0","1"],[],0])
                side["ret"]=[2,"%t1"]
        source=[]; flags=[]; words=[]
        for x,c in product(range(4),range(2)):
            u=x>>c
            v=(x if x<2 else x-4)>>c & 3
            if mode==3 and x&c:
                continue
            source.append([1,x,c]+([u] if keep else []))
            valid=True
            if mode==0:
                v=u
            if mode==1:
                v,valid=c>>x,x<2
            if mode==2:
                valid=not (x&c)
            if mode==4:
                u,v=u&1,v&1
            words.append(v if valid else 0)
            flags.append(int(not valid or v!=u))
        k,suites=truth(source)
        hits={sum(flags[j] for j in s) for s in suites}
        word,flag=[truth([r+[y] for r,y in zip(source,extra)])[0] for extra in (words,flags)]
        order=[[1,0],[0,1],[1,1],[0,0]]
        msg,out=endpoints(p,q,keep,order,mode%3)
        assert audit(msg)==out
        assert (out["k"],out["word"],out["flag"])==(k,word,flag)
        assert hits==set(range(out["low"],out["high"]+1))
        items.append(msg);answers.append(out)
        bad=deepcopy(msg)
        bad["proof"]["high"][0]=bad["proof"]["high"][-1]
        items.append(bad);answers.append(None)
    compare(items,"exposure",answers)


def schedule(widths):
    return [[i,j] for i,n in reversed(list(enumerate(widths))) for j in range(n)]


def test_variable_change_and_difference_product():
    items=[];answers=[]
    for name,j in (("sub",0),("sub",1),("add",0),("add",1),("mul",-1)):
        if j!=-1:
            ops=[[name,3,["%a1","%a2"],[],0],["lshr",3,["%a0","%t0"],[],0]]
            d,ns=1,[3]*3
        else:
            ops=[["lshr",3,["%a0","%a1"],[],0],["mul",3,["3","%t0"],[],0]]
            d,ns=0,[3,3]
        p=dict(widths=ns,ops=ops,ret=[3,"%t1"])
        q=deepcopy(p)
        q["ops"][d][0]="ashr"
        cut=[1-d,j]
        a,b=relax(p,q,cut)
        cols=[0,1]
        m,z=solve(p,q,cols,cut,schedule(a["widths"]),1)
        assert relaxed(m)==z==endpoints(p,q,cols,schedule(ns),2)[1]
        items.append(m);answers.append(z)
        for action in ("point","invalid","flags","original","reference"):
            bad=deepcopy(m)
            if action=="point":
                bad["proof"]["low"][0]=bad["proof"]["low"][-1]
            if action=="invalid":
                bad["proof"]["cut"]=[d,-1]
            if action=="flags":
                bad["right"]["ops"][1-d][3]=["nsw"]
            if action=="original":
                bad["right"]["ops"][1-d][2][0]="%a11"
            if action=="reference":
                bad["right"]["ret"][1]="%a"+str(len(ns))
            items.append(bad);answers.append(None)
    compare(items,"relaxed",answers)


def test_forbid_nonprivate_change_and_wrong_factor():
    a=dict(widths=[4,4],ops=[["add",4,["%a0","%a1"],[],0]],ret=[4,"%a0"])
    with pytest.raises(ValueError):
        relax(a,a,[0,0])
    b=dict(widths=[4,4],ops=[["lshr",4,["%a0","%a1"],[],0],
                            ["mul",4,["%t0","%a0"],[],0]],ret=[4,"%t1"])
    c=deepcopy(b)
    c["ops"][0][0]="ashr"
    with pytest.raises(ValueError):
        relax(b,c,[1,-1])
