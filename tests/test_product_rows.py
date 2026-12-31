"""Compare the product formula against unrestricted direct diagrams."""
from itertools import product
from copy import deepcopy
import json
from pathlib import Path
import subprocess

from experiments.programs.profile_proof import propose
from tools.verify_profile import derive,measure


def programs(n,wide):
    ps=[]
    for exact,signed in product((False,True),repeat=2):
        if wide:
            ops=[["mul",n,["%a0","%a1"],[],0]]
            ns=[n,n,n]
        else:
            ops=[["zext",n,["%a0"],[],2*n],["mul",2*n,["%t0","13"],[],0],
                 ["trunc",2*n,["%t1"],[],n]]
            ns=[n,n]
        c="%a"+str(len(ns)-1)
        z="%t"+str(len(ops)-1)
        k=len(ops)
        y="%t"+str(k)
        ops.append(["ashr" if signed else "lshr",n,[z,c],[],0])
        if exact:
            ops.extend([["shl",n,[y,c],[],0],["cmp_eq",n,["%t"+str(k+1),z],[],1],
                        ["xor",1,["%t"+str(k+2),"1"],[],0],
                        ["lshr",1,["0","%t"+str(k+3)],[],0]])
        ps.append(dict(widths=ns,ops=ops,ret=[n,y]))
    return ps


def test_product_examples():
    lines=[]
    answers=[]
    for n,wide in [(4,True),(6,False)]:
        ps=programs(n,wide)
        order=[[i,j]for i in reversed(range(len(ps[0]["widths"])))for j in range(n)]
        bag,w,counts,_=derive(ps,"all",order,0,-1,[])
        direct=measure(bag,w,counts)
        msg,report,_=propose(ps,"all",order,1,-1,["product"])
        assert report==direct
        assert sum(map(int,counts[:4]))==n*(1<<(n*(1+wide)))
        bad=deepcopy(msg)
        bad["programs"][0]["ret"]=[n,"%a0"]
        try:
            derive(bad["programs"],"all",order,1,-1,["product"])
        except ValueError:
            pass
        else:
            raise AssertionError("ignored side use of an input")
        lines.extend([json.dumps(msg),json.dumps(bad)])
        answers.append(report)
    out=subprocess.run(["node",Path(__file__).parents[1]/"tools/verify_profile.mjs"],
                       input="\n".join(lines)+"\n",text=True,capture_output=True,check=True)
    data=out.stdout.splitlines()
    assert data[1::2]==["REJECTED"]*2
    assert [json.loads(t)["result"]for t in data[::2]]==answers
