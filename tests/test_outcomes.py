"""Independent small-domain oracles for immediate UB and returned poison."""
from itertools import product
import json
from pathlib import Path
import subprocess

import pytest

from tools.verify_outcomes import audit

ROOT=Path(__file__).resolve().parents[1]


def endpoint(n,branch,nd):
    # Either branch on an invalid intermediate, or let it reach a return.
    p=dict(widths=[n,n],ops=[
        ["cmp_ult",n,["%a1",str(n)],[],1],
        ["select",n,["%t0","%a1","0"],[],0],
        ["lshr",n,["%a0","%t1"],[],0],
        ["xor",1,["1","%t0"],[],0],
        ["lshr",1,["0","%t3"],[],0]],ret=[n,"%t2"])
    return dict(program=p,returns=["%t0" if branch else "1"],noundef=nd)


def test_immediate_vs_deferred():
    n=4
    records=[]
    expected=[]
    for a,b,c,d,key in product((False,True),repeat=5):
        left,right=endpoint(n,a,b),endpoint(n,c,d)
        if key:
            right["program"]["ret"]=[n,"0"]
        msg=dict(left=left,right=right,split=2,order=[[i,j]for i in (1,0) for j in range(n)])
        mass=[0]*10
        for x,y in product(range(1<<n),repeat=2):
            if y>=n:
                i=3*int(not (a or b))+int(not (c or d))
            else:
                i=8+int(key and bool(x>>y))
            mass[i]+=1
        expected.append(list(map(str,mass)))
        records.append(msg)
        assert audit(msg)["counts"]==expected[-1]
    # Tamper with a return guard, the validity encoding and the order.
    bad=[dict(msg,left=dict(left,returns=["%t4"])),dict(msg,order=msg["order"][:-1]),
         dict(msg,left=dict(left,returns=["0"])),dict(msg,right=dict(right,noundef=1))]
    for item in bad:
        with pytest.raises(ValueError):
            audit(item)
    lines="".join(json.dumps(m)+"\n" for m in records+bad)
    proc=subprocess.run(["node",ROOT/"tools/verify_outcomes.mjs"],input=lines,capture_output=True,
                        text=True,check=True,timeout=30)
    result=proc.stdout.splitlines()
    assert [json.loads(s)["counts"] for s in result[:-len(bad)]]==expected
    assert result[-len(bad):]==["REJECTED"]*len(bad)
