"""A shared fresh product requires a proved link. Reinstatement is width-sensitive."""
from copy import deepcopy
from itertools import product
import json
from pathlib import Path
import subprocess
import sys

import pytest

from experiments.programs.rescue_stages import factor_plan, lifted
from tools.verify_diagram_set import at, generators
from tools.verify_factor import verify
from tools.verify_transfer import audit

ROOT = Path(__file__).resolve().parents[1]


def ops(xs,ns=(3,3)):
    return dict(widths=list(ns),ops=xs,ret=[3,"%t"+str(len(xs)-1)])


def constant_pair(k=3):
    a=ops([["shl",3,["%a0","1"],[],0],["mul",3,["%t0",str(k)],[],0],
           ["lshr",3,["%t1","%a1"],[],0]])
    b=ops([["mul",3,[str((k*2)%8),"%a0"],[],0],["lshr",3,["%t0","%a1"],[],0]])
    return a,b


def variable_pair():
    def side(i,j):
        return ops([["and",3,[i,j],[],0],["mul",3,["%t0","%a2"],[],0],
                    ["lshr",3,["%t1","1"],[],0]],(3,3,3))
    return side("%a0","%a1"),side("%a1","%a0")


def run(name,cases):
    stream="".join(json.dumps(q)+"\n" for q in cases)
    for cmd in ([sys.executable,"-B","-O",ROOT/("tools/verify_"+name+".py")],
                ["node",ROOT/("tools/verify_"+name+".mjs")]):
        yield subprocess.run(cmd,input=stream,text=True,capture_output=True,check=True,timeout=30).stdout.splitlines()


def test_prefix_and_suffix():
    good=[]
    bad=[]
    for a,b in (constant_pair(),variable_pair()):
        plan=factor_plan(a,b)
        item=dict(left=a,right=b,proof=plan)
        good.append(item)
        for key in ("cut","order","point"):
            q=deepcopy(item)
            q["proof"][key].pop()
            bad.append(q)
        for key in ("left","right"):
            q=deepcopy(item)
            k=plan["cut"][int(key=="right")]
            q[key]["ops"][k][2][0]="0"
            bad.append(q)
            q=deepcopy(item)
            q[key]["ops"][k][3]=["nuw"]
            bad.append(q)
        q=deepcopy(item)
        q["right"]["ops"].append(["lshr",3,["0","3"],[],0])
        bad.append(q)
        q=deepcopy(item)
        q["right"]["ret"]=[3,"%a"+str(len(a["widths"]))]
        bad.append(q)
    assert all(verify(**v)for v in good)
    assert not any(verify(**v)for v in bad)
    for lines in run("factor",good+bad):
        assert lines==["VERIFIED"]*len(good)+["REJECTED"]*len(bad)


def test_partial_prefix():
    # At the sole allowed point proposed by this false proof the products
    # agree. The target loses valid inputs before the cut.
    a=ops([["lshr",3,["%a0","1"],[],0],["mul",3,["%t0","5"],[],0]])
    b=ops([["lshr",3,["0","%a1"],[],0],["lshr",3,["%a0","1"],[],0],
           ["mul",3,["5","%t1"],[],0]])
    item=dict(left=a,right=b,proof=factor_plan(a,b))
    for lines in run("factor",[item]):
        assert lines==["REJECTED"]


@pytest.mark.parametrize("pair",[constant_pair(),variable_pair()])
def test_restored_span(pair):
    a,b=pair
    proof=lifted(a,b,factor_plan(a,b))
    got=audit(a,b,proof)
    rows=[]
    d=len(a["widths"])+1
    for point in product(*[range(1<<n)for n in a["widths"]]):
        args=list(map(str,point))
        try:
            rows.append(at(a,args)+at(b,args)[d:])
        except ValueError:
            continue
    basis,vol=generators(rows,3)
    assert got["joint"]==len(basis) and got["volume"]==vol
    item=dict(left=a,right=b,proof=proof)
    bad=deepcopy(item)
    bad["right"]["ops"][proof["mode"][2]][2][0]="0"
    for yes,no in run("transfer",[item,bad]):
        assert json.loads(yes)==got
        assert no=="REJECTED"


def test_narrow_product_not_linear():
    # For a two-bit product followed by zero extension the apparent rule
    # u=3*x in the three-bit ring fails at x=2. Keeping u free may leave
    # slack. A proof projecting it as a full-width linear column is invalid.
    from tools.verify_factor import restore
    p=ops([["mul",2,["%a0","3"],[],0],["zext",2,["%t0"],[],3]],(2,))
    row=at(p,["2"])
    steady=row.copy()
    restore(row,p,0,2,3)
    assert row==steady and row[2]==2 and row[2]!=6
