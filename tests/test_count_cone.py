"""A changed domain stays observable even if the shift feeds no return."""
from copy import deepcopy
import json
import subprocess
import sys

import pytest

pytest.importorskip("resource")
from experiments.programs.ir import Skip
from experiments.programs.wide import Product
from tools.verify_count_cone import verify


def both(data):
    lines = "".join(json.dumps(job)+"\n" for job,ans in data)
    result = ["VERIFIED" if ans else "REJECTED" for job,ans in data]
    for cmd in ([sys.executable,"-B","-O","tools/verify_count_cone.py"],["node","tools/verify_count_cone.mjs"]):
        child = subprocess.run(cmd,input=lines,text=True,capture_output=True,timeout=15,check=True)
        assert child.stdout.splitlines()==result
    assert [verify(**job) for job,ans in data]==[ans for job,ans in data]


def test_unused_shift():
    p = dict(widths=[4,4],ops=[
        ["and",4,["%a1","3"],[],0],["lshr",4,["%a0","%t0"],[],0],
        ["mul",4,["%a0","3"],[],0],["shl",4,["%t2","2"],[],0]],ret=[4,"%t3"])
    q = deepcopy(p)
    q["ops"][-1]=["mul",4,["%a0","12"],[],0]
    proof = dict(point=["0","0"],order=[[j,i] for i in range(4) for j in range(2)],split=0)
    a = dict(left=p,right=q,proof=proof)
    b = deepcopy(a)
    b["right"]["ops"][1][2][1]="%a1"
    c = deepcopy(a)
    c["right"]["ops"][-1][2][1]="11"
    d = deepcopy(a)
    d["right"]["ops"][2][3]=["nuw"]
    e = deepcopy(a)
    e["proof"]["order"][0][1]=3
    f = deepcopy(b)
    f["left"],f["right"]=f["right"],f["left"]
    both([(a,True),(b,False),(c,False),(d,False),(e,False),(f,True)])


def test_earlier_shift_is_needed_by_a_count():
    p = dict(widths=[4],ops=[
        ["lshr",4,["%a0","2"],[],0],["shl",4,["1","%t0"],[],0]],ret=[4,"1"])
    a = dict(left=p,right=deepcopy(p),proof=dict(point=["0"],order=[[0,j] for j in range(4)],split=1))
    b = deepcopy(a)
    b["right"]["ops"][0][2][1]="1"
    both([(a,True),(b,False)])


def test_product_guard():
    for a,b in [(31,32),(32,32),(33,32),(40,40)]:
        for flag in ("nsw","nuw"):
            builder=Product()
            args=[builder.emit("zext",n,"%a"+str(i),dest=64) for i,n in enumerate((a,b))]
            product=builder.emit("mul",64,*args)
            if a+b<=64-int(flag=="nsw"):
                assert builder.flag("mul",64,args,product,flag)=="1"
            else:
                with pytest.raises(Skip):
                    builder.flag("mul",64,args,product,flag)
    for op in ("sext","or"):
        b=Product()
        value=b.emit(op,32,"%a0",dest=64)
        with pytest.raises(Skip):
            b.flag("mul",64,[value,value],"%t1","nuw")
