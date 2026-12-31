"""Small cut instances. The signed variant depends on the abstract product."""
from copy import deepcopy
import json
from pathlib import Path
import subprocess

from tools.verify_product import audit
from tools.verify_outcomes import audit as direct


def instance(w):
    p = dict(widths=[w,w],ops=[
        ["mul",w,["%a0","%a1"],[],0],
        ["lshr",w,["%t0","1"],[],0],
        ["lshr",1,["0","0"],[],0]],ret=[w,"%t1"])
    left = dict(program=p,returns=["1"],noundef=False)
    right = deepcopy(left)
    right["program"]["ops"][0][2].reverse()
    return dict(left=left,right=right)


def test_product_cut():
    lines = []
    for w in [2,3,4,7]:
        msg = instance(w)
        order = [[i,j] for i in range(2) for j in range(w)]
        assert audit(msg)["counts"]==direct(dict(msg,order=order,split=0))["counts"]
        lines.append(json.dumps(msg))
        for field in ["shift","term","use"]:
            bad = deepcopy(msg)
            ops = bad["right"]["program"]["ops"]
            if field=="shift":
                ops[1][0]="ashr"
            elif field=="term":
                ops[0][2][1]="1"
            else:
                ops[1]=["trunc",w,["%t0"],[],1]
                bad["right"]["program"]["ret"]=[w,"%t0"]
            try:
                audit(bad)
            except ValueError:
                pass
            else:
                raise AssertionError(field)
            lines.append(json.dumps(bad))
    result = subprocess.run(["node",Path(__file__).parents[1]/"tools/verify_product.mjs"],
                            input="\n".join(lines)+"\n",text=True,capture_output=True,check=True)
    out = result.stdout.splitlines()
    assert len(out)==len(lines)
    for i,line in enumerate(out):
        if i%4:
            assert line=="REJECTED"
        else:
            assert json.loads(line)["counts"]==audit(json.loads(lines[i]))["counts"]
