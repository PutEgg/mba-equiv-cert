"""Nonempty failures need not give a free new coordinate."""
from copy import deepcopy
import json
import subprocess
import sys

import pytest

pytest.importorskip("resource")
pytest.importorskip("z3")
from experiments.programs.local_bundle import jobs
from experiments.programs.path_order import orders
from experiments.programs.resolve_locked import flag_goal
from tools.verify_trace import substitute


def check_all(items):
    text = "".join(json.dumps(p)+"\n" for p,_ in items)
    for cmd in ([sys.executable,"-O","-B","tools/verify_trace.py"],["node","tools/verify_trace.mjs"]):
        result = subprocess.run(cmd,input=text,text=True,check=True,capture_output=True,timeout=40)
        for line,(_,truth) in zip(result.stdout.splitlines(),items,strict=True):
            if truth is None:
                assert line=="REJECTED"
            else:
                assert all(json.loads(line)[k]==n for k,n in truth.items())


def exercise(p,site,fiber,k,low,high):
    t = dict(left=p,right=substitute(p,site),site=site)
    plan,h,need = flag_goal(t)
    assert (h,need["k"],need["flag"],need["low"],need["high"])==(fiber,k,k,low,high)
    assert plan["certificate"]["flag_extension"]
    alt = deepcopy(plan)
    alt["certificate"]["cuts"] = [[0,list(range(len(p["ops"])))]]*len(jobs(alt)[1])
    plan["certificate"].update(order=next(orders(p)),split=0)
    cases = [(plan,need),(alt,need)]
    for base in (plan,alt):
        for key in range(5):
            changed = deepcopy(base)
            cert = changed["certificate"]
            if key==0:
                cert["flag_extension"][-1][1]="0"
            if key==1:
                cert["flag_extension"]=[[len(p["ops"])+len(p["widths"])+1,str(1<<fiber)]]
            if key==2:
                cert.pop("flag_extension")
            if key==3:
                cert["colors"]=None
            if key==4:
                cert["flag_extension"]=[[0,"1"]]
            cases.append((changed,None))
    check_all(cases)


def test_flag_already_affine():
    p = dict(widths=[8],ops=[["lshr",8,["255","%a0"],[],0],["trunc",8,["%t0"],[],4],
                             ["lshr",4,["%t1","3"],[],0]],ret=[4,"%t2"])
    exercise(p,0,0,5,2,3)


def test_nontrivial_proper_fiber():
    # The logical result is 4 times the parity of x. The failure bit is
    # parity itself. Its ideal has size four, although k does not change.
    p = dict(widths=[4],ops=[["shl",4,["%a0","3"],[],0],["xor",4,["%a0","%a0"],[],0],
                             ["add",4,["%t1","1"],[],0],["lshr",4,["%t0","%t2"],[],0]],
             ret=[4,"%t3"])
    exercise(p,3,2,3,1,2)
