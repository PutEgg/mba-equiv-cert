"""Offline proof bundles. Include false equalities invisible at all supplied points."""
from copy import deepcopy
import json
from pathlib import Path
import subprocess
import sys

from experiments.shift_example import bundle
from tools.verify_trace import verify

ROOT = Path(__file__).resolve().parents[1]


def agreement(tasks):
    data = "".join(json.dumps(t)+"\n" for t,_ in tasks)
    for cmd in ([sys.executable,"-O","-B","tools/verify_trace.py"],["node","tools/verify_trace.mjs"]):
        proc = subprocess.run(cmd,input=data,text=True,capture_output=True,check=True,cwd=ROOT,timeout=120)
        for (_,want),line in zip(tasks,proc.stdout.splitlines(),strict=True):
            if want is None:
                assert line=="REJECTED"
            else:
                result=json.loads(line)
                assert all(result[k]==v for k,v in want.items())


def test_plain_example():
    tasks=[]
    for w in (2,3,5,8,13,16,32,64):
        msg=bundle(w)
        truth=dict(k=4,word=5,flag=5,low=0,hits=0,high=min(w*2-2,4),log_card=4*w)
        tasks.append((msg,truth))
        if w<=8:
            again=deepcopy(msg)
            del again["certificate"]["trim"]
            again["certificate"]["split"]=2
            tasks.append((again,truth))
    agreement(tasks)


def test_hidden_error():
    # Supplied rows have x=0,1,8, hence x&2=0. The missing x=2 is legal.
    m=bundle(4)
    c=m["certificate"]
    p=m["program"]
    p["ops"].append(["and",4,["%a0","0"],[],0])
    p["ret"]=[4,"0"]
    c.update(base=[[[4,"1"]]],extension=[[[3,"8"],[5,"8"]]],colors=None,flag=[])
    expected=dict(k=4,word=5,flag=4,low=0,hits=0,high=0,log_card=16)
    false=deepcopy(m)
    false["program"]["ops"][1][2][1]="2"
    assert verify(**false) is None
    agreement([(m,expected),(false,None)])


def test_rejected_edits():
    rows=[]
    for w in (2,8):
        src=bundle(w)
        for field,v in (("trim",1),("trim",False),("extra",[]),("extra",[["0","0"]]),
                        ("flag",[]),("flag",[["1","1"]]),("order",[]),("split",True),
                        ("extension",[]),("extension",[[[4,"-1"]]]),("extension",[[[5,"1"]]]),
                        ("other",True),("points",[]),("colors",[])):
            row=deepcopy(src)
            row["certificate"][field]=v
            rows.append((row,None))
        for t in range(6):
            row=deepcopy(src)
            c=row["certificate"]
            if t==0:
                c["colors"][0]["points"][1]=["0","0"]
            if t==1:
                c["colors"][1]["points"].pop()
            if t==2:
                c["colors"][1]["points"][0]=["0","0"]
            if t==3:
                c["order"][0]=c["order"][1]
            if t==4:
                c["extension"][0][0][1]="1"
            if t==5:
                row["site"]=True
            rows.append((row,None))
    for v in ("0","1","3","4","02"):
        row=bundle(2)
        row["certificate"]["colors"][1]["normal"][0][0][1]=v
        rows.append((row,None))
    agreement(rows)


def local(m,plans):
    m = deepcopy(m)
    c = m["certificate"]
    for k in ("order","split","trim"):
        c.pop(k,None)
    c["cuts"] = plans
    return m


def low(w):
    m = bundle(w)
    p,c = m["program"],m["certificate"]
    p["ops"].append(["and",w,["%t0","1"],[],0])
    p["ret"] = [w,"%t1"]
    a = str(1<<(w-1))
    c["points"].append(["4","1"])
    c.update(base=[[[3,a],[4,a]]],extension=[[[3,a],[5,a]]],colors=None,flag=[])
    return local(m,[[4,[]],[2,[0]],[2,[0,1]]])


def test_lowbit():
    tasks = []
    for w in (4,5,8,23,32,64):
        m = low(w)
        want = dict(k=5,word=6,flag=5,low=0,high=0,hits=0,log_card=5*w-1)
        tasks.append((m,want))
        assert verify(**m)
        # The cut drops a step using a value on which the executions may
        # disagree. Checking only the abstract return would give a false proof.
        missed = deepcopy(m)
        missed["certificate"]["cuts"][-1]=[1,[0]]
        tasks.append((missed,None))
        bad = deepcopy(missed)
        bad["program"]["ops"][1]=["and",w,["%t0",str(1+(1<<(w-1)))],[],0]
        tasks.append((deepcopy(bad),None))
        bad["certificate"]["cuts"][-1]=[2,[0,1]]
        tasks.append((deepcopy(bad),None))
        wrong = deepcopy(m)
        wrong["program"]["ret"]=[w,"%t0"]
        tasks.append((wrong,None))
        for idx in (0,1):
            edit=deepcopy(m)
            edit["certificate"]["cuts"][idx]=[0,[]]
            tasks.append((edit,None))
    agreement(tasks)


def test_cut_edits():
    tasks=[]
    for w in (2,3,4,7):
        n=1 if w>2 else 3
        m=local(bundle(w),[[1,[0]] for _ in range(n)])
        want=dict(k=4,word=5,flag=5,log_card=4*w,low=0,hits=0,high=4 if w>2 else 2)
        for i in (0,1,2,3,5,6,7,8):
            m["certificate"]["cuts"][0][0]=i
            tasks.append((deepcopy(m),want))
        for val in ([False,[0]],[0,[False]],[1,[]],[9,[0]],[2,[0,0]],
                    [3,[0,1]],[0,[-1]],[1,["0"]],[4,[0]],[],[1,{},0]):
            edit=deepcopy(m)
            edit["certificate"]["cuts"][0]=val
            tasks.append((edit,None))
        for plans in ([],None,{},m["certificate"]["cuts"]*2):
            tasks.append((local(m,plans),None))
    agreement(tasks)


def test_deleted_poison():
    # Return zero in both runs, but the omitted disjoint-or becomes
    # undefined on a negative input with a positive count.
    tasks = []
    for w in (2,4,16,32):
        m = bundle(w)
        half = str(1<<(w-1))
        m["program"]["ops"].append(["or",w,["%t0",half],["disjoint"],0])
        m["program"]["ret"] = [w,"0"]
        m["certificate"].update(base=[[[0,half],[3,str((1<<w)-1)],[4,"1"]]],
                                extension=[[[3,half],[5,half]]],colors=None,flag=[])
        tasks.extend((local(m,[[4,[]],[2,[0]],[2,steps]]),None) for steps in ([0],[0,1]))
        tasks.append((m,None))
    agreement(tasks)
