"""Exact counting on small words by exhaustive evaluation of both shifts."""
from copy import deepcopy
from itertools import product
import json
from pathlib import Path
import subprocess
import sys
from random import Random

from tools.verify_slice_count import analyze, window

ROOT=Path(__file__).resolve().parents[1]


def brute(w,c,k,b,r,d):
    def take(u):
        return ((k*u+b) % (1<<w) >> r) % (1<<d)
    return sum(take(x>>c)!=take((x-(1<<w))>>c) for x in range(1<<(w-1),1<<w))


def test_every_small_slice_with_bias():
    cases=[]
    for w in range(1,6):
        for r,c in product(range(w),repeat=2):
            for d in range(1,w-r+1):
                for k,b in product(range(1<<w),repeat=2):
                    hits=brute(w,c,k,b,r,d)
                    assert hits==window(w,c,k,b,r,d)
                    cases.append((w,c,k,b,r,d,hits))
    # Random larger examples also use exhaustive inputs, not random x.
    rng=Random(7355)
    for _ in range(640):
        w=rng.randint(6,13)
        c,r=rng.randrange(w),rng.randrange(w)
        k,b,d=rng.randrange(1<<w),rng.randrange(1<<w),rng.randint(1,w-r)
        hits=brute(w,c,k,b,r,d)
        assert hits==window(w,c,k,b,r,d)
        cases.append((w,c,k,b,r,d,hits))
    code="""
import {window} from './tools/verify_slice_count.mjs';
import fs from 'node:fs';
const rows=JSON.parse(fs.readFileSync(0,'utf8'));
for(const [w,c,k,b,r,d,expected] of rows) {
  if(window(w,c,BigInt(k),BigInt(b),r,d)!==BigInt(expected)) throw Error('mismatch');
}
console.log(rows.length);
"""
    q=subprocess.run(["node","--input-type=module","-e",code],cwd=ROOT,
                     input=json.dumps(cases),text=True,capture_output=True,check=True,timeout=45)
    assert int(q.stdout)==len(cases)


def diagram(w,ops,where,ret,ns):
    p=dict(widths=ns,ops=ops,ret=ret)
    q=deepcopy(p)
    q["ops"][where][0]="ashr"
    return dict(left=p,right=q)


def controls():
    # Exercise a derived count with one input too short to span every count.
    # Its bit range is not replaced with the nominal word width.
    for w in (3,5,8):
        yield diagram(w,[
            ["sub",2,["1","%a1"],[],0],["zext",2,["%t0"],[],w],
            ["cmp_ult",w,["%t1",str(w)],[],1],["select",w,["%t2","%t1","0"],[],0],
            ["lshr",w,["%a0","%t3"],[],0],["mul",w,["%t4","3"],[],0],
            ["add",w,["1","%t5"],[],0],["lshr",w,["%t6","1"],[],0],
            ["trunc",w,["%t7"],[],2],["xor",1,["%t2","1"],[],0],
            ["lshr",1,["0","%t9"],[],0]],4,[2,"%t8"],[w,2])
    for w in (2,3,4):
        yield diagram(w,[
            ["and",w,["%a0","%a1"],[],0],["mul",w,["%a2","%t0"],[],0],
            ["cmp_ult",w,["%a3",str(w)],[],1],["select",w,["%t2","%a3","0"],[],0],
            ["lshr",w,["%t1","%t3"],[],0],["trunc",w,["%t4"],[],2 if w>2 else 1],
            ["xor",1,["%t2","1"],[],0],["lshr",1,["0","%t6"],[],0]],
            4,[2 if w>2 else 1,"%t5"],[w]*4)


def test_counters_accept_only_recognized_dags():
    data=[];labels=[]
    for case in controls():
        a,b=case["left"],case["right"]
        ns=a["widths"]
        report=analyze(a,b)
        w=ns[0]; valid=range(min(w,1<<ns[-1]))
        assert report["counts"]==list(valid)
        if len(ns)==2:
            counts=[brute(w,c,3,1,1,2) for c in valid]
        else:
            counts=[]
            d=a["ret"][0]
            for c in valid:
                n=0
                for x,y,z in product(range(1<<w),repeat=3):
                    v=(x&y)*z % (1<<w)
                    signed=v-(1<<w) if v>>(w-1) else v
                    n+=((v>>c)%(1<<d)!=(signed>>c)%(1<<d))
                counts.append(n)
        assert report["by_count"]==list(map(str,counts))
        data.append(case);labels.append(report)
        for action in ("alias","guard","new_op","flags","affine"):
            bad=deepcopy(case)
            for t in bad.values():
                if action=="alias":
                    if len(ns)==4:
                        t["ops"][0][2]=["%a0","%a3"]
                    else:
                        t["ops"][4][2][0]="%t1"
                if action=="guard":
                    t["ops"][-2][2][1]="0"
                if action=="flags":
                    t["ops"][4][3]=["exact"]
                if action=="affine":
                    t["ops"][-1][0]="or"
            if action=="new_op":
                bad["right"]["ret"]= [1,"0"]
            data.append(bad);labels.append(None)
    stream="".join(json.dumps(v)+"\n"for v in data)
    for cmd in ([sys.executable,"-B","-O",ROOT/"tools/verify_slice_count.py"],
                ["node",ROOT/"tools/verify_slice_count.mjs"]):
        run=subprocess.run(cmd,input=stream,text=True,capture_output=True,check=True,timeout=30)
        assert [json.loads(z) if z!="REJECTED" else None for z in run.stdout.splitlines()]==labels
