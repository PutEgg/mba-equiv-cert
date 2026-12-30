"""Replay each successful joint plan and two negative controls in fresh processes.

For comparison plans the negatives toggle the returned low bit and make
one unused, one-bit shift out of range. For trace plans remove a claimed
source point and invalidate the final marker. Retain all other fields.
Reject a timeout, missing reply, exception or nonzero process exit.
"""
from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from copy import deepcopy
import json
from pathlib import Path
import subprocess
import sys

from .blind import record, METRICS
from .paired import table
from .publish import digest, read, require, write
from .run import ROOT

FIELDS = "id pair route proof python js negative1 negative2 nodes_python nodes_js".split()


def jobs(d,p):
    b,c = d/"controlsJK/proofs",d/"pathsJK/compare"
    for r in table(c/"results.csv"):
        if r["proof"]:
            yield r,r["mode"],c/(r["id"]+"-"+r["mode"]+".jsonl"),r["proof"]
    for r in table(b/"results.csv"):
        for label in ("whole","local"):
            if r[label]:
                yield r,label,b/(r["id"]+"-"+label+".jsonl"),r[label]
    for folder in ("cones","repair"):
        for r in table(p/folder/(folder+".csv")):
            if r["proof"]:
                yield r,folder,p/folder/(r["id"]+".jsonl"),r["proof"]
    for r in table(p/"partition/replay.csv"):
        yield r,"partition",p/"partition/partitioned.jsonl",r["proof"]


def attempt(job):
    r,route,path,sha=job
    require(digest(path)==sha,"payload digest")
    msg,=read(path)
    a,b=deepcopy(msg),deepcopy(msg)
    invalid=["lshr",1,["0","1"],[],0]
    trace="program" in msg
    if trace:
        name="trace"
        a["certificate"]["points"].pop()
        z=b["program"]["ops"]
        require(z[-1][:2]==["lshr",1] and z[-1][2][0]=="0" and len(z)-1!=msg["site"],"marker")
        z[-1]=invalid
    else:
        name="count_cone" if route=="cones" else "barrel"
        target=a["right"]
        n,x=target["ret"]
        target["ret"]=[n,"%t"+str(len(target["ops"]))]
        target["ops"].append(["xor",n,[x,"1"],[],0])
        b["right"]["ops"].append(invalid)
    stream=path.read_bytes()+record(a)+record(b)
    out=dict(id=r["id"],pair=r["pair"],route=route,proof=sha)
    base=ROOT/"tools"/("verify_"+name)
    for lang,cmd in [("python",[sys.executable,"-O","-B",base.with_suffix(".py")]),
                     ("js",["node",base.with_suffix(".mjs")])]:
        proc=subprocess.run(cmd,input=stream,capture_output=True,check=True,timeout=200)
        yes,no1,no2=proc.stdout.decode().splitlines()
        require(no1==no2=="REJECTED","negative control")
        out["nodes_"+lang]=0
        if trace:
            result=json.loads(yes)
            require(all(result[k]==int(r[k]) for k in METRICS),"trace outcome")
            out["nodes_"+lang]=result["nodes"]
        else:
            require(yes=="VERIFIED","pair outcome")
        out[lang]=1
    out.update(negative1=2,negative2=2)
    return out


if __name__=="__main__":
    ap=ArgumentParser(description=__doc__)
    for field in ("study","post","out"):
        ap.add_argument(field,type=Path)
    ap.add_argument("--jobs",type=int,default=3)
    args=ap.parse_args()
    with ThreadPoolExecutor(args.jobs) as pool:
        data=list(pool.map(attempt,list(jobs(args.study,args.post))))
    args.out.mkdir(parents=True,exist_ok=False)
    write(args.out,"negative",FIELDS,data)
    print(Counter(r["route"] for r in data))
