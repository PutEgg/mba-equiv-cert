"""Match all four audio checkpoints on the earliest admitted domain.

The observational dictionaries omit the extra domain-restriction operations.
They are checked against the original projected SSA events at each stage.
"""
from argparse import ArgumentParser
from pathlib import Path
import sys
import time

from .extract import fingerprint
from .publish import digest, read, require, write
from .residual_study import make, replay
from .stack_domain import guarded


def raw(p):
    # An unguarded view of the original operations only. Extra ones
    # and a repeated return column do not change the generated tests.
    return [["1",z[4] or z[1],"%t"+str(i),"1"] for i,z in enumerate(p["ops"])]


def stages(front,bridge):
    early,=[t for t in read(bridge/"inputs.jsonl")
            if t["project"]=="m061" and t["kind"]=="pipeline"]
    target=early["right"]
    base=read(front/"inputs.jsonl")
    require([t["kind"] for t in base]==[0,1],"fronts")
    for j,t in enumerate(base):
        require(t["parent"]==early["id"] and t["right"]==target and
                t["filtered"]==guarded(target) and t["views"][1]==early["views"][1] and
                t["projection"]==fingerprint(t["views"][0]),"checkpoint drift")
        require(fingerprint(t["left"],target)==t["pair"],"checkpoint hash")
        yield t["id"],j,t["left"],target,t["views"],216-8*j
    require(fingerprint(early["left"],target)==early["pair"] and
            fingerprint(early["views"])==early["augmented"],"driver drift")
    yield early["id"],2,early["left"],target,early["views"],130


def specification(j,a,b,views,idx,mode):
    left=guarded(a) if j==2 else a
    right=guarded(b)
    require(a["ops"][idx+1][0]=="shl" and a["ops"][idx+1][2][1]=="%t"+str(idx),"selector")
    if mode=="guarded":
        special,fiber=views,-2
    else:
        special=["all" if j<2 else raw(a),raw(b)]
        fiber=idx if j<2 else 2*idx+2
    return left,right,special,fiber


def run(front,bridge,out):
    out.mkdir(parents=True,exist_ok=False)
    sys.setrecursionlimit(10000)
    order=[[0,i] for i in reversed(range(32))]
    rows=[]
    for uid,j,a,b,views,idx in stages(front,bridge):
        for mode in ("guarded","full"):
            start=time.monotonic_ns()
            left,right,special,fiber=specification(j,a,b,views,idx,mode)
            msg,_=make("cofactors",left,right,special,order,1,fiber)
            data,payload=replay("cofactors",msg)
            path=out/(uid+"-"+mode+".jsonl")
            with path.open("xb") as stream:
                stream.write(payload)
            rows.append(dict(id=uid,stage=j,mode=mode,split=1,fiber=fiber,
                             pair=fingerprint(left,right),views=fingerprint(special),
                             size=len(payload),us=(time.monotonic_ns()-start)//1000,
                             proof=digest(path),**data))
            print(j,mode,*(data[k] for k in ("source","target","joint","shared")),flush=True)
    write(out,"stages",list(rows[0]),rows)


if __name__=="__main__":
    ap=ArgumentParser(description=__doc__)
    for k in ("front","bridge","out"):
        ap.add_argument(k,type=Path)
    opt=ap.parse_args()
    run(opt.front,opt.bridge,opt.out)
