"""Witness the least and greatest number of failures of a minimum.

For fixed inputs the two consumers use different propagation algorithms.
The projection and the two programs are part of the statement.
"""
import json
from pathlib import Path
import subprocess
import sys

from tools.verify_diagram_set import generators
from tools.verify_exposure import doubled, metrics, size, table

ROOT=Path(__file__).resolve().parents[2]
METRICS="w k volume word flag low high".split()


def endpoints(p,q,c,order,split):
    rows,k,w=table(p,q,c,order,split)
    stats=metrics(rows,k,w)
    base=doubled([r[:k]for r in rows])
    # A basis for the doubled module suffices for all subsequent tests.
    ids,volume=generators(base,w)
    base=[base[i] for i in ids]
    proof=dict(order=order,split=split)
    for tag,first in (("low",0),("high",1)):
        active=base.copy()
        points=[]
        for row in sorted(rows,key=lambda z:z[k+1]!=first):
            if size(active+[row[:k]],w)>volume+len(points):
                points.append([str(t) for t in row[1:1+len(p["widths"])]])
                active.append(row[:k])
                if len(points)==stats["k"]:
                    break
        if len(points)!=stats["k"]:
            raise ValueError("failed greedy extension")
        proof[tag]=points
    return dict(left=p,right=q,columns=c,proof=proof),stats


def record(msg):
    return (json.dumps(msg,separators=(",",":"),sort_keys=True)+"\n").encode()


def trials(msg):
    z=msg["proof"]
    return [msg,dict(msg,proof=dict(z,low=z["low"][:-1])),
            dict(msg,proof=dict(z,high=z["high"][:-1])),
            dict(msg,columns=msg["columns"]+[len(msg["left"]["ops"])])]


def check(stream,stats,timeout=60):
    consumers=([sys.executable,"-B","-O",ROOT/"tools/verify_exposure.py"],
               ["node",ROOT/"tools/verify_exposure.mjs"])
    for cmd in consumers:
        p=subprocess.run(cmd,input=stream,capture_output=True,timeout=timeout)
        data=p.stdout.splitlines()
        if p.returncode or len(data)!=4:
            return "process"
        if data[1:]!=[b"REJECTED"]*3:
            raise ValueError("accepted damaged exposure certificate")
        if data[0]==b"REJECTED":
            return "rejected"
        if json.loads(data[0])!=stats:
            raise ValueError("inconsistent exposure measurements")
    return "verified"
