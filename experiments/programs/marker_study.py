"""Post-study construction and verification of minimum-cost monitors.

Input directories are outputs of profile_study or profile_extension.
Nothing from an earlier run is edited.
"""
from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import csv
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import time

from tools.verify_markers import restore
from tools.verify_profile import audit
from .make_monitor import extend

ROOT=Path(__file__).resolve().parents[2]
FIELDS=("id pair mode source profile proof bytes k cost groups size volume linear "
        "coefficients original used python js py_bad js_bad us").split()


def require(b):
    if not b:
        raise ValueError("monitor study failed")


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def trial(job):
    dest,src,row=job
    sys.setrecursionlimit(10000)
    uid,mode=row["id"],row["mode"]
    path=src/(uid+"-"+mode+".jsonl")
    require(digest(path)==row["proof"])
    profile=json.loads(path.read_bytes())
    ps=profile["programs"]
    n=len(ps[0]["widths"])
    records=[]
    def hook(bag,report):
        records.append(extend(restore(profile,bag,report["w"]),report,n))
    start=time.monotonic_ns()
    report=audit(profile,hook)["result"]
    attachment,=records
    require(report["universal"]==int(row["universal"]) and report["k"]==int(row["k"]))
    msg=dict(profile=profile,extension=attachment)
    raw=(json.dumps(msg,sort_keys=True,separators=(",",":"))+"\n").encode()
    out=dest/path.name
    with out.open("xb") as fp:
        fp.write(raw)
    ref=None
    for cmd in ([sys.executable,"-B","-O",ROOT/"tools/verify_markers.py"],
                ["node",ROOT/"tools/verify_markers.mjs"]):
        run=subprocess.run(cmd,input=raw,capture_output=True,check=True,timeout=900)
        data=json.loads(run.stdout)
        require(ref is None or ref==data)
        ref=data
    require(ref["cost"]==len(attachment["gates"])==report["universal"] and ref["refused"]==2)
    ref.pop("refused")
    forms=[[int(v)for v in g["weights"]] for g in attachment["gates"]]
    extra=sum(any(v for v in line[1:]) for line in forms)
    old={tuple(v) for v in profile["proof"]["cover"]}
    actual={tuple(v) for v in attachment["points"]}
    record=dict(id=uid,pair=row["pair"],mode=mode,source=row["transform"],profile=row["proof"],
                proof=digest(out),bytes=len(raw),linear=extra,coefficients=sum(bool(x)for c in forms for x in c),
                original=len(old),used=len(old&actual),python=1,js=1,py_bad=2,js_bad=2,**ref)
    record["us"]=(time.monotonic_ns()-start)//1000
    print(uid[:8],mode,ref["cost"],ref["size"],extra,flush=True)
    return record


def run(dest,sources,n):
    dest.mkdir(parents=True,exist_ok=False)
    todo=[]
    for src in sources:
        with (src/"profile.csv").open(encoding="ascii") as fp:
            todo.extend((dest,src,row)for row in csv.DictReader(fp) if row["status"]=="verified")
    require(len(todo)==len({(r["id"],r["mode"])for _,_,r in todo}))
    with ProcessPoolExecutor(n) as pool:
        rows=list(pool.map(trial,todo))
    with (dest/"markers.csv").open("x",newline="",encoding="ascii") as fp:
        writer=csv.DictWriter(fp,fieldnames=FIELDS,lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)
    print(len(rows),Counter((r["cost"],r["linear"]) for r in rows),flush=True)


if __name__=="__main__":
    ap=ArgumentParser(description=__doc__)
    ap.add_argument("output",type=Path)
    ap.add_argument("sources",type=Path,nargs="+")
    ap.add_argument("--jobs",type=int,default=2)
    o=ap.parse_args()
    run(o.output.resolve(),[p.resolve()for p in o.sources],o.jobs)
