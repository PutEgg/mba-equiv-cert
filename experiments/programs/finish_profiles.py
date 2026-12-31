"""Post-O replay using the four remaining input shapes. No upstream builds."""
from argparse import ArgumentParser
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
from hashlib import sha256
import csv
import json
import subprocess
import sys

from .make_monitor import extend
from .profile_proof import derive, measure, select
from tools.verify_barrel import require

ROOT=Path(__file__).resolve().parents[2]
HERE=Path(__file__).resolve().parent


def raw(data):
    return json.dumps(data,separators=(",",":"),sort_keys=True).encode("ascii")


def key(*values):
    return sha256(raw(values)).hexdigest()


def materialize(root,dest):
    from .residual_study import display
    left={k for k,_ in pending()}
    with dest.open("xb") as fp:
        for line in (root/"inputs.jsonl").read_bytes().splitlines():
            t=json.loads(line)
            if t["id"] in left:
                ps=[t[k] for k in ("left","right","exact_term","both_term")]
                fp.write(raw(dict(id=t["id"],programs=ps,view=display(root,t)[0]))+b"\n")


def pending():
    base=HERE/"holdout-O"/"first"/"sites"/"secondary"/"profile.csv"
    with base.open(encoding="ascii") as fp:
        return {(t["id"],t["mode"]):t for t in csv.DictReader(fp) if t["status"]=="unresolved"}


def plan(ns):
    order=[[i,b]for i in reversed(range(len(ns))) for b in range(ns[i])]
    if ns==[64,64,32]:
        return order,3,-1,["product"]
    if ns==[32,32]:
        return order,0,-1,["product"]
    if ns==[8,8,8]:
        low=[[0,b]for b in range(4)]
        return low+[v for v in order if v not in low],4,-1,[]
    require(ns==[32,32,32])
    aligned=[[i,b+(2 if i==2 else 0)]for b in range(32) for i in (1,2) if i==1 or b<30]
    return aligned+[[2,0],[2,1]]+[[0,b]for b in range(32)],0,20,[]


def trial(item):
    where,t,ref=item
    sys.setrecursionlimit(10000)
    ps=t["programs"]
    mode=ref["mode"]
    ns=ps[0]["widths"]
    name=t["id"]+"-"+mode
    view="all" if mode=="full" else t["view"]
    require(key(view)==ref["views"] and all(key(ps[0],p)==ref[k]for p,k in
                zip(ps[1:],("pair","exact","both"),strict=True)))
    order,s,f,change=plan(ns)
    print("start",name[:6],mode,flush=True)
    bag,w,counts,_=derive(ps,view,order,s,f,change)
    report=measure(bag,w,counts)
    chosen=select(bag,w,report,len(ns))
    proof=dict(order=order,split=s,fiber=f,transform=change,**chosen)
    profile=dict(programs=ps,view=view,proof=proof)
    attachment=extend(bag,report,len(ns))
    msg=dict(profile=profile,extension=attachment)
    blob=raw(msg)+b"\n"
    path=where/(name+".jsonl")
    path.write_bytes(blob)
    print("proposed",name[:6],mode,report["k"],flush=True)
    answers=[]
    for command,ext in (([sys.executable,"-B","-O"],".py"),(["node"],".mjs")):
        proc=subprocess.run([*command,ROOT/"tools"/("verify_markers"+ext),"--details"],
                            input=blob,capture_output=True,check=True,timeout=1200)
        require(proc.stdout.strip()!=b"REJECTED")
        data=json.loads(proc.stdout)
        require(data["result"]==report and data["marker"]["refused"]==2)
        answers.append(data["marker"])
    require(answers[0]==answers[1])
    row={k:ref[k] for k in ("id","mode","pair","exact","both","views")}
    row.update(proof=sha256(blob).hexdigest(),size=len(blob),damaged=4,
               transform=change[0] if change else "direct",split=s,fiber=f,order=key(order),
               gated=answers[0]["size"],price=answers[0]["cost"],gated_volume=answers[0]["volume"])
    for k,head in (("counts","n0 n1 n2 n3 lost"),("extra","add_a add_e add_any add_two add_three"),
                   ("ranks"," ".join("r"+str(i)for i in range(16)))):
        row.update(dict(zip(head.split(),report.pop(k),strict=True)))
    row.update(report)
    print("verified",name[:6],mode,row["k"],row["universal"],flush=True)
    (where/(name+".json")).write_bytes(raw(row))
    return row


def run(source,dest,jobs):
    dest.mkdir(parents=True,exist_ok=False)
    work={t["id"]:t for t in map(json.loads,source.read_bytes().splitlines())}
    tasks=[(dest,work[u],r) for (u,m),r in pending().items()]
    with ProcessPoolExecutor(jobs) as pool:
        rows=list(pool.map(trial,sorted(tasks,key=lambda x:max(x[1]["programs"][0]["widths"]))))
    rows.sort(key=lambda r:(r["id"],r["mode"]))
    with (dest/"profiles-O.csv").open("x",newline="",encoding="ascii") as fp:
        out=csv.DictWriter(fp,fieldnames=sorted(rows[0]),lineterminator="\n")
        out.writeheader()
        out.writerows(rows)


if __name__=="__main__":
    ap=ArgumentParser(description=__doc__)
    ap.add_argument("source",type=Path)
    ap.add_argument("dest",type=Path)
    ap.add_argument("--extract", action="store_true")
    ap.add_argument("--jobs",type=int,default=2)
    args=ap.parse_args()
    if args.extract:
        materialize(args.source,args.dest)
    else:
        run(args.source,args.dest,args.jobs)
