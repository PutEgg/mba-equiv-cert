"""Post-study certificate for adding both the error bit and the new word.

The old row contains the original return (or spans it). Its certified
all-passing minimum supplies the horizontal summand. Determine the two
vertical invariants independently of the old choice of observations.
"""
from argparse import ArgumentParser
from collections import Counter
import json
from pathlib import Path
import subprocess
import sys
import time

from tools.verify_colored import concrete
from tools.verify_cofactors import layout
from tools.verify_exposure import doubled, size

from .exposure_proof import record
from .extract import fingerprint
from .publish import digest, read, write, require
from .residual_study import display
from .run import ROOT
from .runtime import read as parse
from .stages import csv_rows
from .trace_proof import typed
from .typed import lean_body
from .whole_lean import conjunction


def valuation(t,w):
    t%=1<<w
    return (t & -t).bit_length()-1 if t else w


def find(a,b,w,changed):
    import z3 as z
    from .runtime_z3 import interpret
    require(all(not op[3] for p in (a,b) for op in p["ops"]),"unlowered flags")
    xs=[z.BitVec("v"+str(i),n) for i,n in enumerate(a["widths"])]
    left,gl=interpret(parse(a),xs)
    right,gr=interpret(parse(b),xs)
    require(left.size()==right.size()<=w,"return width")
    ok=z.Not(z.Or(*gl))
    valid=z.Not(z.Or(*gr))
    err=z.ZeroExt(w-left.size(),right)-z.ZeroExt(w-left.size(),left)
    calls=0

    def sample(goal):
        nonlocal calls
        s=z.SolverFor("QF_BV")
        s.set(timeout=60000)
        s.add(goal)
        calls+=1
        verdict=s.check()
        require(verdict!=z.unknown,"unknown")
        if verdict==z.unsat:
            return None
        model=s.model()
        return ([str(model.eval(v,model_completion=True).as_long()) for v in xs],
                model.eval(err,model_completion=True).as_long())

    require(sample(ok!=valid) is None,"asymmetric domains")
    if not changed:
        require(sample(z.And(ok,err!=0)) is None,"unexpected change")
        return w,w,0,[],calls

    def minimal(ref,floor):
        # Most cases differ in the first few bits. Use successive strict
        # improvements, followed by an UNSAT query for every remaining bit.
        best=w
        witness=None
        while best>floor:
            hit=sample(z.And(ok,err!=0,((err-ref)&((1<<best)-1))!=0))
            if hit is None:
                break
            current=valuation(hit[1]-ref,w)
            require(floor<=current<best,"descent")
            witness=hit
            best=current
        return best,witness

    h,first=minimal(0,0)
    require(first is not None and h<w,"empty discrepancy")
    t,second=minimal(first[1],h)
    pts=[first[0]]+([second[0]] if second else [])
    return h,t,first[1],pts,calls


def claim(key,a,b,w,h,t,delta):
    """Check both divisibility statements on arbitrary original inputs."""
    name="variation_"+key
    ns=a["widths"]
    params=" ".join(f"(x{i} : BitVec {n})" for i,n in enumerate(ns))
    source,target=[],[]
    left,x,lg=lean_body(typed(a),"a",counts=source)
    right,y,rg=lean_body(typed(b),"b",counts=target)
    require(not lg and not rg and source and target,"expected lowered guards")
    domain=conjunction(source)
    other=conjunction(target)
    div=f"d &&& {(1<<h)-1}#{w} = 0#{w}"
    congruent=f"(d - {delta}#{w}) &&& {(1<<t)-1}#{w} = 0#{w}"
    return "\n".join(["import Std","import Std.Tactic.BVDecide","set_option maxRecDepth 8192",
                      "set_option maxHeartbeats 12000000",f"theorem {name} {params} :",*left,*right,
                      f"    let d := BitVec.setWidth {w} {y} - BitVec.setWidth {w} {x}",
                      f"    (({domain}) ↔ ({other})) ∧",
                      f"    (({domain}) → ({div}) ∧ (d ≠ 0#{w} → {congruent})) := by",
                      "  bv_decide (config := { timeout := 45, acNf := true })",
                      f"#print axioms {name}",""])


def source_point(a,b,view,x):
    data,n=concrete(a,b,view,x)
    before=a["ret"][1]
    if view!="all":
        value=data[len(a["widths"])+1]
    elif before.startswith("%t"):
        value=data[1+len(a["widths"])+int(before[2:])]
    elif before.startswith("%a"):
        value=data[1+int(before[2:])]
    else:
        value=int(before)
    ret=data[n]
    error=data[n+1]
    require(error==int(value!=ret),"domain")
    return data[:n]+[error,ret],ret-value


def check_points(msg):
    a,b=msg["left"],msg["right"]
    w=layout(a,b)[1]
    u,v=msg["h"],msg["t"]
    require(0<=u<=v<=w,"valuation")
    base=msg["low"]
    pts=msg["add"]
    require(len(pts)==int(u<w)+int(v<w),"witness count")
    data=[source_point(a,b,msg["view"],pt) for pt in base+pts]
    rows=[r for r,_ in data]
    changes=[d for _,d in data[len(base):]]
    require(base and len({tuple(x) for x in base+pts})==len(rows),"points")
    require(all(not r[-2] for r in rows[:len(base)]) and all(changes),"colors")
    require(not changes or valuation(changes[0],w)==u,"single shift")
    require(len(pts)<2 or valuation(changes[1]-changes[0],w)==v,"difference")
    def stats(sample):
        log=size(sample,w)
        return log-size(doubled(sample),w),log
    k,l=stats([r[:-2] for r in rows[:len(base)]])
    require(k==len(base),"base")
    e,word=stats([r[:-2]+[r[-1]] for r in rows])
    g,flag=stats([r[:-1] for r in rows])
    j,joint=stats(rows)
    require(j==k+len(pts) and e==g==k+int(u<w) and word==l+w-u and
            flag==l+w*int(u<w) and joint==flag+w-v,"split formula")
    return dict(w=w,k=k,log=l,returned=e,bit=g,joint=j,word_log=word,bit_log=flag,joint_log=joint)

def upper(work,census,out):
    out.mkdir(exist_ok=False,parents=True)
    known={r["id"]:r for r in csv_rows(census/"complete.csv") if r["arm"]=="M"}
    rows=[]
    values=[]
    for t in read(work/"signed/inputs.jsonl"):
        a,b=t["left"],t["right"]
        w=layout(a,b)[1]
        key=t["id"]
        fact=known[key]
        require(t["pair"]==fact["pair"]==fingerprint(a,b) and
                fact["lost"]==fact["gain"]=="0","model counts")
        start=time.monotonic_ns()
        h,v,d,pts,calls=find(a,b,w,bool(int(fact["different"])))
        elapsed=(time.monotonic_ns()-start)//1000
        lean=out/("Check"+key+".lean")
        lean.write_text(claim(key,a,b,w,h,v,d),encoding="utf8")
        values.append(dict(id=key,h=h,t=v,delta=d,points=pts))
        rows.append(dict(id=key,pair=t["pair"],w=w,h=h,t=v,extra=len(pts),calls=calls,us=elapsed,
                         z3=1,statement=digest(lean),witness=fingerprint(values[-1])))
        print(key[:8],w,h,v,len(pts),calls,flush=True)
    write(out,"vertical",list(rows[0]),rows)
    with (out/"witness.jsonl").open("x",encoding="utf8") as f:
        for v in values:
            print(json.dumps(v,sort_keys=True),file=f)
    print(Counter(r["extra"] for r in rows),flush=True)


def prove(out):
    data=[]
    for r in csv_rows(out/"vertical.csv"):
        key=r["id"]
        path=out/("Check"+key+".lean")
        require(digest(path)==r["statement"],"changed theorem")
        start=time.monotonic_ns()
        try:
            p=subprocess.run(["lean","-j1",path.name],cwd=out,timeout=210,text=True,capture_output=True)
            log=p.stdout+p.stderr
            passed=not p.returncode and key in log and "sorry" not in log
        except subprocess.TimeoutExpired:
            passed=False
            log="process timeout"
        elapsed=(time.monotonic_ns()-start)//1000
        (out/("Check"+key+".log")).write_text(log,encoding="utf8")
        data.append(dict(id=key,statement=r["statement"],ok=int(passed),native=int("._native." in log),
                         us=elapsed))
        print(key[:8],passed,flush=True)
    write(out,"lean",list(data[0]),data)
    print(Counter((r["ok"],r["native"])for r in data))


def replay(work,axes,residual,out,folder):
    folder.mkdir(exist_ok=False,parents=True)
    options=[(work/"signed/primary","exposure"),(work/"signed/extension","extension"),
             (axes,"exposure"),(residual,"colored")]
    catalog={}
    for path,kind in options:
        for r in csv_rows(path/(kind+".csv")):
            if not r["proof"]:
                continue
            key,mode=r["id"],r["mode"]
            f=path/(key+"-"+mode+".jsonl")
            require((key,mode) not in catalog and digest(f)==r["proof"] and int(r["low"])==0,"basis")
            catalog[key,mode]=(json.loads(f.read_bytes())["proof"]["low"],r)
    values={v["id"]:v for v in read(out/"witness.jsonl")}
    index={r["id"]:r for r in csv_rows(out/"vertical.csv")}
    report=[]
    blobs=[]
    replies=[]
    for r in read(work/"inputs.jsonl"):
        if r["kind"] not in ("start","end"):
            continue
        key=r["id"]
        witness=values[key]
        claim_=index[key]
        require(claim_["witness"]==fingerprint(witness) and claim_["pair"]==r["pair"],"witness")
        a,b=r["left"],r["right"]
        for mode,view in (("guarded",display(work/"signed",r)[0]),("full","all")):
            low,ref=catalog[key,mode]
            item=dict(left=a,right=b,view=view,low=low,add=witness["points"],
                      h=witness["h"],t=witness["t"])
            stats=check_points(item)
            require(all(stats[a]==int(ref[b]) for a,b in
                        (("w","w"),("k","k"),("log","volume"),("bit","flag"),("returned","word"))),
                    "prior rank")
            data=record(item)
            file=folder/(key+"-"+mode+".jsonl")
            with file.open("xb") as stream:
                stream.write(data)
            blobs.append(data)
            replies.append(stats)
            bad=dict(item,add=item["add"][:-1]) if item["add"] else dict(item,low=low+low[:1])
            try:
                check_points(bad)
            except ValueError:
                pass
            else:
                raise ValueError("counterexample accepted")
            blobs.append(record(bad))
            replies.append(None)
            report.append(dict(id=key,mode=mode,pair=r["pair"],base=ref["proof"],proof=digest(file),
                               statement=claim_["statement"],h=item["h"],t=item["t"],
                               extra=len(item["add"]),size=len(data),damaged=2,**stats))
    require(len(report)==len(catalog)==2*len(values),"population")
    run=subprocess.run(["node",ROOT/"experiments/programs/coupled.mjs"],input=b"".join(blobs),
                       capture_output=True,check=True,timeout=240)
    answers=[json.loads(s) if s!=b"REJECTED" else None for s in run.stdout.splitlines()]
    require(answers==replies,"independent point replay")
    write(folder,"augmented",list(report[0]),report)
    print(Counter((r["mode"],r["extra"]) for r in report))


if __name__=="__main__":
    ap=ArgumentParser(description=__doc__)
    for name in ("work","census","axes","residual","out"):
        ap.add_argument(name,type=Path)
    opt=ap.parse_args()
    folder=opt.out/"claims"
    upper(opt.work,opt.census,folder)
    replay(opt.work,opt.axes,opt.residual,folder,opt.out/"samples")
    prove(folder)
