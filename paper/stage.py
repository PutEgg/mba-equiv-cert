"""Audit the L release, including both sensitivity screens and the reuse laws."""
from collections import Counter
from fractions import Fraction
from math import gcd

from cohorts import (audit_repeat, catalog, count, external, history, identifiers, linked,
                     load, methods, metrics, optimizer, proof, sample, table, total,
                     trace_summary, unique)
from holdout import EXP, check, is_key
from validation import verify

ROOT = EXP/"holdout-L"
INDEX = "13a8ff0af5237aae0a743b65c6dda342c3a800f1c72b6f36f06b944dc7508d11"
POST = ROOT/"followup"


def population(where):
    ledger = load(where, "ledger")
    unique(ledger,"id")
    selected = {}
    seen = set()
    for r in sorted(ledger, key=lambda v:(v["kind"]!="driver",v["id"])):
        check(all(is_key(r[k]) for k in ("id","pair","lhs","rhs","first","second","graph","src","tgt")),
              "unbound L comparison")
        check(r["decision"]==("duplicate" if r["pair"] in seen else "keep"),"L de-duplication")
        seen.add(r["pair"])
        if r["decision"]=="keep":
            selected[r["id"]]=r
    return ledger,selected


def rank(values):
    basis={}
    for n in values:
        while n:
            b=n.bit_length()
            if b not in basis:
                basis[b]=n
                break
            n^=basis[b]
    return len(basis)


def labels(classes,sizes,weight):
    check(len(classes)==count(classes,"label"),"joint labels")
    check(tuple(rank(int(r[k]) for r in classes) for k in ("source","target","label"))==sizes,
          "projection ranks")
    a,b,j=sizes
    check(all(0<int(t["source"])<1<<a and 0<int(t["target"])<1<<b
              and 0<int(t["label"])<1<<j and int(t["weight"])>0 for t in classes), "support")
    check(rank(int(t["label"]) | (int(t["source"])<<j) | (int(t["target"])<<(a+j))
               for t in classes)==j and total(classes,"weight")==weight, "label map")


def complete_law(driver):
    data = linked(POST, "weights",driver)
    report, = linked(POST,"counts",driver)
    labels(data,(15,15,16),2**128)
    check(int(report["classes"])==len(data)==34 and int(report["inputs"])==1<<128
          and int(report["special"])==128<<64, "Lua classes")
    scale,z = 1<<62,(1<<62)-32
    heavy = [t for t in data if t["region"]=="0"]
    light = [t for t in data if t not in heavy]
    check(Counter(int(t["weight"]) for t in heavy)==Counter({scale*z:8,2*scale*z:4})
          and max(int(t["weight"]) for t in light)==62*scale, "large-count stratum")
    ranks = [[rank(int(t[k])for t in part) for k in ("source","target")] for part in (heavy,light)]
    # Coefficients from the separate two-algorithm regeneration command
    # python -B -m experiments.programs.reuse_law.
    coeff = [[0,0,0,0,1777664,3611904,113152],[0,0,0,872704,3082248,93771,0],
             [0,0,0,0,2520,7056,0]]
    factor=16251887812608
    s,t,both=[factor*scale**15*sum(c*z**i for i,c in enumerate(row)) for row in coeff]
    check(ranks==[[6,5],[11,12]] and 0<both<t<s, "heavy/light ranks")
    return dict(ranks=ranks,source=s,target=t,both=both,coeff=coeff,factor=factor,
                forward=str(Fraction(both,s)),reverse=str(Fraction(both,t)))


def projected_law(index, guarded, strict):
    support = unique(linked(POST,"support",index,subset=True),"id")
    entries = unique(linked(POST,"projections",index,subset=True),"id")
    check(set(entries)==set(support)=={uid for uid,t in guarded.items()
          if int(t["joint"])>max(int(t["source"]),int(t["target"]))}<=strict, "guarded case census")
    classes=linked(POST,"classes",support)
    rates=linked(POST,"retention",support)
    unique(rates,"id","side","extra")
    output=[]
    for k,v in entries.items():
        a,b,j,l,u,f,r=metrics(support[k])
        check((a,b,j)==metrics(guarded[k])[:3] and l==u==max(a,b)
              and int(v["common"])==min(a,b),"guarded support")
        rows=[t for t in classes if t["id"]==k]
        labels(rows,(a,b,j),int(v["inputs"]))
        step=gcd(*(int(t["weight"]) for t in rows))
        check(int(v["classes"])==len(rows),"guarded labels")
        rec=dict(project=index[k]["project"],name=index[k]["symbol"],sizes=[a,b,j,l,u,f,r],
                 inputs=int(v["inputs"]),classes=len(rows),step=step,law=[])
        for side,n in enumerate((a,b)):
            costs=[t for t in rates if t["id"]==k and int(t["side"])==side]
            denom=total(costs,"scaled")
            law={}
            for t in costs:
                cost=int(t["extra"])
                prob=Fraction(int(t["scaled"]),denom)
                check(prob==Fraction(int(t["num"]),int(t["den"])) and int(t["minimum"])==n
                      and int(t["step"])==step and u<=n+cost<=j,"cost histogram")
                law[str(cost)]=str(prob)
            check(sum(map(Fraction,law.values()))==1,"normalized histogram")
            rec["law"].append(law)
        output.append(rec)
    return sorted(output,key=lambda d:-d["classes"])


def replay(first,index,units,driver):
    repeat = ROOT/"repeat"
    bad = audit_repeat(first,repeat)
    check(bad=={"selection":{"sha256":1},"units":{"bc":1}}, "L repeat changed")
    a,b = [unique(load(f,"selection"),"kind") for f in (first,repeat)]
    check({k for k in a if a[k]!=b[k]}=={"units"}, "L statement repeat")
    changed, = [x for x,y in zip(units,load(repeat,"units"),strict=True) if x["bc"]!=y["bc"]]
    clock = load(POST,"clock")
    check(len(clock)==4 and count(clock,"bitcode")==count(clock,"epoch")==count(clock,"epoch","bitcode")==2
          and count(clock,"normalized")==1 and all((t["unit"],t["project"])==
              (changed["unit"],changed["project"]) for t in clock) and
          all((t["unit"],t["project"])!=(changed["unit"],changed["project"]) for t in index.values()),
          "clock audit")
    lean = unique(linked(first,"lean",index),"id")
    kernel = unique(linked(POST,"kernel",index),"id")
    for k,t in kernel.items():
        check(t["original"]==lean[k]["sha256"] and t["kernel"]=="1"
              and all(is_key(t[col]) for col in ("statement","proof","payload"))
              and set(t["axioms"].split())<={"propext","Classical.choice","Quot.sound"},"kernel binding")
    trace = linked(POST,"trajectory",driver)
    d, = driver.values()
    check(trace[0]["lhs"]==d["lhs"] and trace[-1]["rhs"]==d["rhs"] and
          all(t["rhs"]==u["lhs"] for t,u in zip(trace,trace[1:])), "pass chain")
    record, = linked(POST,"activation",driver)
    info = {k:int(v) for k,v in record.items() if k not in ("id","bitcode","report")}
    check(info["live"]==1<<128 and info["count_a"]==info["count_b"]==1<<127
          and info["count_other"]==2**127-2**63 and info["active"]==info["returned"]==0,
          "inactive predicates")
    return dict(kernel=len(kernel), activation=info, passes=[[t["pass_name"],int(t["number"])]for t in trace],
                clock=changed["unit"],repeat=bad)


def development():
    folder = ROOT/"development"
    direct,assist = [unique(load(folder,k),"id") for k in ("direct","assisted")]
    check(direct.keys()==assist.keys(), "development trials")
    points=[]
    for k,x in direct.items():
        y=assist[k]
        check(x["pair"]==y["pair"],"same development input")
        for t in (x,y):
            proof(t,t["status"]=="verified","bytes")
        if x["proof"] or y["proof"]:
            points.append(x if x["proof"] else y)
    pilot=ROOT/"pilot"
    _,p=population(pilot)
    return dict(n=len(direct), direct=sum(bool(t["proof"]) for t in direct.values()),
                assist=sum(bool(t["proof"]) for t in assist.values()),joint=trace_summary(points),
                pilot=dict(n=len(p),**methods(optimizer(pilot,p),set(p))))


def compute():
    verify(ROOT,INDEX)
    first=ROOT/"first"
    stats,units=catalog("L",first)
    ledger,index=population(first)
    check(len(ledger)==stats["driver_changed"]+stats["pass_changed"],"raw comparisons")
    info,strict=history(index,POST,"ABCDEFGHIJK")
    views=optimizer(first,index)
    factor=unique(linked(POST,"factor",index,subset=True),"id")
    more=unique(linked(POST,"traces",index,subset=True),"id")
    for book in (more,factor):
        for t in book.values():
            proof(t,True)
            check(t["negative1"]==t["negative2"]=="2","post-study controls")
    direct,assist=(views[k] for k in ("transfer","assisted"))
    check(set(more)==index.keys()-(direct.keys() | assist.keys()) and set(factor)<=more.keys(),
          "supplementary selection")
    traces={**more,**assist,**direct}
    obs=linked(POST,"observations",index)
    check(len(obs)==len(index)*2 and all(t["mutated"]=="2" for t in obs),"observable proofs")
    visible,control=[unique([r for r in obs if r["kind"]==tag],"id") for tag in ("guarded","ungated")]
    check(visible.keys()==control.keys()==index.keys(),"observable pairs")
    final=set(factor)
    for method in ("raw","masked","short","cones"):
        final.update(views[method])
    cases={k:t for k,t in index.items() if t["kind"]=="driver"}
    groups={}
    for group,ids in [
        ("all",set(index)),("pass",{k for k,t in index.items() if t["kind"]=="pass"}),
        ("driver",set(cases)),("unseen",{k for k,t in index.items() if t["old_form"]=="0"}),
        ("strict",strict),("absent",{k for k,t in index.items() if t["survives"]=="0"}),
        *((m,{k for k,t in index.items() if t["pass_name"]==m+"Pass"}) for m in
          ("InstCombine","SimplifyCFG","Reassociate"))]:
        data=sample([index[k] for k in ids])
        data.update(methods(views,ids),after=len(ids&final))
        for name,fields in (("initial",direct|assist),("full",traces),("guarded",visible),
                            ("ungated",control)):
            data[name]=trace_summary([v for k,v in fields.items() if k in ids])
        groups[group]=data
    change=Counter()
    for k,t in traces.items():
        j=int(visible[k]["joint"])-int(t["joint"])
        change["smaller" if j<0 else "larger" if j>0 else "same"]+=1
    return dict(census=stats,raw=len(ledger), screens=info,groups=groups,external=external(first,index),
                extra_factors=len(factor), post=len(more),change=dict(change),
                repeat=replay(first,index,units,cases),law=complete_law(cases),
                guarded_laws=projected_law(index,visible,strict),development=development(),
                driver={name:list(metrics(field[next(iter(cases))])) for name,field in
                        (("full",traces),("guarded",visible),("ungated",control))})


def tables(data):
    result=[]
    for tag,label in [("InstCombine","InstCombine"),("SimplifyCFG","SimplifyCFG"),
                      ("Reassociate","Reassociate"),("driver","Driver"),("all","All"),
                      ("absent","Name absent"),("unseen","New shapes"),("strict","Strict")]:
        if tag=="all":
            result.append(None)
        group=data["groups"][tag]
        result.append([label]+[group[k] for k in
                      ("n","repos","sites","raw","masked","cones","accepted","tests","after")])
    costs=[]
    for r in data["guarded_laws"]:
        for i,probs in enumerate(r["law"]):
            name="Chess" if r["classes"]==188 else "Emulator"
            a,b=r["sizes"][:2]
            if i:
                a,b=b,a
            costs.append([name + (r" $\leftarrow$" if i else r" $\rightarrow$"),a,b]+[
                f"{float(Fraction(probs[str(k)]))*100:.4f}" if str(k) in probs else r"--"
                for k in range(5)])
    return {"tables/pipeline.tex":table(
        r"Subset & $n$ & Repos & Sites & Raw & Mask & Cone & Union & Pair & Post",result),
        "tables/guardcost.tex":table(
        r"Direction & Old & New & $0$ & $1$ & $2$ & $3$ & $4$",costs)}


if __name__=="__main__":
    result=compute()
    print(tables(result))
