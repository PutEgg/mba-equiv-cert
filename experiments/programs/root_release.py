"""Bind N outcomes to the pinned inventory and local replay payloads.

The release contains public coordinates, hashes, numerical results and
categorical decisions. Never package program text or witness values.
"""
from argparse import ArgumentParser
from collections import Counter
from pathlib import Path
import re

from . import (profile_study,root_check,root_references,root_suites,roots,
               stack_guard,stage_history)
from .extract import fingerprint
from .fetch import HERE
from .locked_release import export
from .milestone_release import numeric_table,projections
from .paired import table
from .publish import check_sha,digest,integers,read,require,safe_name,write
from .publish_e import skeleton
from .residual_study import display
from .stage_release import results
from .trace_proof import typed


def manifest(sample,out,wave,items):
    data=read(sample/("sources"+wave)/"archives.jsonl")
    require([(x["project"],x["rev"]) for x in data]==[(t["id"],t["rev"]) for t in items],"revision")
    for row in data:
        check_sha(row["sha256"])
        integers(row["files"])
    write(out,"archives","project rev files sha256".split(),data)
    return [(t["id"],f) for t in items for f in t["files"]]


def units(root,out,wave,expected,before,loc=roots.LOC):
    inventory=read(root/"units.jsonl")
    require([(r["project"],r["unit"]) for r in inventory]==expected,"cohort")
    counters=sorted({k for r in inventory for k in r["counts"]})
    require(all(re.fullmatch("[a-z_0-9]+", k) for k in counters) and not set(loc)&set(counters),"counters")
    data=[]
    lookup={}
    for t in inventory:
        require(t["wave"]==wave and set(t)==set(loc)|{"counts","old_file"},"unit fields")
        for k in loc[:3]:
            safe_name(t[k])
        for k in loc[3:]:
            if t[k]:
                check_sha(t[k])
        require(bool(t["sha256"])!=bool(t["counts"].get("missing",0)),"unit hash")
        require(t["old_file"]==int(t["sha256"] in before[0]),"history bit")
        integers(*t["counts"].values())
        row={k:t[k] for k in [*loc,"old_file"]}
        data.append(row|{k:t["counts"].get(k,0) for k in counters})
        lookup[t["project"],t["unit"]]=t["sha256"]
    require(len(data)==len(lookup),"duplicate unit")
    write(out,"units",[*loc,"old_file",*counters],data)
    return lookup


def sites(root,out,lookup,fields=roots.MODULES):
    symbols=read(root/"symbols.jsonl")
    for t in symbols:
        require(set(t)==set(fields) and (t["project"],t["unit"]) in lookup,"source coordinates")
        for k,v in t.items():
            if k in ("project","unit","file","symbol"):
                safe_name(v)
            else:
                require(type(v) is int and v>=-1,"coordinate value")
    write(out,"symbols",fields,symbols)


def bindings(root,out,selected,waves):
    source=root/"history"
    export(source/"files.csv",out,"files")
    bodies=table(source/"body.csv")
    require(list(bodies[0])==stage_history.COLUMNS,"body schema")
    for r in bodies:
        check_sha(r["id"],r["pair"])
        require(r["tokens"].isdecimal(),"token count")
        for col in ("origin","exact","renamed","erased"):
            if r[col]:
                check_sha(r[col])
            else:
                require(r["tokens"]=="0","missing body")
    require([(r["id"],r["pair"]) for r in bodies]==[(t["id"],t["pair"]) for t in selected],"AST records")
    write(out,"body",stage_history.COLUMNS,bodies)
    h=numeric_table(source/"history.csv",out,"history",stage_history.OVERLAP,hashes="id",names="wave")
    require(Counter((t["id"],t["wave"]) for t in h)==
            Counter((t["id"],k) for t in selected for k in waves),"history")


def inventory(sample,out,dev,*,ordinary=False):
    if ordinary:
        from . import ordinary as study
        root=sample/"driver"
        wave="N" if dev else "O"
    else:
        study=roots
        root=sample/"roots"
        wave="M" if dev else "N"
    before=study.history(dev)
    if dev and ordinary:
        expected=[(t["project"],t["unit"]) for t in table(HERE/"holdout-N/first/units.csv")]
        require(digest(root/"prior-O.csv")==digest(HERE/"prior-O.csv"),"driver pilot")
    elif dev:
        expected=[(r["project"],r["unit"]) for r in table(HERE/"holdout-M/first/units.csv")
                  if int(r.get("instrumented",0))]
        require(digest(root/"prior-N.csv")==digest(HERE/"prior-N.csv"),"pilot")
    else:
        expected=manifest(sample,out,wave,study.manifest())
    lookup=units(root,out,wave,expected,before,study.LOC)
    sites(root,out,lookup,study.MODULES)
    data=read(root/"ledger.jsonl")
    require(study.select([r.copy()for r in data],lookup,before)==data,"duplicates")
    require(len({r["id"] for r in data})==len(data),"identifier")
    for t in data:
        require(set(t)==set(roots.FIELDS) and t["wave"]==wave,"ledger")
        if ordinary:
            require(t["kind"]=="driver" and t["dynamic"]+t["target_dynamic"]>0,"shift condition")
        control=t["kind"] in roots.SITES
        check_sha(t["id"],t["pair"],t["graph"],t["src"],t["tgt"],t["lhs"],t["rhs"],t["first"],t["second"])
        for k in roots.FURTHER:
            if control:
                check_sha(t[k])
            else:
                require(not t[k],"not an edit")
        for k in ("unit","file","project","symbol"):
            safe_name(t[k])
        require(t["kind"] in roots.ARMS+roots.SITES and
                t["id"]==fingerprint("roots",{k:t[k]for k in roots.ATTRS},t["graph"]),"case")
        for k in ("line","front","index","blocks","target_blocks","instructions","after","dynamic",
                  "target_dynamic","flags","left_ops","right_ops","inputs","site","same"):
            require(type(t[k]) is int and t[k]>=-1,"quantity")
        files={"src":"src","direct":"tgt"}
        if control:
            files.update(exact="exact_hash",both="both_hash")
        for name,key in files.items():
            require(digest(root/"modules"/(t["id"]+"-"+name+".ll"))==t[key],"body")
    write(out,"ledger",roots.FIELDS,data)
    chosen=read(root/"inputs.jsonl")
    selected=[r for r in data if r["decision"]=="keep"]
    for r,t in zip(selected,chosen,strict=True):
        require(r=={k:t[k] for k in roots.FIELDS},"selection")
        for label,hs,f,pair in [("left","lhs","first",None),("right","rhs","second","pair"),
                                ("exact_term","exact_rhs","exact_form","exact"),
                                ("both_term","both_rhs","both_form","both")]:
            if t[hs]:
                value=t[label]
                require(fingerprint(value)==t[hs] and fingerprint(skeleton(typed(value)))==t[f],"endpoint")
                require(pair is None or fingerprint(t["left"],value)==t[pair],"comparison")
    if not dev and chosen:
        bindings(root,out,chosen,"ABCDEFGHIJKLMN" if ordinary else "ABCDEFGHIJKLM")
    files=["units","symbols","ledger","inputs"]
    arms=[]
    groups=[("optim",roots.ARMS)]
    if not ordinary:
        groups.append(("sites",roots.SITES))
    for arm,kinds in groups:
        keep=[t for t in chosen if t["kind"] in kinds]
        require(keep==read(root/arm/"inputs.jsonl"),"arm membership")
        for t,z in zip(keep,read(root/arm/"terms.jsonl"),strict=True):
            require(z["id"]==t["id"] and fingerprint(z["lhs"],z["rhs"])==
                    fingerprint(typed(t["left"]),typed(t["right"])),"typed pair")
        arms.append({t["id"]:t for t in keep})
        files.extend([arm+"/inputs",arm+"/terms"])
    selection(root,out,files)
    return arms,{r["id"]:r for r in data if r["kind"] in roots.ARMS and r["representative"]}


def selection(root,out,files):
    summ=[]
    for f in files:
        p=root/(f+".jsonl")
        summ.append(dict(kind=f.replace("/","_"),sha256=digest(p),size=p.stat().st_size))
    write(out,"selection","kind sha256 size".split(),summ)

def allow_missing(source,out,label,fields,hashkeys,tags):
    rows=table(source)
    require(list(rows[0])==fields if rows else source.read_text().strip()==",".join(fields),"fields "+label)
    for t in rows:
        for key,v in t.items():
            if not v:
                continue
            if key in hashkeys.split():
                check_sha(v)
            elif key in tags.split():
                require(re.fullmatch("[-A-Za-z_0-9]+",v),key)
            elif key in ("trials","tries"):
                require(len(v)<600 and re.fullmatch("[-A-Za-z_0-9 ]+",v),"trial codes")
            else:
                require(re.fullmatch("-?[0-9]+",v),"numeric "+key)
    write(out,label,fields,rows)
    return rows


def whole(path,out,targets,*,ordinary=False):
    rows=allow_missing(path/"whole.csv",out,"whole",root_check.FIELDS,
                       "id record query pair src tgt","arm mode status")
    modes=["original","no_strict_alias","no_tbaa"]
    if ordinary:
        modes.extend(["ssa","reverse"])
    require(Counter((t["record"],t["mode"]) for t in rows)==
            Counter((k,m) for k in targets for m in modes),"module coverage")
    if ordinary:
        lookup={(r["record"],r["mode"]):(r["src"],r["tgt"]) for r in rows}
        for uid in targets:
            pair=lookup[uid,"ssa"]
            require(pair==lookup[uid,"reverse"][::-1] and pair[1]==lookup[uid,"original"][1],
                    "unaltered driver output")
            for h in pair:
                require(digest(path/"modules"/(h+".ll"))==h,"unedited module")
    for t in rows:
        uid=t["record"]
        x=targets[uid]
        require(t["id"]==fingerprint("whole",uid,t["mode"]) and t["arm"]==x["kind"] and
                (t["pair"],t["query"])==(x["pair"],x["representative"]),"whole-module pair")


def proofsets(root,out,folder,cases,edit,subset=None):
    key="profile" if edit else "suites"
    fields=profile_study.FIELDS if edit else root_suites.FIELDS
    data=allow_missing(folder/(key+".csv"),out,key,fields,
                       "id pair exact both views proof plan_hash order","mode status transform method")
    if subset is None:
        subset={(k,m)for k in cases for m in ("guarded","full")}
    require(Counter((t["id"],t["mode"])for t in data)==Counter(subset),"profile coverage")
    pending=set()
    for r in data:
        t=cases[r["id"]]
        require(r["pair"]==t["pair"],"pair")
        views=["all","all"] if r["mode"]=="full" else display(root,t)
        if edit:
            require((t["exact"],t["both"])==(r["exact"],r["both"]),"edits")
            views=views[0]
        require(fingerprint(views)==r["views"],"observations")
        if r["status"]=="unresolved":
            require(not r["proof"] and r["size"]=="0" and r["damaged"]=="0","refusal")
            pending.add((r["id"],r["mode"]))
            continue
        path=folder/(r["id"]+"-"+r["mode"]+".jsonl")
        require(r["status"]=="verified" and r["damaged"]=="4" and r["proof"]==digest(path) and
                int(r["size"])==path.stat().st_size,"proof binding")
        msg,=read(path)
        if edit:
            p=msg["proof"]
            require(msg["programs"]==[t[k] for k in root_references.CASES] and msg["view"]==views
                    and r["order"]==fingerprint(p["order"]) and int(r["fiber"])==p["fiber"] and
                    int(r["split"])==p["split"] and r["transform"]==(p["transform"] or ["direct"])[0],
                    "profile")
        else:
            require(msg["left"]==t["left"] and msg["right"]==t["right"] and msg["views"]==views,"pair proof")
    return pending


def references(folder,out,cases):
    refs=numeric_table(folder/"checks.csv",out,"checks",root_references.FIELDS,
                       hashes="id pair exact both lean",names=" ".join(root_references.CHECKS))
    require(Counter(r["id"] for r in refs)==Counter(cases.keys()),"edit reference")
    for r in refs:
        t=cases[r["id"]]
        require(all(t[k]==r[k]for k in ("pair","exact","both")) and
                r["lean"]==digest(folder/("Check"+r["id"]+".lean")),"reference")
    tv=numeric_table(folder/"edits.csv",out,"edits",root_references.LLVM,
                     hashes="id parent pair src tgt",names="kind status")
    keys=dict(signed=("pair","tgt"),exact=("exact","exact_hash"),combined=("both","both_hash"))
    require(Counter((t["parent"],t["kind"])for t in tv)==Counter((k,m) for k in cases for m in keys),"tasks")
    for r in tv:
        t=cases[r["parent"]]
        pair,body=keys[r["kind"]]
        require(r["id"]==fingerprint(r["parent"],r["kind"]) and t[pair]==r["pair"] and
                (r["src"],r["tgt"])==(t["src"],t[body]),"edit query")


def stack(folder,out,targets):
    rows=allow_missing(folder/"stack.csv",out,"stack",stack_guard.FIELDS,
                       "record query pair raw stripped final changed","project arm status")
    require(Counter(r["record"] for r in rows)==Counter(targets.keys()),"stack denominator")
    ok={}
    for r in rows:
        t=targets[r["record"]]
        require((r["query"],r["pair"],r["arm"],r["project"])==
                (t["representative"],t["pair"],t["kind"],t["project"]),"module")
        if r["status"]=="checked":
            ok[r["record"]]=r
    proofs=allow_missing(folder/"validations.csv",out,"validations",stack_guard.PROOFS,
                         "id parent src tgt","mode status")
    require(Counter((r["parent"],r["mode"])for r in proofs)==
            Counter((k,m) for k in ok for m in ("final","changed")),"stack controls")
    for r in proofs:
        t=ok[r["parent"]]
        require(r["id"]==fingerprint("stack_guard",r["parent"],r["mode"]) and
                (r["src"],r["tgt"])==(t["stripped"],t[r["mode"]]),"stack proof")

def trial(sample,out,dev_paths=None):
    out.mkdir()
    root=sample/"roots"
    dev=bool(dev_paths)
    (optim,edits),targets=inventory(sample,out,dev)
    where=dev_paths or [root/x for x in ("module","suites","profiles","references")]
    module,suites,profiles,refs=where
    whole(module,out,targets)
    target=out/"optim"
    target.mkdir()
    results(target,root/"optim",optim,"M" if dev else "N")
    projections(root/"optim",target,optim)
    proofsets(root/"optim",target,suites,optim,False)
    target=out/"sites"
    target.mkdir()
    pending=proofsets(root/"sites",target,profiles,edits,True)
    references(refs,target,edits)
    print(out.name,len(targets),len(optim),len(edits),len(pending),flush=True)
    return targets,edits,pending


def distance_rows(root,out,folder,edits=False):
    from . import distances as ds
    label="edit_distances" if edits else "distances"
    rows=numeric_table(folder/"distances.csv",out,label,ds.FIELDS,
                       hashes="id pair module site witness lean",names="side")
    for r,(_,t,side,h,i,e) in zip(rows,ds.jobs(root,folder,edits),strict=True):
        require((r["id"],r["pair"],r["side"],r["module"])==(t["id"],t["pair"],side,h)
                and (int(r["index"]),int(r["event"]),int(r["width"]),int(r["exact"]))==(i,*e[:3])
                and r["site"]==fingerprint(e),"distance obligation")
        key=ds.stem(t["id"],side,i)
        path=folder/(key+".jsonl")
        require(digest(path)==r["witness"],"distance points")
        mask=ds.replay(t[side],e,[(v["distance"],v["point"]) for v in read(path)])
        upper=int(r["upper"])
        require(0<=upper<1<<e[1] and mask&upper==mask==int(r["values"])
                and mask.bit_count()==int(r["reachable"]) and
                (upper^mask).bit_count()==int(r["unknown"]),"distance mask")
        source=folder/("Dist"+key+".lean")
        require(digest(source)==r["lean"] and source.read_bytes()==
                ds.statement("dist_"+key,t[side],e,upper).encode(),"distance statement")
        if int(r["ok"]):
            log=source.with_suffix(".log").read_text()
            require("dist_"+key in log and "sorry" not in log and
                    int(r["native"])==int("._native." in log),"Lean report")


def compare(out):
    first,repeat=out/"first",out/"repeat"
    names=lambda src:{p.relative_to(src) for p in src.rglob("*.csv")}
    require(names(first)==names(repeat),"replication inventory")
    changed=[]
    for p in sorted(names(first)):
        a,b=first/p,repeat/p
        if digest(a)==digest(b):
            continue
        for i,(u,v) in enumerate(zip(table(a),table(b),strict=True),1):
            require(u.keys()==v.keys(),"columns")
            for k,x in u.items():
                if x!=v[k] and k!="us" and not k.endswith("_us"):
                    changed.append(dict(file=p.as_posix(),row=i,key=k,first=x,repeat=v[k]))
    write(out,"differences","file row key first repeat".split(),changed)
    print(len(changed),"non-timing changes",flush=True)


def hashes(out):
    lines=[digest(t)+"  "+t.relative_to(out).as_posix()+"\n" for t in sorted(out.rglob("*.csv"))]
    (out/"SHA256SUMS").write_text("".join(lines),encoding="ascii",newline="\n")


def run(cfg):
    out=cfg.out
    out.mkdir(parents=True,exist_ok=False)
    targets,edits,pending=trial(cfg.first,out/"first")
    trial(cfg.repeat,out/"repeat")
    compare(out)
    trial(cfg.dev,out/"development",cfg.pilot)
    dest=out/"followup"
    dest.mkdir()
    stack(cfg.stack,dest,targets)
    proofsets(cfg.first/"roots/sites",dest,cfg.extension,edits,True,pending)
    if cfg.distances:
        for arm in ("optim","sites"):
            distance_rows(cfg.first/"roots"/arm,dest,cfg.distances/arm,arm=="sites")
    hashes(out)


if __name__=="__main__":
    ap=ArgumentParser(description=__doc__)
    for name in ("first","repeat","dev","stack","extension","out"):
        ap.add_argument(name,type=Path)
    ap.add_argument("--distances",type=Path)
    ap.add_argument("--pilot",type=Path,nargs=4,metavar=("WHOLE","SUITES","PROFILES","REFERENCES"))
    run(ap.parse_args())
