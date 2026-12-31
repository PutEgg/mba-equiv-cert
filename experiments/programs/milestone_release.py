"""Release M as statement digests, public coordinates and numeric results only."""
from argparse import ArgumentParser
from collections import Counter
from pathlib import Path
import re

from . import measured_relaxed, measured_sites, milestone_views, milestones, stage_history
from .extract import fingerprint
from .locked_release import export
from .paired import table
from .publish import check_sha, digest, integers, lean, read, require, safe_name, write
from .publish_checks import export_tv
from .publish_e import numeric, skeleton
from .roundtrip import KINDS
from .stage_release import checked, results
from .stages import prior
from .trace_proof import typed


def inventory(sample,out,dev):
    root=sample/"milestones"
    units=read(root/"units.jsonl")
    wave="L" if dev else "M"
    before=prior() if dev else milestones.history()
    if dev:
        from .fetch import HERE
        expected=[(v["project"],v["unit"]) for v in table(HERE/"holdout-L/first/units.csv")
                  if int(v.get("instrumented",0))]
        require(digest(root/"prior-M.csv")==digest(HERE/"prior-M.csv"),"development snapshot")
    else:
        items=milestones.manifest()
        archived=read(sample/"sourcesM/archives.jsonl")
        require([(x["project"],x["rev"]) for x in archived]==[(t["id"],t["rev"]) for t in items],"catalog")
        for x in archived:
            check_sha(x["sha256"])
            integers(x["files"])
        write(out,"archives","project rev files sha256".split(),archived)
        expected=[(t["id"],f) for t in items for f in t["files"]]
    require([(r["project"],r["unit"]) for r in units]==expected,"inventory")
    loc="wave project unit sha256 bc dump old_file".split()
    counts=sorted({k for r in units for k in r["counts"]})
    require(all(re.fullmatch("[a-z_0-9]+", k) for k in counts) and not set(loc)&set(counts),"counters")
    records=[]
    lookup={}
    for r in units:
        require(r["wave"]==wave,"cohort")
        for k in loc[:3]:
            safe_name(r[k])
        for k in loc[3:6]:
            if r[k]:
                check_sha(r[k])
        require(bool(r["sha256"]) != bool(r["counts"].get("missing",0)),"unit hash")
        require(r["old_file"]==int(r["sha256"] in before[0]),"history bit")
        integers(*r["counts"].values())
        records.append({k:r[k] for k in loc}|{k:r["counts"].get(k,0)for k in counts})
        lookup[r["project"],r["unit"]]=r["sha256"]
    write(out,"units",loc+counts,records)
    data=read(root/"ledger.jsonl")
    require(milestones.select([r.copy() for r in data],lookup,before)==data,"decision rule")
    require(len(set(t["id"]for t in data))==len(data),"duplicate coordinate")
    for r in data:
        require(set(milestones.FIELDS)==set(r),"ledger schema")
        for key,v in r.items():
            if key in ("id","pair","graph","src","tgt","lhs","rhs","first","second"):
                check_sha(v)
            elif key in ("wave","project","unit","symbol","file","kind","decision"):
                safe_name(v)
            elif key in ("index","site"):
                require(type(v) is int and v>=-1,"site")
            else:
                integers(v)
        attrs=("wave project unit symbol file line survives steps kind index").split()
        require(fingerprint("milestones",{k:r[k]for k in attrs},r["graph"])==r["id"],"record id")
        for side,key in (("src","src"),("direct","tgt")):
            require(digest(root/"modules"/(r["id"]+"-"+side+".ll"))==r[key],"raw body")
    write(out,"ledger",milestones.FIELDS,data)
    selected=[r for r in data if r["decision"]=="keep"]
    cases=read(root/"inputs.jsonl")
    for t,r in zip(cases,selected,strict=True):
        require({k:t[k] for k in milestones.FIELDS}==r,"chosen case")
        require(fingerprint(t["left"],t["right"])==t["pair"],"directed hash")
        for side,key,form in (("left","lhs","first"),("right","rhs","second")):
            require(fingerprint(t[side])==t[key] and
                    fingerprint(skeleton(typed(t[side])))==t[form],"endpoint")
    folders={}
    files=["ledger","units","inputs"]
    for arm,signed in (("optim",False),("signed",True)):
        keep=[t for t in cases if (t["kind"] in ("start","end"))==signed]
        require(keep==read(root/arm/"inputs.jsonl"),"arm membership")
        for t,z in zip(keep,read(root/arm/"terms.jsonl"),strict=True):
            require(z["id"]==t["id"] and fingerprint(z["lhs"],z["rhs"])==
                    fingerprint(typed(t["left"]),typed(t["right"])),"typed statement")
            for side,key in (("src","src"),("direct","tgt")):
                require(digest(root/arm/"modules"/(t["id"]+"-"+side+".ll"))==t[key],"selected body")
        folders[arm]={t["id"]:t for t in keep}
        files.extend((arm+"/inputs",arm+"/terms"))
    if not dev:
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
        require([r["pair"]for r in bodies]==[t["pair"] for t in cases],"AST comparisons")
        write(out,"body",stage_history.COLUMNS,bodies)
        hist=numeric_table(source/"history.csv",out,"history",stage_history.OVERLAP,hashes="id",names="wave")
        require(Counter((t["id"],t["wave"])for t in hist)==
                Counter((t["id"],k)for t in cases for k in "ABCDEFGHIJKL"),"history")
    summ=[]
    for f in files:
        p=root/(f+".jsonl")
        summ.append(dict(kind=f.replace("/","_"),sha256=digest(p),size=p.stat().st_size))
    write(out,"selection","kind sha256 size".split(),summ)
    return folders


def numeric_table(root,out,name,fields,*,hashes="",names="",attempts=""):
    data=table(root)
    require(data and list(data[0])==fields,"columns in "+name)
    for row in data:
        for key,v in row.items():
            if key in hashes.split():
                if v:
                    check_sha(v)
            elif key in names.split():
                require(re.fullmatch("[-A-Za-z_0-9]*",v),"label "+name+"/"+key)
            elif key in attempts.split():
                require(len(v)<580 and re.fullmatch("[-a-zA-Z_0-9 ]*",v),"trial labels")
            else:
                require(re.fullmatch("-?[0-9]+",v) or (name=="models" and not v),"number "+name+"/"+key)
    write(out,name,fields,data)
    return data


def signed_results(root,sample,out,cases,wave,dev):
    for name,fields,path in [
        ("alive","id src tgt status us","alive"),
        ("full","id status reason us nodes order split proof python js","full/status"),
        ("solver","id status live live_us unequal unequal_us unsafe unsafe_us","full/z3")]:
        numeric(out,name,fields,read(root/(path+".jsonl")))
        require(Counter(r["id"] for r in table(out/(name+".csv")))==Counter(cases.keys()),"references")
    for r in table(out/"alive.csv"):
        t=cases[r["id"]]
        require((t["src"],t["tgt"])==(r["src"],r["tgt"]),"Alive2 statement")
        if r["status"]=="proved":
            log=(root/"logs"/(r["id"]+".txt")).read_text()
            require("Transformation seems to be correct!" in log and "ERROR:" not in log,"log")
    export_tv(root/"regenerated",out,waves=wave,allow_timeout=True)
    counts=Counter()
    for r in table(out/"roundtrip.csv"):
        t=cases[r["id"]]
        require(r["query"]==t["pair"] and r["module"]==t["src" if r["side"]=="left" else "tgt"],
                "translation")
        counts[r["id"],r["side"],r["kind"]]+=1
    require(counts==Counter((k,s,m)for k in cases for s in ("left","right")for m in KINDS),
            "translation population")
    pending={(k,s)for k in cases for s in ("guarded","full")}
    for label,sub,fields in (("exposure","primary",measured_sites.FIELDS),
                             ("extension","extension",measured_relaxed.DETAIL)):
        source=sample/("tests" if sub=="primary" else "extended") if dev else root/sub
        data=numeric_table(source/(label+".csv"),out,label,fields,
                           hashes="id pair augmented columns proof",names="mode status rule",attempts="trials")
        require(Counter((r["id"],r["mode"])for r in data)==Counter(pending),"remaining sites")
        for r in data:
            uid,mode=r["id"],r["mode"]
            p,q,cols=measured_sites.statement(root,cases[uid],mode)
            require(r["pair"]==cases[uid]["pair"] and fingerprint(p,q)==r["augmented"] and
                    fingerprint(cols)==r["columns"],"dictionary")
            require(bool(r["proof"])==(r["status"]=="verified"),"acceptance")
            if r["proof"]:
                path=source/(uid+"-"+mode+".jsonl")
                require(path.stat().st_size==int(r["size"]) and digest(path)==r["proof"],"payload")
                msg,=read(path)
                require((msg["left"],msg["right"],msg["columns"])==(p,q,cols),"wrong input")
                pending.remove((uid,mode))
    models=(sample if dev else root)/"models/models.csv"
    data=numeric_table(models,out,"models",
          "id pair bits status method split order live target lost gain different python js prior us".split(),
          hashes="id pair order",names="status",attempts="prior")
    require(Counter(t["id"]for t in data)==Counter(cases.keys()),"missing counts")
    for t in data:
        require(t["pair"]==cases[t["id"]]["pair"],"wrong model count")


def trial(sample,out,dev):
    out.mkdir()
    root=sample/"milestones"
    wave="L" if dev else "M"
    folders=inventory(sample,out,dev)
    for arm,cases in folders.items():
        dest=out/arm
        dest.mkdir()
        src=root/arm
        if arm=="optim":
            results(dest,src,cases,wave)
            extra=src/"extra"
            kinds=("factor","additional","guarded","ungated")
            data=numeric_table(extra/"views.csv",dest,"views",milestone_views.FIELDS,
                               hashes="id pair proof augmented columns",names="kind rule status")
            require(Counter((r["id"],r["kind"]) for r in data)==
                    Counter((k,m)for k in cases for m in kinds),"views")
            for t in data:
                require(cases[t["id"]]["pair"]==t["pair"],"comparison")
                if t["proof"]:
                    file=extra/t["kind"]/(t["id"]+".jsonl")
                    require(digest(file)==t["proof"] and t["status"]=="verified" and
                            file.stat().st_size==int(t["size"]),"unverified projection")
                    u,=read(file)
                    if t["kind"] in ("guarded","ungated"):
                        require(fingerprint(u["left"],u["right"])==t["augmented"] and
                                fingerprint(u["columns"])==t["columns"],"statement")
                else:
                    require(t["status"]!="verified","no proof")
        else:
            signed_results(src,sample,dest,cases,wave,dev)
    print(out.name,{k:len(v)for k,v in folders.items()},flush=True)
    return folders


def verify_repeat(out):
    first,again=out/"first",out/"repeat"
    names=lambda d:{z.relative_to(d) for z in d.rglob("*.csv")}
    require(names(first)==names(again),"missing repeat")
    changes=[]
    for p in sorted(names(first)):
        a,b=first/p,again/p
        if digest(a)==digest(b):
            continue
        for s,t in zip(table(a),table(b),strict=True):
            require(s.keys()==t.keys(),"columns")
            for key,value in s.items():
                if value==t[key] or key=="us" or key.endswith("_us"):
                    continue
                require(p.as_posix()=="signed/exposure.csv" and key=="trials","repeat change "+str(p)+"/"+key)
                changes.append(dict(id=s["id"],mode=s["mode"],first=value,repeat=t[key]))
    write(out,"differences","id mode first repeat".split(),changes)
    print(len(changes),"changes in intermediate attempt labels",flush=True)


def primary(first,repeat,dev,out):
    out.mkdir(parents=True,exist_ok=False)
    for name,path in (("first",first),("repeat",repeat),("development",dev)):
        trial(path,out/name,name=="development")
    verify_repeat(out)
