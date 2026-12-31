"""Release a deterministic accounting of the driver-only follow-up."""
from argparse import ArgumentParser
from pathlib import Path
from collections import Counter

from . import driver_sites,ordinary,roots,outcome_study as oc
from .extract import fingerprint
from .paired import table
from .publish import check_sha,digest,read,require,safe_name,write
from .root_release import allow_missing,references

from .root_release import (compare,distance_rows,hashes,inventory,projections,
                           proofsets,results,stack,whole)


def edits(root,out,selected,dev):
    opp=allow_missing(root/"opportunities.csv",out,"opportunities",driver_sites.FIELDS,
                      "parent record","kind status")
    require(Counter((t["parent"],t["kind"],int(t["index"])) for t in opp)==
            Counter((k,arm,j) for k,r in selected.items() for arm,col in
                    (("initial","dynamic"),("final","target_dynamic")) for j in range(r[col])),
            "driver sites")
    digests="id pair src tgt lhs rhs first second graph representative "+" ".join(roots.FURTHER)
    data=table(root/"edits.csv")
    for t in data:
        require(list(t)==roots.FIELDS,"controls")
        for k,v in t.items():
            if k in digests.split():
                if k!="representative" or v:
                    check_sha(v)
            elif k in "unit wave symbol file project kind decision".split():
                safe_name(v)
            else:
                t[k]=int(v)
        require(fingerprint("roots",{k:t[k]for k in roots.ATTRS},t["graph"])==t["id"],"site hash")
    require(Counter(t["record"] for t in opp if t["status"]=="formed")==
            Counter(t["id"] for t in data),"formed indices")
    units={(r["project"],r["unit"]):r["sha256"] for r in read(root/"units.jsonl")}
    require(roots.select([t.copy()for t in data],units,ordinary.history(dev))==data,"control selection")
    byid={t["id"]:t for t in data}
    for r in opp:
        if r["status"]=="formed":
            c=byid[r["record"]]
            p=selected[r["parent"]]
            require(c["kind"]==r["kind"] and c["index"]==int(r["index"]) and
                    c["src"]==p["src" if r["kind"]=="initial" else "tgt"],"site parent")
    write(out,"edits",roots.FIELDS,data)
    if dev:
        require(digest(root/"prior-O-sites.csv")==digest(roots.HERE/"prior-O-sites.csv"),"pilot edits")
    cases={}
    for r,t in zip([u for u in data if u["decision"]=="keep"],read(root/"sites/inputs.jsonl"),strict=True):
        require({k:t[k]for k in roots.FIELDS}==r,"site selection")
        for tag,k in (("src","src"),("direct","tgt"),("exact","exact_hash"),("both","both_hash")):
            require(digest(root/"sites/modules"/(t["id"]+"-"+tag+".ll"))==t[k],"edit definition")
        for key,side in (("pair","right"),("exact","exact_term"),("both","both_term")):
            require(fingerprint(t["left"],t[side])==t[key],"directed key")
        cases[r["id"]]=t
    if cases:
        d=out/"sites"
        d.mkdir()
        references(root/"references",d,cases)
        rest=proofsets(root/"sites",d,root/"profiles",cases,True)
        sub=d/"secondary"
        sub.mkdir()
        proofsets(root/"sites",sub,root/"secondary",cases,True,rest)


def transitions(root,out):
    src=root/"outcomes"
    data=allow_missing(src/"outcomes.csv",out,"outcomes",oc.FIELDS,
                       "id pair record src tgt first second solver order proof","status")
    for r,(ref,t,terms) in zip(data,oc.inputs(root),strict=True):
        require(all(r[k]==ref[k] for k in ("record","pair","src","tgt")) and r["id"]==t["id"],
                "transition query")
        for j,k in enumerate(("first","second")):
            require(r[k]==fingerprint(terms[j]) and int(r[("left_nd","right_nd")[j]])==terms[j]["noundef"],
                    "return contract")
        require(sum(int(r[k])for k in ("reachable","disproved","unknown"))==10,"solver checks")
        if r["status"]=="verified":
            path=src/(r["record"]+".jsonl")
            require(digest(path)==r["proof"] and int(r["size"])==path.stat().st_size and
                    int(r["damaged"])==4,"transition binding")
            msg,=read(path)
            require([msg["left"],msg["right"]]==terms and fingerprint(msg["order"])==r["order"] and
                    msg["split"]==int(r["split"]),"unchanged domain")
            require(sum(int(r[k])for k in oc.MASKS)==1<<int(r["bits"]),"mass")
        else:
            require(not r["proof"] and r["status"]=="unresolved","missing outcome certificate")


def trial(base,out,dev):
    out.mkdir()
    (selected,),targets=inventory(base,out,dev,ordinary=True)
    root=base/"driver"
    if selected:
        whole(root/"module",out,targets,ordinary=True)
        stack(root/"stack",out,targets)
        distance_rows(root/"optim",out,root/"distances")
        transitions(root,out)
        dest=out/"optim"
        dest.mkdir()
        results(dest,root/"optim",selected,"N" if dev else "O")
        projections(root/"optim",dest,selected)
        proofsets(root/"optim",dest,root/"suites",selected,False)
    edits(root,out,selected,dev)
    print(out.name,len(targets),len(selected),flush=True)


if __name__=="__main__":
    ap=ArgumentParser(description=__doc__)
    for name in ("dev","out"):
        ap.add_argument(name,type=Path)
    ap.add_argument("--studies",type=Path,nargs=2,metavar=("FIRST","REPEAT"))
    cfg=ap.parse_args()
    cfg.out.mkdir(parents=True,exist_ok=False)
    trial(cfg.dev,cfg.out/"development",True)
    if cfg.studies:
        for path,name in zip(cfg.studies,("first","repeat"),strict=True):
            trial(path,cfg.out/name,False)
        compare(cfg.out)
    hashes(cfg.out)
