"""Numerical release for J/K. All translated programs and proof objects stay local.

Only export a fixed set of fields. Recover every stored proof by digest
and join the corresponding program before exporting its measurements.
"""
from argparse import ArgumentParser
import csv
from hashlib import sha256
from pathlib import Path
import re

from tools.verify_trace import substitute
from .blind import record
from .bodies import FIELDS as CONTROL
from .extract import fingerprint
from .locked import exclusions, pinned
from .publish import check_sha, digest, index, integers, read, require, safe_name, write
from .publish_checks import export_tv
from .publish_e import numeric
from .publish_f import COMPARE, KERNEL, table
from .publish_paths import BRIDGE, emit

TRACE = ("id pair wave stage reason basis goal k log_card word flag low hits high proposal_us "
         "global_us local_us method whole local whole_size local_size global_trials local_trials "
         "failed local_replay result")
ORDER = "id pair wave mode method split order proof size us trials status"
MODELS = "id pair bits status method split order live target lost gain different python js prior us"
FIELDS = {
    "dilution":"hits two three",
    "negative":"id pair route proof python js negative1 negative2 nodes_python nodes_js",
    "cones":"id pair wave method result proof size python_us js_us attempts",
    "repair":("id wave pair initial basis same_basis revised proof size plan flag_log "
              "k log_card word flag low hits high"),
    "product":"id pair wave kind width shift rows square live target lost gain different",
    "steps":"id pair m k log_card classes first second two three total sets",
    "replay":"id pair proof size k log_card word flag low hits high python js",
    "parts":"part python js live target lost gain different",
    "retry":"id wave side module query kind src tgt status us",
    "control-kernel":"id wave pair claim original statement proof kernel axioms",
    "files":"wave count bytes index",
    "earlier":"collection id side word form",
    "matches":"id wave group left right source target first second old_first old_second copies A B C D E F G H I",
    "overlap":"wave project unit sha256 copies A B C D E F G H I",
    "weights":"zero label failed weight",
    "summary":"id pair basis k nodes live changed active inactive left right",
    "distribution":"hits total with6 with7 with8",
    "sampling":"nodes states joins tickets indexed sha256",
}
NUM = re.compile("-?[0-9]+")
LABEL = {"route","group","mode","kind","wave","side","reason","status","plan","initial","result","stage","claim"}
HASH = {"id","pair","src","tgt","sha256","module","query","form","index","original","statement"}


def export(path,out,name,fields=None):
    keys = (fields or FIELDS[name]).split()
    with path.open(encoding="ascii",newline="") as fp:
        header = csv.DictReader(fp)
        require(header.fieldnames==keys,"columns in "+str(path))
        data = list(header)
    for t in data:
        for k,v in t.items():
            if k in HASH or (name=="earlier" and k=="word") or (
                name=="matches" and k in ("left","right","first","second")):
                check_sha(v)
            elif k in ("basis","whole","local","order","goal","proof"):
                if v:
                    check_sha(v)
            elif k=="axioms":
                require(set(v.split())<={"propext","Classical.choice","Quot.sound"},"external axiom")
            elif k in LABEL:
                require(re.fullmatch("[a-zA-Z0-9_-]{0,30}",v),"status")
            elif k in ("collection","project","unit"):
                safe_name(v)
            elif k in ("trials","global_trials","local_replay","attempts","prior"):
                require(all(x in ("verified","rejected","error","limit","timeout","unknown")
                            for x in v.replace("/"," ").split()),"attempt label")
            else:
                require(NUM.fullmatch(v) or (fields==MODELS and not v),"numeric field "+str(k))
    write(out,name,keys,data)
    return data


def bind(f,row,t,tag):
    require(digest(f)==row[tag],"missing message "+str(f))
    size = "size" if tag=="proof" else tag+"_size"
    if size in row:
        require(int(row[size])==f.stat().st_size,"proof length")
    msg, = read(f)
    require(t["pair"]==row["pair"],"comparison")
    if "program" in msg:
        require((msg["program"],msg["site"])==(t["left"],t["site"]),"trace mismatch")
        if "basis" in row:
            require(sha256(record(msg["certificate"]["points"])).hexdigest()==row["basis"],"basis")
    else:
        require((msg["left"],msg["right"])==(t["left"],t["right"]),"compared functions")


def inventory(root,out):
    data,files = [],[]
    for wave in "JK":
        expected = {x["id"]:x["rev"] for x in pinned(wave)}
        rows = read(root/("sources"+wave)/"archives.jsonl")
        require(len(rows)==len(expected) and expected=={r["project"]:r["rev"] for r in rows},"revisions")
        for r in rows:
            safe_name(r["project"])
            check_sha(r["sha256"])
            integers(r["files"])
            data.append(dict(r,wave=wave))
    write(out,"archives","wave project rev files sha256".split(),data)
    for part in ("controlsJK","pathsJK"):
        for kind in ("units","ledger","inputs","terms"):
            if kind=="terms" and part=="controlsJK":
                continue
            file=root/part/(kind+".jsonl")
            files.append(dict(group=part,kind=kind,sha256=digest(file),size=file.stat().st_size))
    write(out,"selection","group kind sha256 size".split(),files)
    units=read(root/"controlsJK/units.jsonl")
    keys=["wave","project","unit","sha256"]
    counts=sorted({k for r in units for k in r["counts"]})
    require(all(re.fullmatch("[a-z_0-9]+",x) for x in counts),"unit counter")
    entries=[]
    for r in units:
        check_sha(r["sha256"])
        for k in keys[:-1]:
            safe_name(r[k])
        integers(*r["counts"].values())
        entries.append({k:r[k] for k in keys}|{k:r["counts"].get(k,0) for k in counts})
    write(out,"units",keys+counts,entries)
    ledger = read(root/"controlsJK/ledger.jsonl")
    for t in ledger:
        require(t.keys()==set(CONTROL)|{"wave"},"control fields")
        for k,v in t.items():
            if k in ("id","pair","graph","module_digest","src","tgt"):
                check_sha(v)
            elif k in ("project","unit","function","file","stage","wave","decision"):
                safe_name(v)
            else:
                integers(v+int(k=="site"))
    write(out,"ledger",[*CONTROL,"wave"],ledger)
    return ledger


def searches(out,folder,ledger,decision):
    out.mkdir()
    inputs = read(folder/"inputs.jsonl")
    seen,legacy = exclusions()
    cases,checks = {},[]
    chosen = [r for r in ledger if r["decision"]==decision]
    for t,r in zip(inputs,chosen,strict=True):
        uid = t["id"]
        require(all(t[k]==v for k,v in r.items() if k!="function") and t["function"]=="roundtrip",
                "control selection")
        p,q = t["left"],t["right"]
        require(substitute(p,t["site"])==q and t["pair"]==fingerprint(p,q),"substitution")
        for label,key in (("src","src"),("direct","tgt")):
            require(digest(folder/"modules"/(uid+"-"+label+".ll"))==t[key],"unmatched LLVM input")
        for j in range(-2,13):
            value=fingerprint(j,p,q)
            checks.append(dict(id=uid,parameter=j,key=value,legacy=int(value in legacy),
                               directed=int(t["pair"] in seen)))
        cases[uid]=t
    write(out,"screen","id parameter key legacy directed".split(),checks)
    numeric(out,"alive","id src tgt status us",read(folder/"alive.jsonl"))
    table(out,"defined",COMPARE,folder/"defined/defined.csv")
    export_tv(folder/"regenerated",out,waves="JK",allow_timeout=True)
    export(folder/"models/models.csv",out,"models",MODELS)
    proofs=folder/"proofs"
    for r in export(proofs/"results.csv",out,"trace",TRACE):
        for tag in ("goal","whole","local"):
            if r[tag]:
                bind(proofs/(r["id"]+"-"+tag+".jsonl"),r,cases[r["id"]],tag)
    return cases


def trial(root,out):
    out.mkdir()
    ledger = inventory(root,out)
    c,b = root/"pathsJK",root/"controlsJK"
    emit(out/"paths",c,c/"bridge")
    table(out,"low",BRIDGE,c/"low/bridge.csv")
    export_tv(c/"regenerated",out,waves="JK",allow_timeout=True)
    cases = {r["id"]:r for r in read(c/"inputs.jsonl")}
    for r in export(c/"compare/results.csv",out,"orders",ORDER):
        if r["proof"]:
            bind(c/"compare"/(r["id"]+"-"+r["mode"]+".jsonl"),r,cases[r["id"]],"proof")
    controls = searches(out/"controls",b,ledger,"keep")
    return cases,controls,ledger


def supplement(opt,out,paths,controls,ledger):
    out.mkdir()
    p=opt.post
    export(p/"checks/negative.csv",out,"negative")
    history=out/"history"
    history.mkdir()
    for label in ("earlier","matches","files","overlap"):
        export(p/"history"/(label+".csv"),history,label)
    wide=p/"wide"
    emit(out/"wide",wide,wide/"bridge")
    paths.update({r["id"]:r for r in read(wide/"inputs.jsonl")})
    wout=out/"extra"
    wout.mkdir()
    export_tv(wide/"regenerated",wout,waves="J")
    controls.update(searches(out/"oversize",p/"oversize",ledger,"size"))
    table(out,"path-kernel",KERNEL,p/"kernel/proofs.csv")
    export(p/"control-kernel/proofs.csv",out,"control-kernel")
    for src,name,cases in (("cones","cones",paths),("repair","repair",controls)):
        for r in export(p/src/(name+".csv"),out,name):
            if r["proof"]:
                bind(p/src/(r["id"]+".jsonl"),r,cases[r["id"]],"proof")
    for label in ("product","steps"):
        export(p/(label+".csv"),out,label)
    for row in export(p/"partition/replay.csv",out,"replay"):
        bind(p/"partition/partitioned.jsonl",row,controls[row["id"]],"proof")
    export(p/"partition/parts.csv",out,"parts")
    retry=p/"retry"
    for r in export(retry/"roundtrip.csv",out,"retry"):
        label="-".join(r[k] for k in ("id","side","kind"))
        log=(retry/(label+".txt")).read_text("utf8")
        require(r["status"]=="proved" and "Transformation seems to be correct!" in log and
                "ERROR:" not in log,"incorrect retry")
    law=out/"law"
    law.mkdir()
    export(p/"law"/"weights.csv",law,"weights","id active label bad weight")
    export(p/"law"/"coverage.csv",law,"coverage",
           "id pair basis k reduced unused bits arg limit python js kind")
    weights=out/"field"
    weights.mkdir()
    export(p/"dilution.csv",weights,"dilution")
    for name in ("weights","distribution","summary","sampling"):
        export(p/"weights"/(name+".csv"),weights,name)


def main(opt):
    out=opt.output
    out.mkdir(parents=True,exist_ok=False)
    paths,controls,ledger=trial(opt.study,out/"first")
    again=trial(opt.repeat,out/"repeat")
    require(again==(paths,controls,ledger),"changed inputs")
    for label in ("archives","selection","units","ledger"):
        require(digest(out/"first"/(label+".csv"))==digest(out/"repeat"/(label+".csv")),
                "changed "+label)
    supplement(opt,out/"followup",paths,controls,ledger)
    index(out)
    print("J and K release",digest(out/"SHA256SUMS"))


if __name__=="__main__":
    ap=ArgumentParser(description=__doc__)
    for name in ("study","repeat","post","output"):
        ap.add_argument(name,type=Path)
    main(ap.parse_args())
