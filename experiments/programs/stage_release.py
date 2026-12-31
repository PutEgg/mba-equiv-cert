"""Export the L experiment by checked coordinates, identifiers and numbers only."""
from argparse import ArgumentParser
from hashlib import sha256
from collections import Counter
from pathlib import Path
import re

from . import observations, observed_law, stage_clock, stage_cvp, stage_history, stage_kernel, stage_law
from .projected_law import compute
from .kernel import audit
from .rescue_stages import DETAIL, SCORE
from .reuse_law import summarize
from .extract import fingerprint
from .locked_release import ORDER, bind, export
from .paired import table
from .publish import check_sha, digest, index, integers, lean, read, require, safe_name, write
from .publish_checks import export_tv
from .publish_e import numeric, skeleton
from .roundtrip import KINDS
from .stages import FIELDS, manifest, prior, select
from .trace_proof import typed
from .transfer import METRICS

COLUMNS = "id pair wave plan status tries method split proof bytes us".split()+METRICS
PILOT = [("edax", "src/board.c"), ("lizard", "lib/lizard_compress.c"),
         ("jxr", "image/encode/strPredQuantEnc.c")]


def sources(folder, out):
    items = manifest()
    a = read(folder/"sourcesL/archives.jsonl")
    require([(r["project"], r["rev"]) for r in a] == [(t["id"], t["rev"]) for t in items], "archives")
    for t in a:
        check_sha(t["sha256"])
        integers(t["files"])
    write(out, "archives", "project rev files sha256".split(), a)
    return [(t["id"], n) for t in items for n in t["files"]]


def inventory(folder, root, out, pilot):
    expected = PILOT if pilot else sources(folder, out)
    u = read(root/"units.jsonl")
    require([(r["project"], r["unit"]) for r in u] == expected, "unit inventory")
    before = [set() for _ in range(4)] if pilot else prior()
    loc = "wave project unit sha256 bc dump old_file".split()
    cols = sorted({k for r in u for k in r["counts"]})
    require(all(re.fullmatch("[a-z_0-9]+", k) for k in cols) and not set(loc)&set(cols), "counters")
    data = []
    lookup = {}
    for r in u:
        require(r["wave"] == ("J" if pilot else "L"), "cohort")
        for k in loc[:3]:
            safe_name(r[k])
        for k in loc[3:6]:
            if r[k]:
                check_sha(r[k])
        require(bool(r["sha256"]) != bool(r["counts"].get("missing", 0)), "unit digest")
        require(r["old_file"] == int(r["sha256"] in before[0]), "unit history")
        integers(*r["counts"].values())
        data.append({k:r[k] for k in loc} | {k:r["counts"].get(k, 0) for k in cols})
        lookup[r["project"], r["unit"]] = r["sha256"]
    write(out, "units", loc+cols, data)
    ledger = read(root/"ledger.jsonl")
    require(select([r.copy() for r in ledger], lookup, before) == ledger, "selection")
    require(len({r["id"] for r in ledger}) == len(ledger), "duplicate id")
    for r in ledger:
        require(r.keys() == set(FIELDS), "ledger fields")
        for k, v in r.items():
            if k in ("id","pair","graph","src","tgt","lhs","rhs","first","second"):
                check_sha(v)
            elif k in ("wave","project","unit","symbol","file","kind","pass_name","decision"):
                safe_name(v)
            else:
                integers(v)
        coords = {k:r[k] for k in "project wave unit symbol file line kind pass_name occurrence".split()}
        require(fingerprint("driver-v1", coords, r["graph"]) == r["id"], "record id")
        for side, label in [("src","src"), ("direct","tgt")]:
            require(digest(root/"modules"/(r["id"]+"-"+side+".ll")) == r[label], "input module")
    write(out, "ledger", FIELDS, ledger)
    locations = []
    for f in ("units","ledger","inputs","terms"):
        path = root/(f+".jsonl")
        locations.append(dict(kind=f, sha256=digest(path), size=path.stat().st_size))
    write(out, "selection", ["kind","sha256","size"], locations)
    chosen = [r for r in ledger if r["decision"]=="keep"]
    inputs, terms = (read(root/(f+".jsonl")) for f in ("inputs","terms"))
    for r, t, z in zip(chosen, inputs, terms, strict=True):
        require({k:t[k] for k in FIELDS} == r and z["id"] == t["id"], "case join")
        require(t["pair"] == fingerprint(t["left"],t["right"]), "pair id")
        for side, word, shape in (("left","lhs","first"),("right","rhs","second")):
            v = typed(t[side])
            require(fingerprint(v) == fingerprint(z[word]) and fingerprint(t[side]) == t[word] and
                    fingerprint(skeleton(v)) == t[shape], "statement")
    return {r["id"]:r for r in inputs}


def transfer(out, root, label, cases):
    folder = root/label
    entries = table(folder/"transfer.csv")
    accepted = {}
    for r,t in zip(entries, cases.values(), strict=True):
        require(list(r) == COLUMNS, "transfer columns")
        require(all(r[k] == t[k] for k in ("id","pair","wave")), "transfer id")
        check_sha(r["id"],r["pair"])
        safe_name(r["wave"])
        require(r["plan"] in ("direct","assist","unit","product","count"), "method")
        require(r["status"] in ("verified","rejected","timeout","process","empty","size",
                                "budget","inapplicable","loose"), "result")
        require(all(k in ("verified","rejected","timeout","process","LooseBound","Empty",
                          "Limit","LayerLimit","TimeoutError","MemoryError","RecursionError")
                    for k in r["tries"].split()), "attempts")
        for k in ("method","split","bytes","us",*METRICS):
            require(re.fullmatch("-?[0-9]+",r[k]), "number")
        if r["proof"]:
            check_sha(r["proof"])
            path = folder/(r["id"]+".jsonl")
            bind(path,r,t,"proof")
            require(path.stat().st_size == int(r["bytes"]) and r["status"] == "verified",
                    "transfer certificate")
            w,a,b,c,lo,hi,u,v,m,x,y = (int(r[k]) for k in METRICS)
            require(0 < min(a,b) <= max(a,b) <= lo <= hi <= c <= a+b and
                    hi <= min(a+u,b+v) <= max(a+u,b+v) <= c and
                    c <= m <= w*c and max(x,y) <= m <= x+y, "invalid bounds")
            accepted[t["id"],label] = r["proof"]
        else:
            require(r["status"] != "verified" and not int(r["bytes"]) and
                    all(r[k] == "-1" for k in METRICS), "missing certificate")
    write(out, label, COLUMNS, entries)
    return accepted


def results(out,root,cases,wave):
    want = Counter(cases.keys())
    require(want, "empty suite")
    lean(out, [root/"typed"])
    for name, fields, path in [
        ("alive","id src tgt status us","alive"),
        ("full","id status reason us nodes order split proof python js","full/status"),
        ("solver","id status live live_us unequal unequal_us unsafe unsafe_us","full/z3")]:
        numeric(out, name, fields, read(root/(path+".jsonl")))
    for tag in ("lean","full","solver","alive"):
        require(Counter(r["id"] for r in table(out/(tag+".csv"))) == want, "missing "+tag)
    for r in table(out/"alive.csv"):
        t = cases[r["id"]]
        require((t["src"],t["tgt"]) == (r["src"],r["tgt"]), "validation pair")
        if r["status"] == "proved":
            log = (root/"logs"/(r["id"]+".txt")).read_text("utf8")
            require("Transformation seems to be correct!" in log and "ERROR:" not in log, "Alive2")
    export_tv(root/"regenerated",out,waves=wave,allow_timeout=True)
    seen = Counter()
    for r in table(out/"roundtrip.csv"):
        t = cases[r["id"]]
        require(r["query"] == t["pair"] and r["module"] == t["src" if r["side"]=="left" else "tgt"],
                "translation pair")
        seen[r["id"],r["side"],r["kind"]] += 1
    require(seen == Counter((k,s,m) for k in cases for s in ("left","right") for m in KINDS), "translation set")
    proof = {}
    for tag, sub, src, cols in [("orders","compare","results",ORDER),("cones","cones","cones",None)]:
        rows = export(root/sub/(src+".csv"),out,tag,cols)
        modes = ("raw","masked","short") if tag=="orders" else ("cones",)
        require(Counter((r["id"],r.get("mode",tag)) for r in rows) ==
                Counter((k,m) for k in cases for m in modes), "comparisons")
        for r in rows:
            k = r["id"]
            require(r["pair"]==cases[k]["pair"] and r["wave"]==wave and
                    bool(r["proof"])==(r.get("status",r.get("result"))=="verified"), "statement")
            if r["proof"]:
                mode = r.get("mode",tag)
                file = k+("-"+mode if mode!="cones" else "")+".jsonl"
                bind(root/sub/file,r,cases[k],"proof")
                proof[k,mode] = r["proof"]
    for label in ("transfer","assisted"):
        proof.update(transfer(out,root,label,cases))
    for r in export(root/"negative.csv",out,"negative"):
        require(proof.pop((r["id"],r["route"])) == r["proof"] and r["pair"] == cases[r["id"]]["pair"],
                "misbound replay")
        require([r[k] for k in ("python","js","negative1","negative2")] == ["1","1","2","2"], "replay")
    require(not proof, "incomplete replay")


def trial(folder,out,pilot=False):
    out.mkdir()
    root = folder/"stages"
    cases = inventory(folder,root,out,pilot)
    results(out,root,cases,"J" if pilot else "L")
    print(out.name,len(cases),"pairs")
    return cases


def repeat(out):
    p,q = out/"first",out/"repeat"
    require({f.name for f in p.iterdir()}=={f.name for f in q.iterdir()},"missing rerun")
    diff=[]
    for f in sorted(p.iterdir()):
        g=q/f.name
        if digest(f)==digest(g):
            continue
        for a,b in zip(table(f),table(g),strict=True):
            require(a.keys()==b.keys(),"columns")
            for k,v in a.items():
                if b[k]==v or k=="us" or k.endswith("_us"):
                    continue
                if f.stem=="units" and k=="bc":
                    require(not int(a.get("driver_changed",0)) and not int(a.get("pass_changed",0)),
                            "bitcode changed on a scored unit")
                    diff.append((a["project"],a["unit"]))
                else:
                    require(f.stem=="selection" and a["kind"]=="units" and k=="sha256",
                            "unexpected repeat change in "+str(f)+"/"+k)
    return diff


def checked(folder,name,fields,hashes,*,coords=(),kinds=()):
    rows=table(folder/(name+".csv"))
    require(rows and list(rows[0])==fields,"fields for "+name)
    for r in rows:
        for k,v in r.items():
            if k in hashes:
                check_sha(v)
            elif k in coords:
                safe_name(v)
            elif k=="kind":
                require(v in kinds,"invalid method")
            else:
                require(re.fullmatch("[0-9]+",v),"invalid integer "+name+"/"+k)
    return rows


def poststudy(a,args,changes):
    out=args.output/"followup"
    out.mkdir()
    history=args.post/"history"
    rows=checked(args.post/"clock","clock",stage_clock.FIELDS,
                 ("bitcode","text","normalized"),coords=("project","unit"))
    require(Counter((r["project"],r["unit"]) for r in rows)==Counter(changes*4),"unexplained clock")
    write(out,"clock",stage_clock.FIELDS,rows)
    export(history/"files.csv",out,"files")
    items=checked(history,"body",stage_history.COLUMNS,{"id","pair","origin","exact","renamed","erased"})
    require([r["pair"] for r in items]==[r["pair"]for r in a.values()],"history pair keys")
    write(out,"body",stage_history.COLUMNS,items)
    rows=checked(history,"history",stage_history.OVERLAP,{"id"},coords={"wave"})
    require(Counter((r["wave"],r["id"]) for r in rows)==Counter((w,u) for w in "ABCDEFGHIJK" for u in a),
            "earlier inventories")
    write(out,"history",stage_history.OVERLAP,rows)
    done={}
    for label in ("transfer","assisted"):
        for r in table(args.output/"first"/(label+".csv")):
            if r["proof"]:
                done.setdefault(r["id"],r)
    for name,header in [("factor",DETAIL),("traces",SCORE)]:
        rows=checked(args.extra,name,header.split(),{"id","pair","proof"},kinds={"factor","lift","free","low_six"})
        for r in rows:
            u=r["id"]
            require(u not in done and r["negative1"]==r["negative2"]=="2","recovery")
            bind(args.extra/name/(u+".jsonl"),r,a[u],"proof")
            if name=="traces":
                done[u]=r
        write(out,name,header.split(),rows)
    require(a.keys()==done.keys(),"unresolved transfer")
    selected={k for k,r in done.items() if int(r["joint"])>max(int(r["source"]),int(r["target"]))}
    for name,fields in (("weights",stage_law.COLUMNS),("counts",stage_law.CHECKS)):
        rows=checked(args.law,name,fields,{"id","pair"})
        require({r["id"] for r in rows}==selected and all(r["pair"]==a[r["id"]]["pair"] for r in rows),
                "law selection")
        write(out,name,fields,rows)
    require(summarize(out/"weights.csv").keys()==selected,"law")
    return out


def more(a,args,out):
    root=args.study/"stages"
    obs=args.observations
    law=args.guarded
    header=observations.HEADER.split()
    rows=checked(obs,"observations",header,{"id","pair","augmented","columns","proof"},
                 kinds=observations.KINDS)
    require(Counter((r["id"],r["kind"]) for r in rows)==
            Counter((k,v)for k in a for v in observations.KINDS),"observation coverage")
    gaps=set()
    for r in rows:
        u=r["id"]
        file=obs/r["kind"]/(u+".jsonl")
        p,q,cols=observations.expand(root,a[u],r["kind"])
        require(digest(file)==r["proof"] and file.stat().st_size==int(r["size"]),"observed proof")
        msg,=read(file)
        require((msg["left"],msg["right"],msg["columns"])==(p,q,cols),"observations")
        require((fingerprint(p,q),fingerprint(cols),a[u]["pair"])==
                (r["augmented"],r["columns"],r["pair"]),"projection id")
        require(r["negative1"]==r["negative2"]==r["mutated"]=="2","controls")
        if r["kind"]=="guarded" and int(r["joint"])>max(int(r["source"]),int(r["target"])):
            gaps.add(u)
    write(out,"observations",header,rows)
    for name,fields in (("classes",observed_law.FIELDS),("support",SCORE.split()),
                        ("projections",observed_law.SUMMARY)):
        rows=checked(law,name,fields,{"id","pair","samples","proof"},kinds={"guarded"})
        require({r["id"] for r in rows}==gaps,"guarded inclusion")
        for r in rows:
            require(r["pair"]==a[r["id"]]["pair"],"guarded original")
            if name=="support":
                file=law/"support"/(r["id"]+".jsonl")
                require(digest(file)==r["proof"] and file.stat().st_size==int(r["size"]),"support")
                v,=read(file)
                p,=read(obs/"guarded"/file.name)
                require(all(v[k]==p[k] for k in ("left","right","columns")) and
                        r["lower"]==r["shared"] and r["negative1"]==r["negative2"]=="2",
                        "rebound support")
        write(out,name,fields,rows)
    claims=compute(out/"classes.csv")
    write(out,"retention",list(claims[0]),claims)
    for name,fields in (("trajectory",stage_cvp.STEPS),("activation",stage_cvp.FIELDS)):
        rows=checked(args.cvp,name,fields,{"id","bitcode","report","lhs","rhs"},coords={"pass_name"})
        require({r["id"] for r in rows}=={u for u in a if a[u]["kind"]=="driver"},"driver identity")
        write(out,name,fields,rows)
    proofs=table(args.kernel/"proofs.csv")
    fields="group id flags kernel cases payload original statement proof axioms".split()
    require(len(proofs)==len(a),"kernel count")
    for job,r in zip(stage_kernel.jobs(root,args.kernel),proofs,strict=True):
        _,_,grp,uid,original,code,_,_,pair=job
        header=original[original.index("theorem "):original.index("  bv_decide (config")]
        require(list(r)==fields and r["id"]==uid and r["group"]==grp and r["payload"]==pair and
                r["flags"]==r["cases"]=="0" and r["kernel"]=="1","kernel statement")
        require(digest(root/"typed"/("Check"+uid+".lean"))==r["original"] and
                sha256(header.encode()).hexdigest()==r["statement"] and
                sha256(code.encode()).hexdigest()==r["proof"],"kernel digest")
        stem=args.kernel/("whole_"+uid)
        require(digest(stem.with_suffix(".lean"))==r["proof"],"missing kernel source")
        axioms=audit(stem.name,stem.with_suffix(".log").read_text("utf8"))
        require(axioms==r["axioms"].split(),"axioms")
    write(out,"kernel",fields,proofs)


def main(args):
    out = args.output
    out.mkdir(parents=True,exist_ok=False)
    a = trial(args.study,out/"first")
    b = trial(args.repeat,out/"repeat")
    require(a==b, "selection changed")
    changes=repeat(out)
    trial(args.pilot,out/"pilot",True)
    sub = out/"development"
    sub.mkdir()
    data = [t for folder in args.inputs for t in read(folder/"inputs.jsonl")]
    cases = {r["id"]:r for r in data}
    require(len(cases)==len(data)==71, "development corpus")
    for label in ("direct","assisted"):
        transfer(sub,args.development,label,cases)
    more(a,args,poststudy(a,args,changes))
    index(out)
    print("Numerical archive",digest(out/"SHA256SUMS"))


if __name__=="__main__":
    ap = ArgumentParser(description=__doc__)
    for arg in ("study","repeat","pilot","development","post","extra","law",
                "observations","guarded","cvp","kernel","output"):
        ap.add_argument(arg,type=Path)
    ap.add_argument("inputs",type=Path,nargs=5)
    main(ap.parse_args())
