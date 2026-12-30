"""Prospective audit of real pass invocations inside the Clang driver.

Inspect whole integer functions. Use the compiler's ordinary LLVM bitcode
output to check the effect of diagnostics. No upstream process is run.
"""
from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import csv
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import resource
import subprocess
import tempfile

from . import cfg
from .extract import command, fingerprint, lines, opt
from .fetch import HERE, load, materialize
from .ir import Skip, functions, need, project_source
from .path_study import NAME, size
from .publish_e import skeleton
from .roundtrip import isolate, NAME as SYMBOL
from .trace_proof import typed
from .typed import LLVM, check
from .whole import FLAGS
from .wide import translate

PASSES = "sroa,early-cse,instcombine,simplifycfg,reassociate"
LABELS = {"SROAPass", "EarlyCSEPass", "InstCombinePass", "SimplifyCFGPass", "ReassociatePass"}
HEADER = re.compile(rb"^; \*\*\* IR Dump (Before|After) (\w+) on ([-A-Za-z_.$0-9]+) \*\*\*\n", re.M)
PINS = {"ranking-L.csv":"7c433e13744998668bda09d9702bb3f56b0f75056908cfdb3bacdfab99748616",
        "prior-L.csv":"3fb2581fea994d0cfae7f149e69ec8a51c1fcef2a7eacc5137c74cc4cbd36330",
        "sources-L.json":"2e3ce57166439c12f4e9c6cff9a884123b9d58372705da7d233bbadaeaf8f02e",
        "topics-L.csv":"4a3c772e806c84ca0dc742413dada0a02d52b50e7e3524252a5bf8a166fe6fc3"}
LIST = "370e02da8634f1f7a3b850901c659f3f4198a08a2e6d3b2bf6a5e72ff6811c85"
FIELDS = ("id pair graph wave project unit symbol file line kind pass_name occurrence "
          "survives blocks target_blocks instructions after dynamic target_dynamic flags "
          "left_ops right_ops inputs lhs rhs first second src tgt old_file old_side old_form decision").split()


def digest(data):
    return sha256(data).hexdigest()


def csv_rows(file):
    with file.open(encoding="utf8") as fp:
        return list(csv.DictReader(fp))


def manifest():
    for f,h in PINS.items():
        check(digest((HERE/f).read_bytes())==h,"manifest changed")
    items = load(HERE/"sources-L.json")
    catalog = csv_rows(HERE/"topics-L.csv")
    owners = {r["repo"].split("/")[0].casefold() for r in catalog}
    earlier = {r["repo"].split("/")[0].casefold() for t in ("pilot",*"ABCDEFGHIJK")
               for r in load(HERE/("sources-"+t+".json"))}
    from .sample_l import matched
    columns=("topic","rank","repo","stars","kib")
    ranked=list(matched(csv_rows(HERE/"ranking-L.csv"),earlier))
    check([[r[k] for k in columns]for r in ranked]==[[r[k] for k in columns]for r in catalog],
          "different sample from ranking")
    check(len(owners)==len(catalog)==100 and not owners&earlier,"owner exclusion")
    check([(r["project"],r["repo"],r["revision"],int(r["selected"])) for r in catalog
           if int(r["selected"])]==[(t["id"],t["repo"],t["rev"],len(t["files"]))for t in items],"sample")
    names = []
    for t in items:
        check(1<=len(t["files"])<=256 and t["files"]==sorted(set(t["files"])),"unit list")
        for name in t["files"]:
            check(re.fullmatch(r"[-A-Za-z0-9_+./]+\.c",name)
                  and not name.startswith(("/","-")) and ".." not in name.split("/"),"unsafe path")
            names.append(t["id"]+"/"+name+"\n")
    check(len(names)==3391 and digest("".join(names).encode())==LIST,"inventory")
    return items


def prior():
    unit_files = ["paths","holdout-G/paths","holdout-H/paths","holdout-I/paths","holdout-JK/first"]
    units = {r["sha256"] for s in unit_files for r in csv_rows(HERE/s/"units.csv")}
    old = HERE/"holdout-JK"
    labels = csv_rows(old/"followup/history/earlier.csv")
    new = csv_rows(old/"followup/history/matches.csv")
    words = {r["word"] for r in labels}|{r[s] for r in new for s in ("left","right")}
    forms = {r["form"] for r in labels}|{r[s] for r in new for s in ("first","second")}
    paths = {r["pair"] for r in csv_rows(HERE/"prior-J.csv") if r["stratum"]=="paths"}
    for s in ("first/paths","first","followup/wide"):
        paths.update(r["pair"] for r in csv_rows(old/s/"ledger.csv"))
    for r in csv_rows(HERE/"prior-L.csv"):
        paths.add(r["pair"])
        words.update((r["lhs"],r["rhs"]))
        forms.update((r["first"],r["second"]))
    return units,words,forms,paths


def pairs(data):
    """Require adjacent, matching Before and After records for every invocation."""
    cuts = list(HEADER.finditer(data))
    need(data.count(b"*** IR Dump ")==len(cuts) and len(cuts)%2==0,"diagnostics")
    need(not (data[:cuts[0].start()] if cuts else data).strip(),"diagnostics")
    calls = Counter()
    for i in range(0,len(cuts),2):
        a,b = cuts[i:i+2]
        need(a[1]==b"Before" and b[1]==b"After" and a[2]==b[2],"pass pairing")
        tag,sym = a[2].decode(),a[3].decode()
        need(tag in LABELS and sym==b[3].decode(),"pass name")
        end = cuts[i+2].start() if i+2<len(cuts) else len(data)
        calls[sym,tag]+=1
        yield tag,sym,calls[sym,tag],data[a.end():b.start()],data[b.end():end]


def read_body(blob,sym):
    # Debug locations and comments are outside the arithmetic language.
    items = functions(blob.decode("utf8"))
    need(list(items)==[sym],"dumped function")
    return items[sym]


def candidate(name,body):
    origin,head,instructions = body
    return (project_source(name,origin) and re.search(r" i[0-9]+ @[-A-Za-z0-9_.$]+\(",head)
            and any(re.search(r" = lshr (?:exact )?i\d+ [^,]+, %",s) for s in instructions))


def checked(body,lib,folder):
    flow = cfg.parse(body)
    data = isolate(body,flow).encode("ascii")
    # opt verifies the isolated definition and gives any unnamed values
    # explicit names. Accept only an identical graph including flags.
    ir = opt(data,folder,NAME)
    other = cfg.parse(functions(ir.decode())[SYMBOL])
    check(flow.key()==other.key(),"renaming changed an operation")
    with lib.read(ir) as m:
        cfg.crosscheck(lib,m,SYMBOL,other)
    value = translate(flow)
    check(value==translate(other),"translation changed under naming")
    return flow,value,data


def run_driver(root,item,name,targets):
    # -filter-print-funcs also filters the textual IR writer. Use bitcode
    # for BOTH compilations to require the entire module byte for byte.
    env = ["--sysroot="+os.environ["SYSROOT"]] if os.getenv("SYSROOT") else []
    flags = ["-c" if a=="-S" else a for a in FLAGS]
    args = ["clang-18",*env,*flags,*item["args"],name,"-o","-"]
    plain = command(args,None,root)
    need(plain.startswith(b"BC\xc0\xde"),"bitcode")
    more = ["-print-before="+PASSES,"-print-after="+PASSES,
            "-filter-print-funcs="+",".join(sorted(targets))]
    with tempfile.TemporaryFile() as fp:
        t = subprocess.run([*args,*(v for a in more for v in ("-mllvm",a))],stdout=subprocess.PIPE,
                           stderr=fp,cwd=root,timeout=180)
        need(t.returncode==0,"instrument")
        need(t.stdout==plain,"different_bitcode")
        need(fp.tell()<=128<<20,"report_size")
        fp.seek(0)
        dump = fp.read()
    return digest(plain),functions(opt(plain,root,NAME).decode()),dump

def reason(exc):
    if isinstance(exc,subprocess.TimeoutExpired):
        return "timeout"
    if isinstance(exc,UnicodeError):
        return "encoding"
    key = str(exc).split(":")[0]
    check(re.fullmatch(r"[a-zA-Z_ ]{1,50}",key),"unclassified exception")
    return key.replace(" ","_")


def unit(job):
    wave,item,base,name,modules = job
    resource.setrlimit(resource.RLIMIT_CORE,(0,0))
    resource.setrlimit(resource.RLIMIT_FSIZE,(192<<20,192<<20))
    resource.setrlimit(resource.RLIMIT_AS,(5<<30,5<<30))
    root = base/item["id"]
    counts = Counter()
    status = dict(wave=wave,project=item["id"],unit=name,sha256="",bc="",dump="",counts=counts)
    if not (root/name).is_file():
        counts["missing"]=1
        return status,[]
    status["sha256"]=digest((root/name).read_bytes())
    env = ["--sysroot="+os.environ["SYSROOT"]] if os.getenv("SYSROOT") else []
    try:
        raw = command(["clang-18",*env,*FLAGS,"-Xclang","-disable-llvm-passes",
                       *item["args"],name,"-o","-"],None,root)
        counts["compiled"]=1
        if b"lshr " not in raw:
            return status,[]
        definitions = functions(raw.decode())
        names = {n for n,b in definitions.items() if candidate(n,b)}
        counts["candidates"]=len(names)
        if not names:
            return status,[]
        status["bc"],final,dump = run_driver(root,item,name,names)
        status["dump"]=digest(dump)
        events=list(pairs(dump))
        need(all(e[1] in names for e in events),"extra function")
        counts.update(instrumented=1,events=len(events),recorded=len({e[1] for e in events}))
    except (Skip,subprocess.TimeoutExpired,UnicodeError) as exc:
        counts["unit_"+reason(exc)]+=1
        return status,[]
    lib=LLVM()
    found,first,sampled=[],set(),set()

    def save(sym,tag,index,kind,left,right):
        a,p,u=left
        b,q,v=right
        need(a.key()[:2]==b.key()[:2],"signature_change")
        need(a.key()!=b.key(),"unchanged")
        need(p!=q,"same_query")
        loc=dict(project=item["id"],wave=wave,unit=name,symbol=sym,
                 file=definitions[sym][0][0],line=definitions[sym][0][1],
                 kind=kind,pass_name=tag,occurrence=index)
        digest_pair=fingerprint(p,q)
        graph=fingerprint(a.key(),b.key())
        key=fingerprint("driver-v1",loc,graph)
        fields=dict(id=key,pair=digest_pair,graph=graph,**loc,
                    survives=int(sym in final),blocks=len(a.blocks),target_blocks=len(b.blocks),
                    instructions=size(a),after=size(b),dynamic=a.dynamic(),target_dynamic=b.dynamic(),
                    flags=sum(len(ins.flags) for f in (a,b) for block in f.blocks for _,ins in block.ops),
                    inputs=len(a.inputs),left_ops=len(p["ops"]),right_ops=len(q["ops"]),
                    lhs=fingerprint(p),rhs=fingerprint(q),
                    first=fingerprint(skeleton(typed(p))),second=fingerprint(skeleton(typed(q))),
                    src=digest(u),tgt=digest(v))
        for suffix,data in (("src",u),("direct",v)):
            with (modules/(key+"-"+suffix+".ll")).open("xb") as fp:
                fp.write(data)
        found.append(dict(fields,track="direct",function=SYMBOL,module=key,left=p,right=q))
        counts[kind+"_changed"]+=1

    for tag,sym,index,original,changed in events:
        if tag=="SROAPass" and sym not in first:
            first.add(sym)
            try:
                src=checked(read_body(changed,sym),lib,root)
                need(src[0].dynamic(),"no_shift")
                counts["early"]+=1
                need(sym in final,"absent")
                save(sym,tag,index,"driver",src,checked(final[sym],lib,root))
            except (Skip,subprocess.TimeoutExpired,UnicodeError) as exc:
                counts["driver_"+reason(exc)]+=1
        try:
            a=read_body(original,sym)
            b=read_body(changed,sym)
            need(a[2]!=b[2],"unchanged_text")
            need(cfg.parse(a).dynamic(),"no_shift")
            left=checked(a,lib,root)
            sampled.add(sym)
            save(sym,tag,index,"pass",left,checked(b,lib,root))
        except (Skip,subprocess.TimeoutExpired,UnicodeError) as exc:
            counts["pass_"+reason(exc)]+=1
    counts.update(first_sroa=len(first),changed_sources=len(sampled))
    return status,found


def select(rows,units,previous):
    files,words,forms,old=previous
    seen=set()
    for r in sorted(rows,key=lambda v:(v["kind"]!="driver",v["id"])):
        pair=r["pair"]
        r.update(old_file=int(units[r["project"],r["unit"]] in files),
                 old_side=int(r["lhs"] in words or r["rhs"] in words),
                 old_form=int(r["first"] in forms or r["second"] in forms))
        if r["old_file"]:
            outcome="file"
        elif pair in old:
            outcome="previous"
        elif pair in seen:
            outcome="duplicate"
        else:
            outcome="keep"
            seen.add(pair)
        r["decision"]=outcome
    return sorted(rows,key=lambda r:r["id"])


def run(root,out,tasks,jobs,previous):
    modules=out/"modules"
    modules.mkdir(parents=True,exist_ok=False)
    units,records=[],[]
    for tool in ("clang-18","opt-18"):
        check("18.1.3" in subprocess.check_output([tool,"--version"],text=True).splitlines()[0],tool)
    with ProcessPoolExecutor(jobs) as pool:
        for i,(u,rows) in enumerate(pool.map(unit,[(*t,modules) for t in tasks]),1):
            units.append(u)
            records.extend(rows)
            if i%200==0:
                print(i,len(records),flush=True)
    check(len({r["id"] for r in records})==len(records),"repeated record")
    lookup={(r["project"],r["unit"]):r["sha256"] for r in units}
    check(len(lookup)==len(tasks),"unit count")
    ledger=select(records,lookup,previous)
    kept=[r for r in ledger if r["decision"]=="keep"]
    for u in units:
        u["old_file"]=int(u["sha256"] in previous[0])
    lines(out/"units.jsonl",units)
    lines(out/"ledger.jsonl",({k:r[k]for k in FIELDS}for r in ledger))
    lines(out/"inputs.jsonl",kept)
    lines(out/"terms.jsonl",(dict(id=t["id"],flags=0,lhs=typed(t["left"]),rhs=typed(t["right"])) for t in kept))
    print(sum((u["counts"] for u in units),Counter()))
    print(Counter((r["kind"],r["decision"]) for r in ledger))


def get(root,items):
    folder=root/"sourcesL"
    folder.mkdir(parents=True,exist_ok=True)
    log=folder/"archives.jsonl"
    previous={r["project"]:r for r in map(json.loads,log.read_text().splitlines())} if log.is_file() else {}
    with log.open("a",encoding="ascii") as fp:
        for item in items:
            key=item["id"]
            if key in previous:
                check(previous[key]["rev"]==item["rev"] and (folder/key).is_dir(),"archive log")
                continue
            result=materialize(item,folder)
            print(json.dumps(result,sort_keys=True),file=fp,flush=True)
            print(key,result["files"],flush=True)


if __name__=="__main__":
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("root",type=Path)
    parser.add_argument("--jobs",type=int,default=4)
    parser.add_argument("--fetch",action="store_true")
    opts=parser.parse_args()
    root=opts.root.resolve()
    items=manifest()
    if opts.fetch:
        get(root,items)
    else:
        names=[("L",item,root/"sourcesL",name)for item in items for name in item["files"]]
        run(root,root/"stages",names,opts.jobs,prior())
