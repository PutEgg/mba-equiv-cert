"""Whole functions at two ordinary Clang milestones. No upstream builds.

The last sighting is used only if a symbol disappeared. Signedness
controls refer to actual individual IR sites at either endpoint, even
when the function did not change during optimization.
"""
from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import gzip
import json
import os
from pathlib import Path
import re
import resource
import subprocess

from .bodies import site
from .extract import command, fingerprint, lines
from .fetch import HERE, materialize
from .ir import functions, need, Skip
from .path_study import size
from .publish_e import skeleton
from .roundtrip import NAME as SYMBOL
from .sample_m import manifest, table
from .stages import (FLAGS, LLVM, candidate, checked, digest, pairs, prior, read_body,
                     reason, run_driver)
from .trace_proof import typed
from .typed import check

KIND = ("driver","last","end","start")
FIELDS = ("id pair wave project unit symbol file line kind index site survives steps "
          "blocks target_blocks instructions after dynamic target_dynamic flags "
          "left_ops right_ops inputs graph lhs rhs first second src tgt "
          "old_file old_side old_form decision").split()


def history():
    files,words,forms,keys=prior()
    # Include historical ledgers even where an older schema hashes
    # a different serialization. Such keys cannot detect semantic clones.
    older=[HERE/"results",*(HERE/("holdout-"+w) for w in "EFGHI")]
    for root in older:
        for file in sorted(root.rglob("units.csv")):
            files.update(r["sha256"] for r in table(file) if r.get("sha256"))
        for file in sorted(root.rglob("ledger.jsonl.gz")):
            with gzip.open(file,"rt",encoding="ascii") as src:
                keys.update(json.loads(line)["pair"] for line in src)
        for file in sorted(root.rglob("ledger.csv")):
            keys.update(r["pair"] for r in table(file))
    for path in ("holdout-L/first","holdout-L/pilot"):
        for r in table(HERE/path/"units.csv"):
            if r["sha256"]:
                files.add(r["sha256"])
        for r in table(HERE/path/"ledger.csv"):
            words.update((r["lhs"],r["rhs"]))
            forms.update((r["first"],r["second"]))
            keys.add(r["pair"])
    for folder in ("paths","holdout-G/paths","holdout-H/paths","holdout-H/inline",
                   "holdout-I","holdout-I/paths","holdout-JK/first","holdout-JK/first/paths",
                   "holdout-JK/followup/wide"):
        keys.update(r["pair"]for r in table(HERE/folder/"ledger.csv"))
    keys.update(r["pair"] for r in table(HERE/"prior-J.csv"))
    for r in table(HERE/"prior-M.csv"):
        keys.add(r["pair"])
        words.update((r["lhs"],r["rhs"]))
        forms.update((r["first"],r["second"]))
    return files,words,forms,keys


def archive(root):
    out=root/"sourcesM"
    out.mkdir(exist_ok=True,parents=True)
    log=out/"archives.jsonl"
    done=[json.loads(x)for x in log.read_text().splitlines()] if log.is_file() else []
    jobs=manifest()
    for t,r in zip(jobs[:len(done)],done,strict=True):
        check((t["id"],t["rev"])==(r["project"],r["rev"]) and (out/t["id"]).is_dir(),"archive log")
    with log.open("a",encoding="ascii") as f:
        for t in jobs[len(done):]:
            r=materialize(t,out)
            print(json.dumps(r,sort_keys=True),file=f,flush=True)
            print(t["id"],r["files"],flush=True)


def mutate(before,index,lib,root):
    graph,_,body=before
    names=[name for b in graph.blocks for name,z in b.ops
           if z.op=="lshr" and z.args[1].startswith("%")]
    key=names[index]
    pattern="^"+re.escape(key)+" = lshr "
    text,count=re.subn(pattern,lambda _:key+" = ashr ",body.decode(),flags=re.M)
    check(count==1,"unique site")
    other=checked(functions(text)[SYMBOL],lib,root)
    check(other[2]==text.encode("ascii") and other[0].dynamic()+1==graph.dynamic(),"changed extra site")
    return other


def package(meta,left,right,path):
    a,p,x=left
    b,q,y=right
    need(a.key()[:2]==b.key()[:2],"signature_change")
    need(a.key()!=b.key(),"unchanged")
    need(p!=q,"same_query")
    graph=fingerprint(a.key(),b.key())
    uid=fingerprint("milestones",meta,graph)
    signed=meta["kind"] in ("start","end")
    rec=dict(meta,id=uid,graph=graph,pair=fingerprint(p,q),site=site(p,q) if signed else -1,
             blocks=len(a.blocks),target_blocks=len(b.blocks),instructions=size(a),after=size(b),
             dynamic=a.dynamic(),target_dynamic=b.dynamic(),inputs=len(a.inputs),
             flags=sum(len(z.flags) for f in (a,b) for t in f.blocks for _,z in t.ops),
             left_ops=len(p["ops"]),right_ops=len(q["ops"]),
             lhs=fingerprint(p),rhs=fingerprint(q),
             first=fingerprint(skeleton(typed(p))),second=fingerprint(skeleton(typed(q))),
             src=digest(x),tgt=digest(y))
    for suffix,bytes_ in (("src",x),("direct",y)):
        with (path/(uid+"-"+suffix+".ll")).open("xb") as f:
            f.write(bytes_)
    return dict(rec,track="direct",function=SYMBOL,module=uid,left=p,right=q)


def unit(job):
    wave,item,base,name,modules=job
    resource.setrlimit(resource.RLIMIT_CORE,(0,0))
    resource.setrlimit(resource.RLIMIT_FSIZE,(192<<20,192<<20))
    resource.setrlimit(resource.RLIMIT_AS,(5<<30,5<<30))
    root=base/item["id"]
    counts=Counter()
    info=dict(wave=wave,project=item["id"],unit=name,sha256="",bc="",dump="",counts=counts)
    if not (root/name).is_file():
        counts["missing"]=1
        return info,[]
    info["sha256"]=digest((root/name).read_bytes())
    env=["--sysroot="+os.environ["SYSROOT"]] if os.getenv("SYSROOT") else []
    names=set()
    origins={}
    for stage,extra in (("raw",["-Xclang","-disable-llvm-passes"]),("opt",[])):
        try:
            data=command(["clang-18",*env,*FLAGS,*extra,*item["args"],name,"-o","-"],None,root)
            counts[stage+"_compiled"]=1
            if b"lshr " not in data:
                continue
            defs=functions(data.decode())
            fresh={s for s,b in defs.items() if candidate(s,b)}
            counts[stage+"_candidates"]=len(fresh)
            names.update(fresh)
            for s in fresh:
                origins.setdefault(s,defs[s][0])
        except (Skip,subprocess.TimeoutExpired,UnicodeError) as exc:
            counts[stage+"_"+reason(exc)]+=1
    if not names:
        return info,[]
    counts["screened"]=len(names)
    try:
        info["bc"],final,dump=run_driver(root,item,name,names)
        info["dump"]=digest(dump)
        events=list(pairs(dump))
        need(all(s in names for _,s,_,_,_ in events),"unrequested definition")
    except (Skip,subprocess.TimeoutExpired,UnicodeError) as exc:
        counts["instrument_"+reason(exc)]+=1
        return info,[]
    counts.update(instrumented=1,events=len(events))
    cases=[]
    lib=LLVM()
    for sym in sorted(names):
        relevant=[e for e in events if e[1]==sym]
        first=next((e for e in relevant if e[0]=="SROAPass"),None)
        survives=sym in final
        counts["surviving_names"]+=int(survives)
        steps=len(relevant)
        attrs=dict(wave=wave,project=item["id"],unit=name,symbol=sym,file=origins[sym][0],
                   line=origins[sym][1],survives=int(survives),steps=steps)

        def controls(loc,src):
            for index in range(src[0].dynamic()):
                counts[loc+"_sites"]+=1
                try:
                    changed=mutate(src,index,lib,root)
                    cases.append(package(dict(attrs,kind=loc,index=index),src,changed,modules))
                    counts[loc+"_added"]+=1
                except (Skip,UnicodeError,subprocess.TimeoutExpired) as exc:
                    counts[loc+"_control_"+reason(exc)]+=1

        initial=end=None
        if survives:
            try:
                end=checked(final[sym],lib,root)
                counts["end_readable"]+=1
                if end[0].dynamic():
                    counts["end_dynamic"]+=1
                    controls("end",end)
            except (Skip,UnicodeError,subprocess.TimeoutExpired) as exc:
                counts["end_"+reason(exc)]+=1
        if first is None:
            counts["no_sroa"]+=1
            continue
        try:
            initial=checked(read_body(first[-1],sym),lib,root)
            need(initial[0].dynamic(),"no_shift")
        except (Skip,UnicodeError,subprocess.TimeoutExpired) as exc:
            counts["start_"+reason(exc)]+=1
            continue
        counts["start_dynamic"]+=1
        controls("start",initial)
        kind="driver" if survives else "last"
        counts[kind+"_attempted"]+=1
        try:
            if not survives:
                end=checked(read_body(relevant[-1][-1],sym),lib,root)
            need(end is not None,"unreadable")
            cases.append(package(dict(attrs,kind=kind,index=-1),initial,end,modules))
            counts[kind+"_added"]+=1
        except (Skip,UnicodeError,subprocess.TimeoutExpired) as exc:
            counts[kind+"_"+reason(exc)]+=1
    return info,cases


def select(rows,units,old):
    files,words,forms,keys=old
    seen=set()
    for r in sorted(rows,key=lambda x:(KIND.index(x["kind"]),x["id"])):
        r.update(old_file=int(units[r["project"],r["unit"]] in files),
                 old_side=int(r["lhs"] in words or r["rhs"] in words),
                 old_form=int(r["first"] in forms or r["second"] in forms))
        pair=r["pair"]
        # One directed word comparison, giving priority to the final bitcode.
        reason=("file" if r["old_file"] else "previous" if pair in keys else
                "duplicate" if pair in seen else "keep")
        if reason=="keep":
            seen.add(pair)
        r["decision"]=reason
    return sorted(rows,key=lambda r:r["id"])


def run(target,work,n,previous):
    path=target/"modules"
    path.mkdir(exist_ok=False,parents=True)
    for tool in ("clang-18","opt-18"):
        check("18.1.3" in subprocess.check_output([tool,"--version"],text=True).splitlines()[0],tool)
    units=[]
    data=[]
    with ProcessPoolExecutor(n) as pool:
        for j,(t,rows) in enumerate(pool.map(unit,((*row,path) for row in work)),1):
            units.append(t)
            data.extend(rows)
            if j%200==0:
                print(j,len(data),flush=True)
    lookup={(r["project"],r["unit"]):r["sha256"] for r in units}
    check(len(lookup)==len(work) and len({r["id"] for r in data})==len(data),"ambiguous records")
    ledger=select(data,lookup,previous)
    kept=[r for r in ledger if r["decision"]=="keep"]
    for t in units:
        t["old_file"]=int(t["sha256"] in previous[0])
    lines(target/"units.jsonl",units)
    lines(target/"ledger.jsonl",({k:r[k] for k in FIELDS}for r in ledger))
    lines(target/"inputs.jsonl",kept)
    for name,kinds in [("optim",("driver","last")),("signed",("end","start"))]:
        folder=target/name
        folder.mkdir()
        rows=[r for r in kept if r["kind"] in kinds]
        lines(folder/"inputs.jsonl",rows)
        lines(folder/"terms.jsonl",(dict(id=r["id"],flags=0,lhs=typed(r["left"]),rhs=typed(r["right"]))
                                    for r in rows))
        for r in rows:
            for suffix in ("src","direct"):
                file=(r["id"]+"-"+suffix+".ll")
                (folder/"modules").mkdir(exist_ok=True)
                (folder/"modules"/file).write_bytes((path/file).read_bytes())
    print(sum((t["counts"]for t in units),Counter()))
    print(Counter((r["kind"],r["decision"])for r in ledger))


if __name__=="__main__":
    ap=ArgumentParser(description=__doc__)
    ap.add_argument("root",type=Path)
    ap.add_argument("--jobs",type=int,default=4)
    ap.add_argument("--fetch",action="store_true")
    opts=ap.parse_args()
    base=opts.root.resolve()
    if opts.fetch:
        archive(base)
    else:
        jobs=[("M",t,base/"sourcesM",f) for t in manifest() for f in t["files"]]
        run(base/"milestones",jobs,opts.jobs,history())
