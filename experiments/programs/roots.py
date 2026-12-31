"""Controlled retention experiment on unexecuted public integer functions.

Compare ordinary Clang with two runs of the LLVM default optimization pipeline.
The second LLVM run adds a single llvm.used global at the end of the input.
No function body or linkage is edited to keep a name. Keep the original
translation units for a separate whole-module validation without our ABI.
"""
from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import json
from pathlib import Path
import os
import re
import resource
import subprocess

from .bodies import site
from .extract import command, fingerprint, lines, opt
from .fetch import HERE, materialize
from .ir import functions, need, Skip
from .milestones import history as old_m
from .path_study import size
from .publish import read, write
from .publish_e import skeleton
from .roundtrip import NAME
from .sample_m import manifest as development, table
from .sample_n import manifest
from .stages import FLAGS, LLVM, candidate, checked, digest, reason
from .trace_proof import typed
from .typed import check

EARLY=("function(mem2reg,instnamer)","function(sroa,instnamer)","function(sroa,simplifycfg,instnamer)")
ARMS=("driver","plain","kept")
SITES=("final","initial")
ATTRS="wave project unit symbol file line kind front index".split()
BASE=("id pair "+" ".join(ATTRS)+" blocks target_blocks instructions after dynamic target_dynamic flags "
      "left_ops right_ops inputs graph lhs rhs first second src tgt same site").split()
FURTHER="exact both exact_rhs both_rhs exact_hash both_hash exact_form both_form".split()
FIELDS=BASE+FURTHER+" old_file old_side old_form decision representative".split()
PAST="id pair lhs rhs first second".split()+FURTHER
LOC="wave project unit sha256 raw driver plain kept marked names".split()
MODULES="project unit symbol file line front linked driver plain kept".split()


def history(dev):
    files,words,forms,keys=old_m()
    if not dev:
        path=HERE/"holdout-M"
        files.update(r["sha256"] for r in table(path/"first/units.csv") if r["sha256"])
        for name in ("first/ledger","followup/bridge/bridge","followup/use/counts",
                     "followup/domain/domain","followup/domain/edits","followup/match/stages"):
            for t in table(path/(name+".csv")):
                keys.add(t["pair"])
                if t.get("slice"):
                    keys.add(t["slice"])
                words.update(t[k] for k in ("lhs","rhs") if k in t)
                forms.update(t[k] for k in ("first","second") if k in t)
        for r in table(HERE/"prior-N.csv"):
            keys.update(r[k] for k in ("pair","exact","both") if r[k])
            words.update(r[k] for k in ("lhs","rhs","exact_rhs","both_rhs") if r[k])
            forms.update(r[k] for k in ("first","second","exact_form","both_form") if r[k])
    return files,words,forms,keys


def archive(base,wave="N",items=None):
    store=base/("sources"+wave)
    store.mkdir(exist_ok=True,parents=True)
    log=store/"archives.jsonl"
    prior=read(log) if log.exists() else []
    if items is None:
        items=manifest()
    for x,r in zip(items[:len(prior)],prior,strict=True):
        check((x["id"],x["rev"])==(r["project"],r["rev"]) and (store/x["id"]).is_dir(),"archive")
    with log.open("a",encoding="ascii") as f:
        for item in items[len(prior):]:
            row=materialize(item,store)
            print(json.dumps(row,sort_keys=True),file=f,flush=True)
            print(item["id"],row["files"],flush=True)


def retained(raw,names):
    """Add one global, even when only one definition has a runtime shift."""
    need(b"@llvm.used" not in raw,"existing_used")
    check(names and all(re.fullmatch(r"[-\w.$]+",s) for s in names),"invalid name")
    members=", ".join("ptr @"+s for s in sorted(names))
    extra=f'\n@llvm.used = appending global [{len(names)} x ptr] [{members}], section "llvm.metadata"\n'
    return raw+extra.encode("ascii")


def change(initial,index,mode,lib,root):
    flow,_,blob=initial
    names=[(name,z.flags) for b in flow.blocks for name,z in b.ops
           if z.op=="lshr" and z.args[1].startswith("%")]
    key,flags=names[index]
    need(not flags,"already_exact")
    new={"signed":"ashr","exact":"lshr exact","both":"ashr exact"}[mode]
    expr="^"+re.escape(key)+" = lshr "
    text,n=re.subn(expr,lambda _:key+" = "+new+" ",blob.decode(),flags=re.M)
    check(n==1,"site")
    result=checked(functions(text)[NAME],lib,root)
    check(result[2]==text.encode("ascii") and
          result[0].dynamic()+int(mode!="exact")==flow.dynamic(),"different edit")
    return result


def record(meta,left,right,folder,other=None):
    a,p,x=left
    b,q,y=right
    need(a.key()[:2]==b.key()[:2],"signature_change")
    graph=fingerprint(a.key(),b.key())
    key=fingerprint("roots",meta,graph)
    row=dict(meta,id=key,pair=fingerprint(p,q),graph=graph,
             blocks=len(a.blocks),target_blocks=len(b.blocks),instructions=size(a),after=size(b),
             dynamic=a.dynamic(),target_dynamic=b.dynamic(),inputs=len(a.inputs),
             flags=sum(len(z.flags) for f in (a,b) for t in f.blocks for _,z in t.ops),
             left_ops=len(p["ops"]),right_ops=len(q["ops"]),same=int(p==q),
             lhs=fingerprint(p),rhs=fingerprint(q),first=fingerprint(skeleton(typed(p))),
             second=fingerprint(skeleton(typed(q))),src=digest(x),tgt=digest(y),
             site=site(p,q) if other else -1,**{k:"" for k in FURTHER})
    data=dict(left=p,right=q)
    blobs=dict(src=x,direct=y)
    if other:
        for tag,(_,term,blob) in other.items():
            row[tag]=fingerprint(p,term)
            row[tag+"_rhs"]=fingerprint(term)
            row[tag+"_hash"]=digest(blob)
            row[tag+"_form"]=fingerprint(skeleton(typed(term)))
            data[tag+"_term"]=term
            blobs[tag]=blob
    for k,v in blobs.items():
        with (folder/(key+"-"+k+".ll")).open("xb") as fp:
            fp.write(v)
    return dict(row,**data,track="direct",function=NAME,module=key)


def arguments(task,unit):
    env=["--sysroot="+os.environ["SYSROOT"]] if os.getenv("SYSROOT") else []
    return ["clang-18",*env,*FLAGS,*task["args"],unit,"-o","-"]


def assemble(item,root,name,counts,stat,*,extra=()):
    """Produce actual modules and identify losses, without a proof search."""
    cmd=arguments(item,name)+list(extra)
    raw=command([*cmd,"-Xclang","-disable-llvm-passes"],None,root)
    counts["raw_compiled"]=1
    stat["raw"]=digest(raw)
    if b"lshr " not in raw:
        return {},{},{}
    original={s:b for s,b in functions(raw.decode()).items() if candidate(s,b)}
    if not original:
        return {},{},{}
    stat["names"]=fingerprint(sorted(original))
    counts.update(screened=1,candidates=len(original))
    blobs=dict(raw=raw)
    final={}
    for kind in ARMS:
        try:
            if kind=="driver":
                result=command(cmd,None,root)
            else:
                source=raw
                if kind=="kept":
                    source=retained(raw,original)
                    stat["marked"]=digest(source)
                result=opt(source,root,"default<O2>")
            final[kind]=functions(result.decode())
            blobs[kind]=result
            counts[kind+"_compiled"]=1
            stat[kind]=digest(result)
        except (Skip,subprocess.TimeoutExpired,UnicodeError) as exc:
            counts[kind+"_"+reason(exc)]+=1
    return original,blobs,final


def unit(job):
    wave,item,source,name,dest=job
    resource.setrlimit(resource.RLIMIT_CORE,(0,0))
    resource.setrlimit(resource.RLIMIT_FSIZE,(192<<20,192<<20))
    resource.setrlimit(resource.RLIMIT_AS,(5<<30,5<<30))
    root=source/item["id"]
    counts=Counter()
    common=dict(project=item["id"],unit=name)
    info={k:"" for k in LOC}|common|dict(wave=wave,counts=counts)
    if not (root/name).is_file():
        counts["missing"]=1
        return info,[],[]
    info["sha256"]=digest((root/name).read_bytes())
    try:
        names,blobs,final=assemble(item,root,name,counts,info)
    except (Skip,subprocess.TimeoutExpired,UnicodeError) as exc:
        counts["raw_"+reason(exc)]+=1
        return info,[],[]
    if not names:
        return info,[],[]
    lib=LLVM()
    early={}
    for j,plan in enumerate(EARLY):
        try:
            early[j]=functions(opt(blobs["raw"],root,plan).decode())
        except (Skip,subprocess.TimeoutExpired,UnicodeError) as exc:
            counts[f"stage{j}_"+reason(exc)]+=1
    rows=[]
    coordinates=[]
    for sym,body in sorted(names.items()):
        origin=dict(common,symbol=sym,file=body[0][0],line=body[0][1])
        index=-1
        start=None
        for j,pool in early.items():
            try:
                need(sym in pool,"missing_symbol")
                t=checked(pool[sym],lib,root)
                need(t[0].dynamic(),"lost_shift")
                start=t
                index=j
                counts["front"+str(j)]+=1
                break
            except (Skip,subprocess.TimeoutExpired,UnicodeError) as exc:
                counts[f"front{j}_"+reason(exc)]+=1
        seen={k:int(sym in final.get(k,{})) for k in ARMS}
        counts.update({k+"_survives":v for k,v in seen.items()})
        coordinates.append(dict(origin,front=index,linked=int(body[1].startswith("define internal ")),**seen))
        attrs=dict(origin,wave=wave,front=index)
        def controls(label,left):
            for i in range(left[0].dynamic()):
                counts[label+"_sites"]+=1
                try:
                    v={k:change(left,i,k,lib,root) for k in ("signed","exact","both")}
                    signed=v.pop("signed")
                    t=record(dict(attrs,kind=label,index=i),left,signed,dest,v)
                    rows.append(t)
                    counts[label+"_formed"]+=1
                except (Skip,subprocess.TimeoutExpired,UnicodeError) as exc:
                    counts[label+"_"+reason(exc)]+=1
        if start:
            counts["supported"]+=1
            controls("initial",start)
        for k in ARMS:
            if not seen[k]:
                continue
            try:
                end=checked(final[k][sym],lib,root)
                counts[k+"_readable"]+=1
                if k=="driver":
                    controls("final",end)
                if start:
                    t=record(dict(attrs,kind=k,index=-1),start,end,dest)
                    counts[k+"_formed"]+=1
                    rows.append(t)
            except (Skip,subprocess.TimeoutExpired,UnicodeError) as exc:
                counts[k+"_"+reason(exc)]+=1
    return info,coordinates,rows


def select(items,units,prior):
    files,words,forms,keys=prior
    seen={}
    priority=ARMS+SITES
    for t in sorted(items,key=lambda r:(priority.index(r["kind"]),r["id"])):
        old=int(units[t["project"],t["unit"]] in files)
        t.update(old_file=old,old_side=int(t["lhs"] in words or t["rhs"] in words),
                 old_form=int(t["first"] in forms or t["second"] in forms))
        changes=(t["pair"],t["exact"],t["both"]) if t["kind"] in SITES else (t["pair"],)
        # An edit of a dead shift may lower to an identity. Retain these controls.
        decision=("file" if old else "unchanged" if t["kind"] in ARMS and t["same"] else
                  "previous" if any(v in keys for v in changes) else
                  "duplicate" if changes in seen else "keep")
        if decision=="keep":
            seen[changes]=t["id"]
        t.update(decision=decision,representative=seen.get(changes,"") if decision in ("keep","duplicate") else "")
    return sorted(items,key=lambda r:r["id"])


def save(directory,group,items):
    folder=directory/group
    target=folder/"modules"
    target.mkdir(parents=True)
    lines(folder/"inputs.jsonl",items)
    lines(folder/"terms.jsonl",(dict(id=t["id"],flags=0,lhs=typed(t["left"]),rhs=typed(t["right"]))
                               for t in items))
    for r in items:
        for k in (("src","direct","exact","both") if group=="sites" else ("src","direct")):
            file=r["id"]+"-"+k+".ll"
            (target/file).write_bytes((directory/"modules"/file).read_bytes())


def run(base,directory,jobs,dev):
    check(os.getenv("SOURCE_DATE_EPOCH")=="1735689600" and os.getenv("TZ")=="UTC","clock")
    for tool in ("clang-18","opt-18"):
        check("18.1.3" in subprocess.check_output([tool,"--version"],text=True).splitlines()[0],tool)
    wave="M" if dev else "N"
    prior=history(dev)
    print("history",*[len(v) for v in prior],flush=True)
    if dev:
        atlas={r["id"]:r for r in development()}
        chosen=[(atlas[t["project"]],t["unit"]) for t in table(HERE/"holdout-M/first/units.csv")
                if int(t.get("instrumented",0))]
    else:
        chosen=[(t,f) for t in manifest() for f in t["files"]]
    store=directory/"modules"
    store.mkdir(parents=True,exist_ok=False)
    tasks=((wave,t,base/("sources"+wave),f,store)for t,f in chosen)
    inventory=[]
    symbols=[]
    items=[]
    with ProcessPoolExecutor(jobs) as pool:
        for i,(info,selected,data) in enumerate(pool.map(unit,tasks),1):
            inventory.append(info)
            symbols.extend(selected)
            items.extend(data)
            if i%250==0 or dev and i%25==0:
                print(i,len(symbols),len(items),flush=True)
    lookup={(r["project"],r["unit"]):r["sha256"] for r in inventory}
    check(len(lookup)==len(chosen) and len({r["id"] for r in items})==len(items),"IDs")
    ledger=select(items,lookup,prior)
    for t in inventory:
        t["old_file"]=int(t["sha256"] in prior[0])
    lines(directory/"units.jsonl",inventory)
    lines(directory/"symbols.jsonl",symbols)
    lines(directory/"ledger.jsonl",({k:r[k] for k in FIELDS} for r in ledger))
    keep=[r for r in ledger if r["decision"]=="keep"]
    lines(directory/"inputs.jsonl",keep)
    save(directory,"optim",[t for t in keep if t["kind"] in ARMS])
    save(directory,"sites",[t for t in keep if t["kind"] in SITES])
    if dev:
        write(directory,"prior-N",PAST,[{k:r[k] for k in PAST} for r in ledger])
    print(sum((t["counts"] for t in inventory),Counter()))
    print(Counter((r["kind"],r["decision"]) for r in ledger))


if __name__=="__main__":
    ap=ArgumentParser(description=__doc__)
    ap.add_argument("root",type=Path)
    ap.add_argument("--development",type=Path,help="pilot on M archives in this location")
    ap.add_argument("--jobs",type=int,default=4)
    ap.add_argument("--fetch",action="store_true")
    cfg=ap.parse_args()
    root=cfg.root.resolve()
    if cfg.fetch:
        check(not cfg.development,"no pilot downloads")
        archive(root)
    else:
        run(cfg.development.resolve() if cfg.development else root,root/"roots",cfg.jobs,bool(cfg.development))
