"""Study O. Ordinary driver only, including final-only syntactic candidates."""
from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
import os
import resource
import subprocess

from .extract import command,fingerprint,lines,opt
from .fetch import HERE
from .ir import functions,need,project_source,Skip
from .publish import write,require
from .roots import (EARLY,FIELDS,PAST,archive,arguments,record,save,
                    history as through_m)
from .sample_n import manifest as pilot,table
from .sample_o import manifest
from .stages import LLVM,candidate,checked,digest,reason

LOC="wave project unit sha256 raw driver names".split()
MODULES="project unit symbol file line front linked driver raw_candidate final_candidate".split()


def history(dev):
    files,words,forms,keys=through_m(False)
    if not dev:
        p=HERE/"holdout-N/first"
        files.update(r["sha256"] for r in table(p/"units.csv") if r["sha256"])
        for source in (p/"ledger.csv",HERE/"prior-O.csv",HERE/"prior-O-sites.csv"):
            for r in table(source):
                keys.update(r[k] for k in ("pair","exact","both") if r[k])
                words.update(r[k] for k in ("lhs","rhs","exact_rhs","both_rhs") if r[k])
                forms.update(r[k] for k in ("first","second","exact_form","both_form") if r[k])
    return files,words,forms,keys


def compile_pair(item,folder,unit,counts,info,*,extra=()):
    # Run the driver even when the raw input has no logical shift.
    args=arguments(item,unit)+list(extra)
    pools={}
    blobs={}
    for phase,suffix in (("raw",["-Xclang","-disable-llvm-passes"]),("driver",[])):
        try:
            data=command(args+suffix,None,folder)
            info[phase]=digest(data)
            blobs[phase]=data
            counts[phase+"_compiled"]+=1
            pools[phase]=functions(data.decode())
        except (Skip,subprocess.TimeoutExpired,UnicodeError) as exc:
            counts[phase+"_"+reason(exc)]+=1
            pools[phase]={}
    raw,final=pools["raw"],pools["driver"]
    start={s for s,x in raw.items() if candidate(s,x)}
    end={s for s,x in final.items() if candidate(s,x)}
    wanted=start|end
    if not wanted:
        return {},blobs,{"driver":final}
    counts["screened"]=1
    counts["raw_candidates"]=len(start)
    counts["final_candidates"]=len(end)
    counts["both_candidates"]=len(start&end)
    counts["final_without_input"]=sum(s not in raw or not project_source(s,raw[s][0]) for s in end)
    original={s:raw[s] for s in wanted if s in raw and project_source(s,raw[s][0])}
    info["names"]=fingerprint(sorted(start),sorted(end))
    counts["candidates"]=len(original)
    return original,blobs,{"driver":final}


def unit(task):
    wave,item,sources,name,dest=task
    resource.setrlimit(resource.RLIMIT_CORE,(0,0))
    resource.setrlimit(resource.RLIMIT_FSIZE,(192<<20,192<<20))
    resource.setrlimit(resource.RLIMIT_AS,(5<<30,5<<30))
    root=sources/item["id"]
    counts=Counter()
    common=dict(project=item["id"],unit=name)
    info={k:"" for k in LOC}|common|dict(wave=wave,counts=counts)
    if not (root/name).is_file():
        counts["missing"]=1
        return info,[],[]
    info["sha256"]=digest((root/name).read_bytes())
    raw,blobs,targets=compile_pair(item,root,name,counts,info)
    if not raw:
        return info,[],[]
    final=targets["driver"]
    lib=LLVM()
    early={}
    for j,plan in enumerate(EARLY):
        try:
            early[j]=functions(opt(blobs["raw"],root,plan).decode())
        except (Skip,subprocess.TimeoutExpired,UnicodeError) as exc:
            counts[f"stage{j}_"+reason(exc)]+=1
    rows=[]
    coords=[]
    for sym,body in sorted(raw.items()):
        loc=dict(common,symbol=sym,file=body[0][0],line=body[0][1])
        present=sym in final
        counts["survives"]+=int(present)
        r=int(bool(candidate(sym,body)))
        f=int(bool(present and candidate(sym,final[sym])))
        first=-1
        for j,pool in early.items():
            try:
                need(sym in pool,"missing_symbol")
                src=checked(pool[sym],lib,root)
                need(src[0].dynamic() or f,"lost_shift")
                first=j
                counts["supported"]+=1
                counts["front"+str(j)]+=1
                break
            except (Skip,subprocess.TimeoutExpired,UnicodeError) as exc:
                counts[f"front{j}_"+reason(exc)]+=1
        coords.append(dict(loc,front=first,linked=int(body[1].startswith("define internal ")),
                           driver=int(present),raw_candidate=r,final_candidate=f))
        if not present:
            continue
        try:
            dst=checked(final[sym],lib,root)
            counts["readable"]+=1
            if first<0:
                continue
            need(src[0].dynamic() or dst[0].dynamic(),"lost_shift")
            attrs=dict(loc,wave=wave,kind="driver",front=first,index=-1)
            t=record(attrs,src,dst,dest)
            rows.append(t)
            counts["formed"]+=1
        except (Skip,subprocess.TimeoutExpired,UnicodeError) as exc:
            counts["pair_"+reason(exc)]+=1
    return info,coords,rows


def select(items,lookup,prior):
    files,words,forms,keys=prior
    seen={}
    for t in sorted(items,key=lambda r:r["id"]):
        old=int(lookup[t["project"],t["unit"]] in files)
        t.update(old_file=old,old_side=int(t["lhs"] in words or t["rhs"] in words),
                 old_form=int(t["first"] in forms or t["second"] in forms))
        pair=t["pair"]
        decision=("file" if old else "previous" if pair in keys else
                  "duplicate" if pair in seen else "keep")
        if decision=="keep":
            seen[pair]=t["id"]
        t.update(decision=decision,representative=seen.get(pair,""))
    return sorted(items,key=lambda t:t["id"])

def extract(base,dest,jobs,dev):
    require(os.getenv("SOURCE_DATE_EPOCH")=="1735689600" and os.getenv("TZ")=="UTC","clock")
    for tool in ("clang-18","opt-18"):
        require("18.1.3" in subprocess.check_output([tool,"--version"],text=True).splitlines()[0],tool)
    wave="N" if dev else "O"
    prev=history(dev)
    print("prior",*[len(v) for v in prev],flush=True)
    chosen=[(t,f)for t in (pilot() if dev else manifest()) for f in t["files"]]
    store=dest/"modules"
    store.mkdir(parents=True,exist_ok=False)
    tasks=((wave,t,base/("sources"+wave),f,store)for t,f in chosen)
    inventory=[]
    coordinates=[]
    items=[]
    with ProcessPoolExecutor(jobs) as pool:
        for j,(info,locs,data) in enumerate(pool.map(unit,tasks),1):
            inventory.append(info)
            coordinates.extend(locs)
            items.extend(data)
            if not j%250:
                print(j,len(coordinates),len(items),flush=True)
    lookup={(r["project"],r["unit"]):r["sha256"] for r in inventory}
    require(len(lookup)==len(chosen) and len({r["id"] for r in items})==len(items),"unique IDs")
    ledger=select(items,lookup,prev)
    for t in inventory:
        t["old_file"]=int(t["sha256"] in prev[0])
    lines(dest/"units.jsonl",inventory)
    lines(dest/"symbols.jsonl",coordinates)
    lines(dest/"ledger.jsonl",({k:r[k] for k in FIELDS} for r in ledger))
    keep=[r for r in ledger if r["decision"]=="keep"]
    lines(dest/"inputs.jsonl",keep)
    save(dest,"optim",keep)
    if dev:
        write(dest,"prior-O",PAST,[{k:r[k] for k in PAST} for r in ledger])
    print(sum((r["counts"] for r in inventory),Counter()))
    print(Counter((r["same"],bool(r["dynamic"]),r["decision"]) for r in ledger))


if __name__=="__main__":
    ap=ArgumentParser(description=__doc__)
    ap.add_argument("work",type=Path)
    ap.add_argument("--development",type=Path)
    ap.add_argument("--jobs",type=int,default=4)
    ap.add_argument("--fetch",action="store_true")
    cfg=ap.parse_args()
    root=cfg.work.resolve()
    if cfg.fetch:
        require(not cfg.development,"pilot uses existing sources")
        archive(root,"O",manifest())
    else:
        extract(cfg.development.resolve() if cfg.development else root,root/"driver",cfg.jobs,bool(cfg.development))
