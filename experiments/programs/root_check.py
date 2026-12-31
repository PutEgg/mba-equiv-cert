"""Whole-module checks from actual unoptimized IR on selected endpoints.

Use the original symbol, argument attributes, calling convention and raw
stack instructions. The stripped arm deletes only TBAA attachments. It
never substitutes for the primary unmodified input. Do not execute IR.
"""
from argparse import ArgumentParser
from collections import Counter,defaultdict
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
import re
import resource
import subprocess

from .ir import Skip, functions
from .stages import LLVM, digest as digest_bytes, checked
from .extract import opt

from .alive import validate
from .extract import fingerprint
from .publish import read, write, require, digest
from .roots import ARMS, EARLY, assemble, retained, development, manifest

FIELDS="id record query pair arm mode src tgt status us source_removed target_removed".split()


def metadata(blob):
    return re.subn(rb'(?m)^([ \t]+[^!\n"]*?(?:, ![-._a-zA-Z0-9]+ ![0-9]+)*?), !tbaa ![0-9]+(?=[,\n])',
                   rb"\1",blob)



def alias_control(project,folder,name,build=assemble):
    try:
        names,blobs,targets=build(project,folder,name,Counter(),{},extra=("-fno-strict-aliasing",))
    except (Skip,subprocess.TimeoutExpired,UnicodeError):
        return None
    return names,blobs,targets,{}


def variant(extra,folder,t,lib):
    # Accept the new configuration only on the identical pair. Both its
    # original stack module and its final module go to Alive2 as emitted.
    try:
        if extra is None:
            return "compile"
        names,blobs,targets,cache=extra
        k,sym=t["kind"],t["symbol"]
        if sym not in names or sym not in targets.get(k,{}):
            return "missing"
        i=t["front"]
        if i not in cache:
            cache[i]=functions(opt(blobs["raw"],folder,EARLY[i]).decode())
        if sym not in cache[i]:
            return "missing"
        src=checked(cache[i][sym],lib,folder)
        dst=checked(targets[k][sym],lib,folder)
        if (fingerprint(src[1],dst[1]),digest_bytes(src[2]),digest_bytes(dst[2]))!=(
                t["pair"],t["src"],t["tgt"]):
            return "drift"
        source=retained(blobs["raw"],names) if k=="kept" else blobs["raw"]
        return (source,0),(blobs[k],0)
    except (Skip,subprocess.TimeoutExpired,UnicodeError):
        return "unreadable"


def whole(root,base,out,tv,lib,dev,n,*,ordinary=False):
    resource.setrlimit(resource.RLIMIT_CORE,(0,0))
    modules=out/"modules"
    logs=out/"logs"
    modules.mkdir(parents=True,exist_ok=False)
    logs.mkdir()
    if ordinary:
        from .ordinary import compile_pair as build, manifest as study, pilot
        work=root/"driver"
    else:
        build,study,pilot=assemble,manifest,development
        work=root/"roots"
    items={t["id"]:t for t in (pilot() if dev else study())}
    units={(r["project"],r["unit"]):r for r in read(work/"units.jsonl")}
    groups=defaultdict(list)
    for t in read(work/"ledger.jsonl"):
        if t["kind"] in ARMS and t["decision"] in ("keep","duplicate"):
            groups[t["project"],t["unit"]].append(t)
    rows=[]
    reader=LLVM()
    tasks=[]
    index={}
    def add(blob):
        from .stages import digest as key
        h=key(blob)
        p=modules/(h+".ll")
        if not p.is_file():
            p.write_bytes(blob)
        require(digest(p)==h,"module hash")
        return p,h

    for (key,unit),cases in sorted(groups.items()):
        project=items[key]
        cfg=units[key,unit]
        folder=base/("sources"+cfg["wave"])/key
        require(digest(folder/unit)==cfg["sha256"],"source file changed")
        stat={}
        names,blobs,targets=build(project,folder,unit,Counter(),stat)
        require(all(cfg[k]==v for k,v in stat.items()),"module drift")
        extra=alias_control(project,folder,unit,build)
        front={}
        for t in cases:
            arm=t["kind"]
            require(t["symbol"] in names and t["symbol"] in targets[arm],"missing function")
            source=retained(blobs["raw"],names) if arm=="kept" else blobs["raw"]
            target=blobs[arm]
            possible={"original":((source,0),(target,0)),"no_tbaa":(metadata(source),metadata(target))}
            if ordinary:
                # Reconstruct the full, unedited module at the admitted
                # scalar front. The driver output is the actual other end.
                i=t["front"]
                if i not in front:
                    blob=opt(source,folder,EARLY[i])
                    front[i]=blob,functions(blob.decode())
                blob,pool=front[i]
                pair=[checked(pool[t["symbol"]],reader,folder),
                      checked(targets[arm][t["symbol"]],reader,folder)]
                require(fingerprint(*(v[1] for v in pair))==t["pair"] and
                        [digest_bytes(v[2])for v in pair]==[t["src"],t["tgt"]],"actual endpoints")
                possible["ssa"]=((blob,0),(target,0))
                possible["reverse"]=((target,0),(blob,0))
            comparison=variant(extra,folder,t,reader)
            if isinstance(comparison,str):
                rows.append(dict(id=fingerprint("whole",t["id"],"no_strict_alias"),record=t["id"],
                                 query=t["representative"],pair=t["pair"],arm=arm,mode="no_strict_alias",
                                 src="",tgt="",status=comparison,us=0,source_removed=0,target_removed=0))
            else:
                possible["no_strict_alias"]=comparison
            for mode,((a,x),(b,y)) in possible.items():
                u=fingerprint("whole",t["id"],mode)
                p,m=add(a)
                q,j=add(b)
                require(u not in index and (mode!="original" or
                        (m,j)==(cfg["marked" if arm=="kept" else "raw"],cfg[arm])),"original input")
                tasks.append(((u,t["symbol"],p,q,m,j),tv,logs,lib))
                index[u]=dict(record=t["id"],query=t["representative"],pair=t["pair"],arm=arm,
                              mode=mode,source_removed=x,target_removed=y)
    print(len(groups),len(tasks),flush=True)
    with ProcessPoolExecutor(n) as pool:
        for r in pool.map(validate,tasks):
            rows.append(dict(r,**index[r["id"]]))
            if len(rows)%20==0:
                print(len(rows),Counter(t["status"]for t in rows),flush=True)
    rows.sort(key=lambda r:r["id"])
    write(out,"whole",FIELDS,rows)
    print(Counter((r["arm"],r["mode"],r["status"]) for r in rows))


if __name__=="__main__":
    ap=ArgumentParser(description=__doc__)
    for k in ("root","output","alive"):
        ap.add_argument(k,type=Path)
    ap.add_argument("--development",type=Path)
    ap.add_argument("--ordinary",action="store_true")
    ap.add_argument("--library",type=Path)
    ap.add_argument("--jobs",type=int,default=3)
    a=ap.parse_args()
    whole(a.root.resolve(),(a.development or a.root).resolve(),a.output.resolve(),
          a.alive.resolve(),a.library,bool(a.development),a.jobs,ordinary=a.ordinary)
