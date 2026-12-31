"""Exploratory bridge for the remaining final definitions in M.

Keep the public M outcomes unchanged. For new terminal endpoints, find
the first supported SROA body or a checked membership switch. Reconstruct
the same final definitions, including both sides of the control. No builds.
"""
from argparse import ArgumentParser
from collections import Counter
import os
from pathlib import Path

from . import membership
from .cfg import parse
from .defined_cfg import lower
from .extract import fingerprint, lines
from .ir import Skip, functions
from .milestones import manifest
from .publish import read, require, write
from .roundtrip import NAME, emit
from .stages import LLVM, checked, digest, pairs, read_body, run_driver
from .trace_proof import typed
from .wide import Product

FIELDS=("id pair parent project origin opportunity hits event call steps initial kind "
        "width bits left_ops right_ops left_events right_events lhs rhs src tgt graph "
        "augmented bitcode report ast").split()


def executed(flow,program):
    events=[]
    result=lower(flow,builder=Product,observe=lambda *args:events.append(list(args)))
    require(result==program,"drift under observation")
    return events


def assemble(sample,out):
    work=sample/"milestones"
    out.mkdir(exist_ok=False,parents=True)
    modules=out/"modules"
    modules.mkdir()
    projects={t["id"]:t for t in manifest()}
    units={(r["project"],r["unit"]):r for r in read(work/"units.jsonl")}
    lib=LLVM()
    data=[]
    for t in read(work/"signed/inputs.jsonl"):
        if t["kind"]!="end" or t["old_side"]:
            continue
        name=t["symbol"]
        key=t["project"]
        item=projects[key]
        unit=units[key,t["unit"]]
        root=sample/"sourcesM"/key
        bitcode,final,dump=run_driver(root,item,t["unit"],{name})
        require(unit["bc"]==bitcode,"unchanged driver")
        chain=list(pairs(dump))
        require(all(z[1]==name for z in chain),"wrong symbol")
        end,q,body=checked(final[name],lib,root)
        require(q==t["left"] and digest(body)==t["src"],"unrelated final body")
        last=executed(end,q)
        opportunities=[(i,r) for i,r in enumerate(chain) if r[0]=="SROAPass"]
        token=""
        for pos,(j,(_,_,number,_,after)) in enumerate(opportunities):
            raw=read_body(after,name)
            if any(s.startswith("switch ") for s in raw[2]):
                keys=membership.source(root,item,t)
                p,left,view,token=membership.lower(raw,root,keys)
                reason="switch"
            else:
                try:
                    flow,p,left=checked(raw,lib,root)
                except Skip:
                    continue
                view=executed(flow,p)
                reason="early" if pos==0 else "inline"
            if p!=q:
                break
        else:
            raise ValueError("no earlier comparison")
        path=work/"signed/modules"/(t["module"]+"-direct.ll")
        intervention=path.read_bytes()
        require(digest(intervention)==t["tgt"],"intervention changed")
        alt=executed(parse(functions(intervention.decode())[NAME]),t["right"])
        for kind,a,b,x,y,views in [
                ("pipeline",p,q,left,body,[view,last]),
                ("control",q,t["right"],body,intervention,[last,alt])]:
            pair=fingerprint(a,b)
            uid=fingerprint("bridge",t["id"],kind,pair)
            if kind=="control":
                require(pair==t["pair"],"different signedness control")
            meta=dict(id=uid,pair=pair,parent=t["id"],project=key,origin=reason,
                      opportunity=len(opportunities),hits=int(bool(token)),event=j+1,
                      call=number,steps=len(chain),initial=int(pos==0),kind=kind,width=a["ret"][0],
                      bits=sum(a["widths"]),left_ops=len(a["ops"]),right_ops=len(b["ops"]),
                      left_events=len(views[0]),right_events=len(views[1]),
                      lhs=fingerprint(a),rhs=fingerprint(b),src=digest(x),tgt=digest(y),
                      graph=fingerprint(digest(x),digest(y)),augmented=fingerprint(views),
                      bitcode=bitcode,report=digest(dump),ast=token if kind=="pipeline" else "")
            for tag,z in (("src",x),("direct",y),("first",emit(a).encode()),("second",emit(b).encode())):
                with (modules/(uid+"-"+tag+".ll")).open("xb") as f:
                    f.write(z)
            data.append(dict(meta,left=a,right=b,views=views,module=uid,
                             track="direct",function=NAME,wave="M"))
            print(key,kind,reason,number,len(a["ops"]),len(b["ops"]),flush=True)
    require(len({r["id"] for r in data})==len(data)>0,"ambiguous cohort")
    lines(out/"inputs.jsonl",data)
    lines(out/"terms.jsonl",(dict(id=r["id"],flags=0,lhs=typed(r["left"]),rhs=typed(r["right"]))
                              for r in data))
    write(out,"bridge",FIELDS,[{k:r[k] for k in FIELDS}for r in data])


def alive(root,tv,library):
    from .alive import validate
    logs=root/"logs"
    logs.mkdir()
    jobs=[]
    for t in read(root/"inputs.jsonl"):
        for tag,u,v in (("main","src","direct"),("back","direct","src"),
                        ("source","src","first"),("source_back","first","src"),
                        ("target","direct","second"),("target_back","second","direct")):
            x,y=[root/"modules"/(t["id"]+"-"+k+".ll") for k in (u,v)]
            task=(t["id"]+"-"+tag,NAME,x,y,digest(x.read_bytes()),digest(y.read_bytes()))
            result=validate((task,tv.resolve(),logs,library,180))
            jobs.append(dict(result,id=t["id"],kind=tag,pair=t["pair"]))
            print(t["id"][:8],tag,result["status"],flush=True)
    print(Counter(t["status"] for t in jobs))
    write(root,"alive","id pair kind src tgt status us".split(),jobs)


if __name__=="__main__":
    ap=ArgumentParser(description=__doc__)
    ap.add_argument("sample",type=Path)
    ap.add_argument("out",type=Path)
    ap.add_argument("--alive",type=Path)
    ap.add_argument("--library",type=Path)
    cfg=ap.parse_args()
    if cfg.alive:
        alive(cfg.out.resolve(),cfg.alive,cfg.library)
    else:
        require(os.environ.get("SOURCE_DATE_EPOCH")=="1735689600" and
                os.environ.get("TZ")=="UTC","fixed clock")
        assemble(cfg.sample.resolve(),cfg.out.resolve())
