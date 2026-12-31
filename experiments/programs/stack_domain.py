"""Recover the strict valid-return domain of the M audio stack expansion.

Two fresh translations of the stack-based inlining product. The unchanged
driver endpoint is from the original M run. A second diagram evaluator
checks a proposed domain and the complete return relation directly.
"""
from argparse import ArgumentParser
from collections import Counter
import json
from pathlib import Path
import subprocess

from tools.verify_barrel import Diagram, execute
from . import cfg
from .alive import validate
from .count_models import total
from .defined_cfg import lower
from .extract import fingerprint, lines, opt
from .ir import functions
from .publish import digest, read, require, write
from .roundtrip import NAME
from .run import ROOT
from .stages import LLVM, csv_rows
from .stack_front import expand, independent, manifest, FLAGS, command
from .ir import ID
import os
import re
from .trace_proof import typed
from .wide import Product

PLANS=("function(mem2reg)","function(sroa,simplifycfg)")


def unpack(data,folder):
    lib=LLVM()
    flow=cfg.parse(functions(data.decode())[NAME],block_limit=80)
    with lib.read(data) as m:
        cfg.crosscheck(lib,m,NAME,flow)
    views=[]
    p=lower(flow,builder=Product,observe=lambda *e:views.append(list(e)),op_limit=512)
    text=isolate_wide(functions(data.decode())[NAME],flow)
    again=opt(text,folder,"function(instnamer)")
    other=cfg.parse(functions(again.decode())[NAME],block_limit=80)
    require(other.key()==flow.key() and lower(other,builder=Product,op_limit=512)==p,"changed body")
    return p,views,text,len(flow.blocks)


def isolate_wide(body,flow):
    from .roundtrip import interface,module
    text=module([interface(flow.inputs,flow.width),*body[2]])
    require(cfg.parse(functions(text)[NAME],block_limit=80).key()==flow.key(),"isolated")
    return text.encode()


def guarded(b):
    require(b["widths"]==[32],"input")
    i=len(b["ops"])
    extra=[["cmp_uge",32,["%a0","128"],[],1],["cmp_ult",32,["%a0","256"],[],1],
           ["and",1,["%t"+str(i),"%t"+str(i+1)],[],0],["lshr",1,["0","%t"+str(i+2)],[],0]]
    return dict(b,ops=b["ops"]+extra)


def boundary(data):
    # The same condition in a different form, using a logical shift.
    m=re.match(rb"define noundef i32 @roundtrip\(i32 noundef (%[-a-zA-Z0-9_.]+)\) {\nentry:\n",data)
    require(m and b"%strip" not in data,"final ABI")
    guard=(b"%strip = lshr i32 "+m[1]+b", 7\n%strip.ok = icmp ne i32 %strip, 1\n"
           b"call void @llvm.assume(i1 %strip.ok)\n")
    return data[:m.end()]+guard+data[m.end():]+b"declare void @llvm.assume(i1)\n"


def direct(a,b,hole=True):
    require(a["widths"]==b["widths"]==[32],"input type")
    values=Counter()
    nodes=0
    for sign in (0,1):
        managers=[]
        left=[]
        for idx,prog in enumerate((a,b)):
            d=Diagram(list(range(31)))
            managers.append(d)
            x=tuple(d.intern(30-j,0,1) for j in range(31))+(sign,)
            gap=d.every([x[7],*(d.inv(t) for t in x[8:])]) if hole else 0
            u,s,f=execute(d,prog,[x],max_ops=512)
            legal=d.both(f,s)
            require(legal==(1 if idx else d.inv(gap)),"unexpected domain")
            values["target" if idx else "live"]+=total(d,legal)
            if not idx:
                values["gain"]+=total(d,gap)
            left.append([d.both(d.inv(gap),v) for v in u])
            nodes=max(nodes,len(d.nodes))
            d.ite.cache_clear()
            del d.ite
        # Compare reduced diagrams without importing one into the other.
        seen=set()
        todo=list(zip(*left,strict=True))
        while todo:
            i,j=todo.pop()
            if (i,j) in seen:
                continue
            seen.add((i,j))
            if min(i,j)<2:
                require(i==j,"terminal")
                continue
            x,l,h=managers[0].nodes[i]
            y,r,t=managers[1].nodes[j]
            require(x==y,"different return cofactors")
            todo.extend([(l,r),(h,t)])
    result=dict(values,lost=0,different=0)
    raw=json.dumps(dict(left=a,right=b,hole=hole)).encode()
    run=subprocess.run(["node",ROOT/"experiments/programs/stack_domain.mjs"],input=raw,
                       capture_output=True,timeout=180,check=True)
    response=json.loads(run.stdout)
    require(response["counts"]==result,"domain count mismatch")
    return dict(result,python=nodes,js=response["nodes"])


def change(raw,site,op):
    """Two real lshr sites, each changed separately after stack promotion."""
    expr=re.compile(rf"^\s*({ID}) = lshr i32 ({ID}), ({ID})$",re.M)
    text=raw.decode()
    hits=list(expr.finditer(text))
    require(len(hits)==2 and 0<=site<len(hits) and "%boundary" not in text,"site")
    m=hits[site]
    if op=="sign":
        value=m[0].replace(" = lshr "," = ashr ")
    else:
        require(op=="complete","change")
        value=(f"%boundary.tmp = lshr i32 {m[2]}, {m[3]}\n"
               f"%boundary.zero = icmp eq i32 {m[3]}, 32\n"
               f"{m[1]} = select i1 %boundary.zero, i32 0, i32 %boundary.tmp")
    return (text[:m.start()]+value+text[m.end():]).encode()


def isolate_all(sample,bridge,stack,out):
    t,=[v for v in read(bridge/"inputs.jsonl") if v["project"]=="m061" and v["kind"]=="pipeline"]
    prefix=t["id"]
    original,=[v for v in read(sample/"milestones/inputs.jsonl") if v["id"]==t["parent"]]
    item=next(v for v in manifest() if v["id"]==t["project"])
    env=["--sysroot="+os.environ["SYSROOT"]] if os.getenv("SYSROOT") else []
    root=sample/"sourcesM"/t["project"]
    src=command(["clang-18",*env,*FLAGS,"-Xclang","-disable-llvm-passes",
                 *item["args"],original["unit"],"-o","-"],None,root)
    regenerated,_,bodies=expand(src,original["symbol"],True)
    llvm=independent(src,bodies,original["symbol"],root)
    require(regenerated==(stack/(prefix+"-stack.ll")).read_bytes() and
            llvm==(stack/(prefix+"-llvm.ll")).read_bytes(),"different inliner inputs")
    final=(stack/(prefix+"-final.ll")).read_bytes()
    require(digest(stack/(prefix+"-final.ll"))==t["tgt"],"endpoint")
    out.mkdir(parents=True,exist_ok=False)
    (out/"restricted.ll").write_bytes(boundary(final))
    raw=(stack/(prefix+"-llvm.ll")).read_bytes()
    queries=[]
    terms=[]
    rows=[]
    edits=[]
    for j,plan in enumerate(PLANS):
        compiled=opt(raw,out,plan)
        p,views,text,blocks=unpack(compiled,out)
        (out/("front"+str(j)+".ll")).write_bytes(text)
        b=t["right"]
        q=guarded(b)
        summary=direct(p,b)
        require(direct(p,t["left"])["gain"]==summary["gain"],"earlier stage")
        key=fingerprint(prefix,plan,p,b)
        spec=dict(id=key,parent=prefix,kind=j,blocks=blocks,ops=len(p["ops"]),events=len(views),
                  bitcode=t["bitcode"],source=digest(out/("front"+str(j)+".ll")),
                  endpoint=t["tgt"],restricted=digest(out/"restricted.ll"),
                  pair=fingerprint(p,b),slice=fingerprint(p,q),projection=fingerprint(views),**summary)
        rows.append(spec)
        if j==0:
            for op in ("sign","complete"):
                for site in (0,1):
                    trial=change(text,site,op)
                    alt,_,body,_=unpack(trial,out)
                    tag=op+str(site)
                    require(body==trial,"body edit")
                    (out/(tag+".ll")).write_bytes(body)
                    gap=op!="complete" or site!=0
                    res=direct(alt,b,hole=gap)
                    edits.append(dict(id=key,action=op,site=site,src=spec["source"],
                                      variant=digest(out/(tag+".ll")),pair=fingerprint(alt,b),**res))
                    print(tag,res,flush=True)
                    terms.append(dict(id=fingerprint(key,tag),lhs=typed(alt),rhs=typed(b),flags=0))
                    terms.append(dict(id=fingerprint(key,tag,"back"),
                                      lhs=typed(q if gap else b),rhs=typed(alt),flags=0))
        queries.append(dict(spec,left=p,right=b,filtered=q,views=[views,t["views"][1]]))
        for label,left,right in (("direct",p,b),("reverse",q,p),("early",p,t["left"])):
            terms.append(dict(id=fingerprint(key,label),lhs=typed(left),rhs=typed(right),flags=0))
        print(j,blocks,spec["ops"],summary,flush=True)
    write(out,"edits",list(edits[0]),edits)
    lines(out/"inputs.jsonl",queries)
    lines(out/"terms.jsonl",terms)
    write(out,"domain",list(rows[0]),rows)


def validate_all(stack,out,tv,library):
    logs=out/"logs"
    logs.mkdir()
    cases=csv_rows(out/"domain.csv")
    prefix=cases[0]["parent"]
    paths={s:stack/(prefix+"-"+s+".ll") for s in ("llvm","stack","final","early")}
    paths.update(front0=out/"front0.ll",front1=out/"front1.ll",restricted=out/"restricted.ll")
    paths.update({k:out/(k+".ll") for k in ("complete0","complete1","sign0","sign1")})
    checks=[]
    for a,b in (("front0","restricted"),("front1","restricted"),("llvm","front0"),
                ("front0","front1"),("stack","restricted"),("complete0","final"),
                ("complete1","front0"),("sign0","front0"),("sign1","front0")):
        for left,right in ((a,b),(b,a)):
            first,second=paths[left],paths[right]
            task=(fingerprint(prefix,left,right),NAME,first,second,digest(first),digest(second))
            row=validate((task,tv.resolve(),logs,library,180))
            checks.append(dict(row,parent=prefix,first=left,second=right))
            print(left,right,row["status"],flush=True)
    write(out,"proofs",list(checks[0]),checks)
    print(Counter(r["status"]for r in checks))


if __name__=="__main__":
    ap=ArgumentParser(description=__doc__)
    for k in ("sample","bridge","stack","out"):
        ap.add_argument(k,type=Path)
    ap.add_argument("--alive",type=Path)
    ap.add_argument("--library",type=Path)
    a=ap.parse_args()
    if a.alive:
        validate_all(a.stack.resolve(),a.out.resolve(),a.alive,a.library)
    else:
        isolate_all(a.sample.resolve(),a.bridge.resolve(),a.stack.resolve(),a.out.resolve())
