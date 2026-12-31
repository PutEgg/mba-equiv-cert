"""Exploratory checks from the compiler's initial stack form for both M bridges.

Keep every stack operation. Compare direct substitution with an independent
LLVM inlining run. The accepts below are for isolated functions, without
debug/TBAA attachments. This is not a verified C frontend or inliner.
"""
from argparse import ArgumentParser
from collections import Counter
from pathlib import Path
import os
import re

from .alive import validate
from .extract import command, fingerprint, opt
from .ir import functions, ID
from .milestones import manifest
from .publish import read, require, write
from .roundtrip import NAME, interface
from .stages import FLAGS, LLVM, checked, digest, run_driver

DEF=re.compile(r"define (internal|dso_local) (?:zeroext )?(i1|i32|void) @(\w+)\((.*)\) #\d+(?: !dbg !\d+)?")
PAIR=re.compile(rf"((?:ptr|i\d+) noundef(?: signext)?) ({ID})")
CALL=re.compile(rf"(?:({ID}) = )?call (void|i32) @(\w+)\((.*)\)")
RETURN=re.compile(rf"ret (void|i1|i32)(?: ({ID}))?")
LIFETIME=re.compile(r"call void @llvm\.lifetime\.(?:start|end)\.p0\(i64 \d+, ptr %[-a-zA-Z0-9_.]+\)")
DECLS="\n".join("declare void @llvm.lifetime."+tag+".p0(i64 immarg, ptr nocapture)"
                for tag in ("start","end"))+"\n"


def arguments(raw):
    parts=[PAIR.fullmatch(s) for s in raw.split(", ")]
    require(parts and all(parts),"unknown ABI")
    return [p.groups() for p in parts]


def plain(s):
    s=re.sub(r", !(?:tbaa|dbg) !\d+","",s)
    s=re.sub(r" #\d+$","",s)
    require("!" not in s and "#" not in s,"unhandled metadata")
    return s


def normalized(code):
    return [plain(line) for line in code]


def expand(blob,name,check_poison):
    """Inline single-exit blocks in place. There are no back edges or phis.

    LLVM re-parses the result. Every used helper has internal linkage and
    all calls and actuals must match. The optional reflexivity checks
    propagate poison on the integer operands of executed noundef calls.
    """
    program=functions(blob.decode())
    counts=Counter()
    lines=[]
    bodies=set()

    def inline(symbol,actuals,ancestors):
        require(symbol in program and symbol not in ancestors and len(ancestors)<12,"call cycle")
        _,head,raw=program[symbol]
        info=DEF.fullmatch(head)
        require(info and info[3]==symbol and bool(ancestors)==(info[1]=="internal"),"linkage")
        formals=arguments(info[4])
        body=normalized(raw)
        require(body[0]=="entry:" and all("%entry" not in s for s in body) and
                all(" phi " not in s and not s.startswith("ret ") for s in body[:-1]),"exit shape")
        index=counts["functions"]
        counts["functions"]+=1
        bodies.add(symbol)
        scope="%mb"+str(index)+"."
        env={}

        def var(v):
            return env.get(v,scope+v[1:])

        def rename(s):
            return re.sub(ID,lambda m:var(m[0]),s)

        if not ancestors:
            require(len(formals)==1 and formals[0][0]=="i32 noundef","root")
            env[formals[0][1]]="%input"
            lines.extend([interface([("%input",32)],int(info[2][1:])),"entry:"])
        else:
            require([a for a,_ in actuals]==[t for t,_ in formals],"call type")
            for j,((_,v),(attr,u)) in enumerate(zip(formals,actuals,strict=True)):
                env[v]=u
                if attr.startswith("ptr"):
                    require(len(ancestors)==1 and any(s.startswith(u+" = alloca ") for s in lines),
                            "escaping address")
                    counts["pointers"]+=1
                elif check_poison:
                    flag=scope+"argcheck"+str(j)
                    lines.extend([flag+" = icmp eq "+attr.split()[0]+" "+u+", "+u,
                                  "call void @llvm.assume(i1 "+flag+")"])
                    counts["checks"]+=1
        labels={"entry"}
        for s in body[1:-1]:
            if s.endswith(":"):
                label=s[:-1]
                require(re.fullmatch(r"[-\w.]+",label) and label not in labels,"label")
                labels.add(label)
                lines.append(scope[1:]+s)
                continue
            dest=re.match(rf"({ID}) = ",s)
            if dest:
                require(dest[1] not in env,"shadowing")
            match=CALL.fullmatch(s)
            if match:
                args=[(attr,var(u)) for attr,u in arguments(match[4])]
                typ,v=inline(match[3],args,ancestors+[symbol])
                require(typ==match[2] and bool(match[1])==bool(v),"bad return")
                if v:
                    env[match[1]]=v
                counts["calls"]+=1
            else:
                require(("@" not in s and re.search(r"(?:^| )(?:call|invoke|callbr|indirectbr)\b",s) is None)
                        or LIFETIME.fullmatch(s),"unexpected global or intrinsic")
                require(not re.search(r"\b(?:undef|poison|volatile|atomic|musttail)\b",s),"other effects")
                if LIFETIME.fullmatch(s):
                    counts["lifetime"]+=1
                for op,pattern in (("stack"," = alloca "),("loads"," = load "),("stores","store ")):
                    counts[op]+=int(pattern in s)
                lines.append(rename(s))
        ret=RETURN.fullmatch(body[-1])
        require(ret and info[2]==ret[1] and (ret[1]=="void")== (ret[2] is None),"return")
        return ret[1],var(ret[2]) if ret[2] else None

    typ,value=inline(name,[],[])
    lines.extend(["ret "+typ+" "+value,"}",""])
    counts["definitions"]=len(bodies)
    counts["tbaa"]=sum(s.count("!tbaa") for sym in bodies for s in program[sym][2])
    out="\n".join(lines)
    if counts["lifetime"]:
        out+=DECLS
    if counts["checks"]:
        out+="declare void @llvm.assume(i1)\n"
    return out.encode(),counts,bodies

def independent(blob,bodies,name,root):
    """Use opt only as an alternate inliner of the same stack bodies."""
    program=functions(blob.decode())
    output=[]
    for s in sorted(bodies):
        _,header,insts=program[s]
        m=DEF.fullmatch(header)
        require(m,"header")
        if s==name:
            formals=arguments(m[4])
            require(len(formals)==1,"arity")
            output.append(interface([(formals[0][1],32)],int(m[2][1:])))
        else:
            output.append(f"define internal {m[2]} @{s}({m[4]}) alwaysinline {{")
        output.extend(normalized(insts))
        output.append("}")
    plain=("\n".join(output)+"\n"+DECLS).encode()
    result=opt(plain,root,"always-inline")
    items=functions(result.decode())
    require(set(items)=={NAME},"incomplete LLVM inline")
    return result


def inspect(blob,lib):
    with lib.read(blob) as mod:
        f=lib.GetNamedFunction(mod,NAME.encode())
        require(f and lib.CountBasicBlocks(f)>0,"bad module")
        blocks=lib.CountBasicBlocks(f)
    # No unbounded unfolding at a branch. All local calls are gone.
    _,_,code=functions(blob.decode())[NAME]
    edges={}
    block=None
    for s in code:
        if s.endswith(":"):
            block=s[:-1]
            require(block not in edges,"label duplication")
            edges[block]=[]
            continue
        require(block and ("@" not in s or "@llvm.lifetime." in s or "@llvm.assume(" in s),
                "residual call")
        edges[block]+=re.findall(r"label %([-\w.]+)",s)
    require(len(edges)==blocks,"block count")
    seen=set()

    def visit(k,stack):
        require(k not in stack,"back edge")
        if k in seen:
            return
        seen.add(k)
        for y in edges[k]:
            visit(y,stack+[k])

    visit("entry",[])
    require(set(edges)==seen,"disconnected region")
    return blocks


def run(sample,bridge,out,tv,library):
    out.mkdir(parents=True,exist_ok=False)
    logs=out/"logs"
    logs.mkdir()
    env=["--sysroot="+os.environ["SYSROOT"]] if os.getenv("SYSROOT") else []
    jobs,fronts=[],[]
    lib=LLVM()
    projects={t["id"]:t for t in manifest()}
    index={t["id"]:t for t in read(sample/"milestones/inputs.jsonl")}
    for t in read(bridge/"inputs.jsonl"):
        if t["kind"]!="pipeline":
            continue
        raw=index[t["parent"]]
        name,unit=raw["symbol"],raw["unit"]
        item=projects[t["project"]]
        root=sample/"sourcesM"/t["project"]
        source=command(["clang-18",*env,*FLAGS,"-Xclang","-disable-llvm-passes",
                        *item["args"],unit,"-o","-"],None,root)
        bc,driver,_=run_driver(root,item,unit,{name})
        _,p,final=checked(driver[name],lib,root)
        require(t["tgt"]==digest(final) and t["bitcode"]==bc and t["right"]==p,"different endpoint")
        early=(bridge/"modules"/(t["id"]+"-src.ll")).read_bytes()
        require(digest(early)==t["src"],"different early stage")
        stack,stats,names=expand(source,name,True)
        simple,_,_=expand(source,name,False)
        llvm=independent(source,names,name,root)
        units=dict(stack=stack,simple=simple,llvm=llvm,early=early,final=final)
        # Change precisely one used return on the final side.
        n,v=t["width"],p["ret"][1]
        require(n in (1,32) and v.startswith("%"),"integer result")
        def alter(m):
            typ="i"+str(n)
            return f"%change = xor {typ} {m[1]}, 1\nret {typ} %change"
        flipped,count=re.subn(rf"^ret i{n} ({ID})$",alter,final.decode(),flags=re.M)
        require(count==1 and flipped!=final.decode(),"return control")
        units["flipped"]=flipped.encode()
        paths={}
        summary=dict(id=t["id"],parent=t["parent"],project=t["project"],raw=digest(source),
                     bitcode=bc,**{key:stats[key] for key in
                     "functions definitions calls pointers checks stack loads stores lifetime tbaa".split()})
        for key,blob in units.items():
            summary["hash_"+key]=digest(blob)
            path=out/(t["id"]+"-"+key+".ll")
            path.write_bytes(blob)
            paths[key]=path
            if key in ("stack","simple","llvm"):
                summary["blocks_"+key]=inspect(blob,lib)
        fronts.append(summary)
        print(t["project"],stats,flush=True)
        tests=[("stack","final"),("stack","early"),("stack","llvm"),
               ("llvm","final"),("stack","flipped")]
        if simple!=stack:
            tests.extend([("simple","stack"),("simple","final")])
        for left,right in tests:
            for x,y in ((left,right),(right,left)):
                task=(fingerprint(t["id"],x,y),NAME,paths[x],paths[y],digest(units[x]),digest(units[y]))
                report=validate((task,tv.resolve(),logs,library,180))
                jobs.append(dict(report,parent=t["id"],project=t["project"],first=x,second=y))
                print(t["project"],x,y,report["status"],flush=True)
    require(len(fronts)==2,"terminal set")
    write(out,"front",list(fronts[0]),fronts)
    write(out,"checks",list(jobs[0]),jobs)
    print(Counter(r["status"] for r in jobs))


if __name__=="__main__":
    ap=ArgumentParser(description=__doc__)
    ap.add_argument("sample",type=Path)
    ap.add_argument("bridge",type=Path)
    ap.add_argument("out",type=Path)
    ap.add_argument("--alive",type=Path,required=True)
    ap.add_argument("--library",type=Path)
    a=ap.parse_args()
    run(a.sample.resolve(),a.bridge.resolve(),a.out.resolve(),a.alive,a.library)
