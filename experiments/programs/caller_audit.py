"""Post-study caller audit for the paired internal helpers in M.

Enumerate every LLVM use at three points and check the original projected
functions with and without just the missing caller hypothesis. No caller
execution, symbolic reachability or whole-program conclusion is implied.
"""
from argparse import ArgumentParser
from collections import Counter
import ctypes as C
import os
from pathlib import Path
import re
import subprocess

from .alive import validate
from .count_models import exact, independent
from .extract import command, fingerprint, lines
from .ir import functions
from .milestones import manifest
from .publish import read, require, write
from .roundtrip import NAME
from .stages import FLAGS, LLVM, checked, digest
from .trace_proof import typed

HEADER = re.compile(rb"^; \*\*\* IR Dump (Before|After) IPSCCPPass on \[module\] \*\*\*\n",re.M)
MATCH = {"1cf9a6e2", "800a5759"}


def uses(lib, blob, name):
    """Check the actual LLVM use list as well as the printed module."""
    for s in ("GetFirstUse","GetNextUse","GetUser","IsACallInst"):
        f=getattr(lib.so,"LLVM"+s)
        f.argtypes=[C.c_void_p]
        f.restype=C.c_void_p
        setattr(lib,s,f)
    data=blob.decode()
    require(functions(data)[name][1].startswith("define internal "),"external helper")
    values=[]
    with lib.read(blob) as mod:
        f=lib.GetNamedFunction(mod,name.encode())
        require(f and lib.CountParams(f)==3,"unexpected helper")
        ref=lib.GetFirstUse(f)
        seen=set()
        while ref:
            call=lib.GetUser(ref)
            require(call and call not in seen and lib.IsACallInst(call) and
                    lib.GetCalledValue(call)==f and lib.GetNumArgOperands(call)==3,"escape")
            seen.add(call)
            args=[lib.GetOperand(call,j) for j in (1,2)]
            require(all(lib.IsAConstantInt(v) and lib.width(v)==32 for v in args),"nonliteral")
            lo,hi=[lib.ConstIntGetZExtValue(v) for v in args]
            require(0<=lo<=hi<=63,"call range")
            values.append((lo,hi))
            ref=lib.GetNextUse(ref)
    symbol=r"@"+re.escape(name)+r"(?![-$.\w])"
    mentions=[s.strip() for s in data.splitlines() if re.search(symbol,s)]
    calls=[s for s in mentions if not s.startswith("define internal ")]
    pattern=symbol+r"\(i64 noundef %[-$.\w]+, i32 noundef (\d+), i32 noundef (\d+)\)"
    counts=[re.findall(pattern,s) for s in calls]
    require(len(mentions)==1+len(calls) and all(len(m)==1 for m in counts),"other uses")
    require(values and sorted(values)==sorted(tuple(map(int,m[0])) for m in counts),"use disagreement")
    return sorted(values)


def module_chain(root,item,unit,bc):
    env=["--sysroot="+os.environ["SYSROOT"]] if os.getenv("SYSROOT") else []
    raw=command(["clang-18",*env,*FLAGS,"-Xclang","-disable-llvm-passes",
                 *item["args"],unit,"-o","-"],None,root)
    flags=["-c" if a=="-S" else a for a in FLAGS]
    args=["clang-18",*env,*flags,*item["args"],unit,"-o","-"]
    ordinary=command(args,None,root)
    extra=["-print-before=ipsccp","-print-after=ipsccp","-print-module-scope"]
    r=subprocess.run(args+[s for a in extra for s in ("-mllvm",a)],cwd=root,
                     capture_output=True,check=True,timeout=180)
    require(ordinary==r.stdout and digest(ordinary)==bc,"driver changed")
    data=r.stderr
    match=list(HEADER.finditer(data))
    require([m[1] for m in match]==[b"Before",b"After"] and not data[:match[0].start()].strip(),
            "pass headers")
    return raw,data[match[0].end():match[1].start()],data[match[1].end():]


def exclude(p):
    # The final extra shift is partial exactly when the third word is all ones.
    require(p["widths"]==[64,32,32],"interface")
    j=len(p["ops"])
    return dict(p,ops=p["ops"]+[["cmp_eq",32,["%a2",str((1<<32)-1)],[],1],
                                ["lshr",1,["0","%t"+str(j)],[],0]])


def restrict(body, arg):
    require(body.count(b"\nentry:\n")==1 and b"@llvm" not in body and b"%guard" not in body,
            "entry or name mismatch")
    guard=("%guard = icmp ne i32 "+arg+", -1\ncall void @llvm.assume(i1 %guard)\n").encode()
    return body.replace(b"\nentry:\n",b"\nentry:\n"+guard)+b"declare void @llvm.assume(i1)\n"


def order():
    # Put the low bits of the extraction offset first.
    return ([[1,j] for j in reversed(range(6))]+[[1,j] for j in reversed(range(6,32))]+
            [[i,j] for i,n in ((2,32),(0,64)) for j in reversed(range(n))])


def census(p,q):
    sched=order()
    counts,nodes=exact(p,q,sched)
    check=independent(p,q,sched)
    require(check.get("status")=="counted" and
            {k:int(v) for k,v in check["counts"].items()}==counts,"model counts")
    return dict(counts,python=nodes,js=check["nodes"],order=fingerprint(sched))

def run(sample,out,tv,library):
    work=sample/"milestones"
    data=read(work/"inputs.jsonl")
    pairs=[r for r in data if r["id"][:8] in MATCH]
    require(len(pairs)==2 and pairs[0]["left"]==pairs[1]["left"] and
            len({(r["project"],r["file"],r["symbol"],r["line"]) for r in pairs})==1,"matched source")
    projects={t["id"]:t for t in manifest()}
    units={(r["project"],r["unit"]):r for r in read(work/"units.jsonl")}
    out.mkdir(parents=True,exist_ok=False)
    logs=out/"logs"
    logs.mkdir()
    lib=LLVM()
    census_rows,results,proofs=[],[],[]
    terms,queries=[],[]
    for rec in pairs:
        uid=rec["id"]
        item=projects[rec["project"]]
        name=rec["symbol"]
        folder=sample/"sourcesM"/rec["project"]
        unit=units[rec["project"],rec["unit"]]
        raw,before,after=module_chain(folder,item,rec["unit"],unit["bc"])
        visits=[uses(lib,s,name) for s in (raw,before,after)]
        calls=visits[0]
        require(all(t==calls for t in visits),"call multiset changed")
        snapshots=[checked(functions(b.decode())[name],lib,folder) for b in (before,after)]
        plain=[(work/"optim/modules"/(uid+"-"+tag+".ll")).read_bytes() for tag in ("src","direct")]
        a,b=rec["left"],rec["right"]
        require([digest(x) for x in plain]==[rec["src"],rec["tgt"]] and
                snapshots[0][1]==a and snapshots[0][2]==plain[0],"earlier stage")
        inserted=int(b"add nuw nsw i32" in snapshots[1][2])
        require(inserted==int(uid.startswith("800a5759")) and
                snapshots[1][2].count(b"shl nuw i64")==1 and
                snapshots[1][2].count(b"zext nneg")==2*inserted and
                snapshots[1][2].replace(b"add nuw nsw i32",b"add nsw i32")
                .replace(b"shl nuw i64",b"shl i64").replace(b"zext nneg",b"zext")==plain[0] and
                plain[1].count(b"add nuw nsw i32")==inserted,"different intervention")
        arg=snapshots[0][0].inputs[-1][0]
        require(plain[0].splitlines()[0]==plain[1].splitlines()[0] and
                b"add nsw i32 "+arg.encode()+b", 1\n" in plain[0],"argument")
        row=dict(id=uid,project=rec["project"],pair=rec["pair"],bitcode=unit["bc"],
                 raw=digest(raw),before=digest(before),after=digest(after),calls=len(calls),
                 distinct=len(set(calls)),uses=fingerprint(calls),boundary=sum(z==63 for _,z in calls),
                 shift_flag=1,extensions=2*inserted,
                 offsets=len(set(a for a,_ in calls)),maximum=max(z for _,z in calls),added=inserted)
        census_rows.append(row)
        print(uid[:8],row["calls"],row["distinct"],row["boundary"],inserted,flush=True)
        guarded=[restrict(body,arg) for body in plain]
        cases=[("isolated",a,b,plain),("restricted",exclude(a),exclude(b),guarded)]
        cases.append(("pass",a,snapshots[1][1],[plain[0],snapshots[1][2]]))
        if inserted:
            erased=plain[1].replace(b"add nuw nsw i32",b"add nsw i32")
            _,new,again=checked(functions(erased.decode())[NAME],lib,folder)
            require(again==erased and new==next(t["right"] for t in pairs if t!=rec),"paired target")
            cases.append(("erased",a,new,[plain[0],erased]))
        for tag,p,q,(x,y) in cases:
            key=fingerprint(p,q)
            head=dict(id=uid,kind=tag,pair=key,src=digest(x),tgt=digest(y))
            result=census(p,q)
            smaller=tag=="restricted"
            lost=inserted and tag in ("isolated","pass")
            require(result["live"]==(64-smaller)<<70 and result["lost"]==int(lost)<<70 and
                    result["target"]==result["live"]-result["lost"] and
                    not result["different"] and not result["gain"],"unexpected census")
            results.append(dict(head,**result))
            label=fingerprint("context",uid,tag,key)
            if not lost:
                queries.append(dict(id=label,parent=uid,pair=key,kind=tag,left=p,right=q))
                terms.append(dict(id=label,lhs=typed(p),rhs=typed(q),flags=0))
            lhs,rhs=[logs/(label+"-"+k+".ll") for k in ("first","second")]
            lhs.write_bytes(x)
            rhs.write_bytes(y)
            for direction,u,v in (("forward",lhs,rhs),("reverse",rhs,lhs)):
                job=(label+"-"+direction,NAME,u,v,digest(u.read_bytes()),digest(v.read_bytes()))
                rep=validate((job,tv.resolve(),logs,library,180))
                proofs.append(dict(head,direction=direction,status=rep["status"],us=rep["us"]))
                print(uid[:8],tag,direction,rep["status"],flush=True)
    for label,rows in (("sites",census_rows),("counts",results),("alive",proofs)):
        write(out,label,list(rows[0]),rows)
    lines(out/"inputs.jsonl",queries)
    lines(out/"terms.jsonl",terms)
    print(Counter(r["status"] for r in proofs))


if __name__=="__main__":
    ap=ArgumentParser(description=__doc__)
    ap.add_argument("sample",type=Path)
    ap.add_argument("out",type=Path)
    ap.add_argument("--alive",type=Path,required=True)
    ap.add_argument("--library",type=Path)
    opt=ap.parse_args()
    run(opt.sample.resolve(),opt.out.resolve(),opt.alive,opt.library)
