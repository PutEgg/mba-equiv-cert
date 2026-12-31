"""Independent checks for the four versions of each real shift site."""
from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
import resource
import subprocess
import time

from .alive import validate
from .extract import fingerprint
from .publish import read, write, require, digest
from .roundtrip import NAME
from .runtime import read as parse
from .trace_proof import typed
from .typed import lean_body
from .whole_lean import conjunction

CASES=("left","right","exact_term","both_term")
CHECKS="live sign_hit exact_hit combined_hit union lost n0 n1 n2 n3".split()
FIELDS=["id","pair","exact","both",*CHECKS,"z3_us","lean","ok","native","lean_us"]
LLVM="id parent pair kind src tgt status us".split()


def relation(t):
    name="edits_"+t["id"]
    ns=t["left"]["widths"]
    args=" ".join(f"(x{i} : BitVec {w})"for i,w in enumerate(ns))
    lines=["import Std","import Std.Tactic.BVDecide","set_option maxRecDepth 8192",
           "set_option maxHeartbeats 12000000",f"theorem {name} {args} :"]
    terms=[]
    for letter,k in zip(("a","b","c","d"),CASES,strict=True):
        counts=[]
        code,ret,flags=lean_body(typed(t[k]),letter,counts=counts)
        require(t[k]["widths"]==ns and not flags and counts,"compiler guards")
        lines.extend(code)
        terms.append((ret,"("+conjunction(counts)+")"))
    (a,g),(b,h),(c,r),(d,s)=terms
    lines+=[f"    {g} →",f"    ({r} → {c} = {a}) ∧",
            f"    ({s} ↔ {r} ∧ {h}) ∧",f"    ({s} → {d} = {b}) := by",
            "  bv_decide (config := { timeout := 45, acNf := true })",
            f"#print axioms {name}",""]
    return "\n".join(lines)


def solver(t):
    import z3 as z
    from .runtime_z3 import interpret
    xs=[z.BitVec("v"+str(i),n) for i,n in enumerate(t["left"]["widths"])]
    def pair(k):
        val,bad=interpret(parse(t[k]),xs)
        return val,z.Not(z.Or(*bad))
    (a,g),(b,h),(c,r),(d,s)=map(pair,CASES)
    A=z.Or(z.Not(h),b!=a)
    B=z.Or(z.Not(r),c!=a)
    C=z.Or(z.Not(s),d!=a)
    conditions=[z.BoolVal(True),A,B,C,
                z.Or(z.And(r,a!=c),s!=z.And(h,r),z.And(s,d!=b),C!=z.Or(A,B)),z.Not(h)]
    for i in range(4):
        conditions.append(z.And(A if i&1 else z.Not(A),B if i&2 else z.Not(B)))
    answers={}
    for k,u in zip(CHECKS,conditions,strict=True):
        solve=z.SolverFor("QF_BV")
        solve.set(timeout=20000)
        solve.add(g,u)
        answers[k]=str(solve.check())
        require(answers[k] in ("sat","unsat","unknown"),"status")
    return answers


def trial(task):
    folder,dest,t,tv,lib=task
    resource.setrlimit(resource.RLIMIT_CORE,(0,0))
    key=t["id"]
    row={k:t[k]for k in ("id","pair","exact","both")}
    queries=[]
    for kind,field,path,hashkey in [("signed","pair","direct","tgt"),
                                    ("exact","exact","exact","exact_hash"),
                                    ("combined","both","both","both_hash")]:
        ref="right" if path=="direct" else path+"_term"
        x=folder/"modules"/(key+"-src.ll")
        y=folder/"modules"/(key+"-"+path+".ll")
        require((digest(x),digest(y))==(t["src"],t[hashkey])
                and fingerprint(t["left"],t[ref])==t[field],"target")
        query=(fingerprint(key,kind),NAME,x,y,digest(x),digest(y))
        result=validate((query,tv,dest/"logs",lib))
        queries.append(dict(result,parent=key,pair=t[field],kind=kind))
    start=time.monotonic_ns()
    row.update(solver(t))
    row["z3_us"]=(time.monotonic_ns()-start)//1000
    path=dest/("Check"+key+".lean")
    path.write_bytes(relation(t).encode())
    row["lean"]=digest(path)
    start=time.monotonic_ns()
    try:
        q=subprocess.run(["lean","-j1",path.name],cwd=dest,capture_output=True,text=True,timeout=180)
        log=q.stdout+q.stderr
        ok=not q.returncode and key in log and "sorry" not in log
    except subprocess.TimeoutExpired:
        log="process timeout"
        ok=False
    path.with_suffix(".log").write_text(log,encoding="utf8")
    row.update(ok=int(ok),native=int("._native." in log),lean_us=(time.monotonic_ns()-start)//1000)
    print(key[:8],row["live"],row["union"],row["ok"],flush=True)
    return row,queries


def run(folder,dest,tv,lib,n):
    (dest/"logs").mkdir(parents=True,exist_ok=False)
    inputs=read(folder/"inputs.jsonl")
    with ProcessPoolExecutor(n) as pool:
        rows=list(pool.map(trial,[(folder,dest,t,tv,lib) for t in inputs]))
    write(dest,"checks",FIELDS,[t for t,_ in rows])
    write(dest,"edits",LLVM,[q for _,data in rows for q in data])
    print(Counter((r["union"],r["ok"],r["native"])for r,_ in rows))
    print(Counter((q["kind"],q["status"]) for _,data in rows for q in data))


if __name__=="__main__":
    ap=ArgumentParser(description=__doc__)
    for k in ("sites","output","alive"):
        ap.add_argument(k,type=Path)
    ap.add_argument("--library",type=Path)
    ap.add_argument("--jobs",type=int,default=2)
    opts=ap.parse_args()
    run(opts.sites.resolve(),opts.output.resolve(),opts.alive.resolve(),opts.library,opts.jobs)
