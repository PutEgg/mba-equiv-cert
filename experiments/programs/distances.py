"""Which distances can a real SSA shift take on a defined execution?

A solver proposes witnesses. A concrete word interpreter replays them.
Lean checks that the proposed upper bound contains every admitted distance,
including in the presence of conditional branches and poison propagation.
"""
from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
import subprocess
import time

from .cfg import parse
from .extract import fingerprint,lines
from .ir import functions,lit
from .publish import digest,read,require,write
from .runtime import read as decode
from .terminal_bridge import executed
from .trace_proof import at,typed
from .typed import lean_body
from .whole_lean import conjunction

FIELDS=("id pair side module index event width exact site values upper reachable unknown "
        "witness lean ok native z3_us lean_us").split()


def events(flow,program):
    # Reconstruct the source-level SSA operand, before any safe-count
    # substitution. Respect original block order for instruction indices
    # and topological order for the observation dictionary.
    order=[key for b in flow.blocks for key,z in b.ops
           if z.op=="lshr" and z.args[1].startswith("%")]
    obs=executed(flow,program)
    env={key:"%a"+str(i) for i,(key,_) in enumerate(flow.inputs)}
    result=[None]*len(order)
    pos=0
    for b in flow.order:
        pos+=1
        for key,_,_ in b.phi:
            env[key]=obs[pos][2]
            pos+=1
        for key,z in b.ops:
            here,n,value,valid=obs[pos]
            if key in order:
                x,y=z.args
                data=env[x] if x in env else str(lit(x,n))
                result[order.index(key)]=(pos,n,int("exact" in z.flags),here,valid,env[y],data,value)
            env[key]=value
            pos+=1
    require(pos==len(obs) and all(result),"trace order")
    return result


def lookup(ref,args,ops,k):
    if ref.startswith("%a"):
        return args[int(ref[2:])]
    if ref.startswith("%t"):
        return ops[int(ref[2:])]
    return k(int(ref))


def replay(p,site,points):
    _,n,exact,here,valid,y,x,v=site
    mask=0
    for d,point in points:
        cols=at(p,point)
        args=cols[1:1+len(point)]
        ops=cols[1+len(point):]
        def value(t):
            return lookup(t,args,ops,int)
        require(0<=d<n and value(y)==d and value(here)==value(valid)==1,"inactive shift")
        require(value(x)>>d==value(v) and (not exact or (value(v)<<d)==value(x)),"wrong shift")
        require(not mask>>d&1,"duplicate count")
        mask|=1<<d
    return mask


def search(p,site):
    import z3 as z
    from .runtime_z3 import interpret
    _,n,_,here,valid,count,_,_=site
    args=[z.BitVec("x"+str(i),w) for i,w in enumerate(p["widths"])]
    ops=[]
    _,bad=interpret(decode(p),args,history=ops)
    def val(t,w):
        u=lookup(t,args,ops,lambda k:z.BitVecVal(k,w))
        require(u.size()==w,"operand type")
        return u
    s=z.SolverFor("QF_BV")
    s.set(timeout=5000)
    s.add(z.Not(z.Or(*bad)),val(here,1)==1,val(valid,1)==1)
    points=[]
    pending=0
    for d in range(n):
        answer=s.check(val(count,n)==d)
        if answer==z.sat:
            model=s.model()
            points.append((d,[str(model.eval(a,model_completion=True).as_long()) for a in args]))
        elif answer==z.unknown:
            pending|=1<<d
        else:
            require(answer==z.unsat,"solver outcome")
    return points,pending


def statement(name,p,site,upper):
    _,n,_,here,valid,y,_,_=site
    def ref(t,w):
        if t.startswith("%a"):
            return "x"+t[2:]
        if t.startswith("%t"):
            return "v"+t[2:]
        return f"{int(t)}#{w}"
    inputs=" ".join(f"(x{i} : BitVec {w})" for i,w in enumerate(p["widths"]))
    guards=[]
    code,_,flags=lean_body(typed(p),"v",counts=guards)
    require(not flags,"unexpected instruction flags")
    guards.extend(f"{ref(t,1)} = 1#1" for t in (here,valid))
    c=ref(y,n)
    test=f"BitVec.ult {c} {n}#{n} = true"
    if upper!=(1<<n)-1:
        allowed=[f"{c} = {j}#{n}" for j in range(n) if upper>>j&1]
        test+=" ∧ ("+(" ∨ ".join(allowed) or "False")+")"
    return "\n".join(["import Std","import Std.Tactic.BVDecide","set_option maxRecDepth 8192",
                      "set_option maxHeartbeats 12000000",f"theorem {name} {inputs} :",*code,
                      "    ("+conjunction(guards)+") →","    "+test+" := by",
                      "  bv_decide (config := { timeout := 45, acNf := true })",
                      f"#print axioms {name}",""])

def trial(task):
    dest,t,side,module,index,e=task
    p=t[side]
    start=time.monotonic_ns()
    points,missing=search(p,e)
    mask=replay(p,e,points)
    upper=mask|missing
    search_us=(time.monotonic_ns()-start)//1000
    key=stem(t["id"],side,index)
    path=dest/(key+".jsonl")
    lines(path,({"distance":d,"point":pt} for d,pt in points))
    source=dest/("Dist"+key+".lean")
    theorem="dist_"+key
    source.write_bytes(statement(theorem,p,e,upper).encode())
    start=time.monotonic_ns()
    try:
        proc=subprocess.run(["lean","-j1",source.name],cwd=dest,text=True,capture_output=True,timeout=180)
        log=proc.stdout+proc.stderr
        ok=not proc.returncode and theorem in log and "sorry" not in log
    except subprocess.TimeoutExpired:
        ok=False
        log="timeout"
    source.with_suffix(".log").write_text(log,encoding="utf8")
    us=(time.monotonic_ns()-start)//1000
    r=dict(id=t["id"],pair=t["pair"],side=side,module=module,index=index,event=e[0],width=e[1],
           exact=e[2],site=fingerprint(e),values=mask,upper=upper,reachable=mask.bit_count(),
           unknown=missing.bit_count(),witness=digest(path),lean=digest(source),ok=int(ok),
           native=int("._native." in log),z3_us=search_us,lean_us=us)
    print(t["id"][:8],side,index,e[1],r["reachable"],r["unknown"],int(ok),flush=True)
    return r


def stem(uid,side,index):
    return fingerprint("shift_distances",uid,side,index)


def jobs(root,dest,edits=False):
    for t in read(root/"inputs.jsonl"):
        for side,tag,col in (("left","src","src"),("right","direct","tgt")):
            if edits and side=="right":
                continue
            path=root/"modules"/(t["id"]+"-"+tag+".ll")
            require(digest(path)==t[col],"module hash")
            flow=parse(functions(path.read_text())[t["function"]])
            obs=events(flow,t[side])
            require(len(obs)==t["dynamic" if side=="left" else "target_dynamic"],"site count")
            for index,e in enumerate(obs):
                if not edits or index==t["index"]:
                    yield dest,t,side,t[col],index,e


def run(root,dest,n,edits):
    dest.mkdir(parents=True,exist_ok=False)
    with ProcessPoolExecutor(n) as pool:
        data=list(pool.map(trial,jobs(root,dest,edits)))
    write(dest,"distances",FIELDS,data)
    print(Counter((r["ok"],r["unknown"],r["reachable"]>1) for r in data),flush=True)


if __name__=="__main__":
    ap=ArgumentParser(description=__doc__)
    ap.add_argument("folder",type=Path)
    ap.add_argument("out",type=Path)
    ap.add_argument("--edits",action="store_true")
    ap.add_argument("--jobs",type=int,default=2)
    args=ap.parse_args()
    run(args.folder.resolve(),args.out.resolve(),args.jobs,args.edits)
