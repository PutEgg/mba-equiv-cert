"""Testing on paired acyclic traces. Only the proposal needs matroid intersection.

The consumers check the four spanning sets, two volumes after adding old
points, and a cut on guard cells, independently of this selection routine.
"""
from argparse import ArgumentParser
from collections import Counter, deque
from concurrent.futures import ProcessPoolExecutor
import csv
from hashlib import sha256
from pathlib import Path
import json
from random import Random
import resource
import signal
import subprocess
import sys
import time

from experiments.check_sets import separators
from tools.verify_barrel import Limit
from tools.verify_diagram_set import generators, LayerLimit, at, widths
from tools.verify_transfer import cells, project, transform, volume
from tools.verify_trace import partition_bound
from .barrel import points
from .count_models import schedules
from .extract import fingerprint
from .run import ROOT,dumps
from .runtime_check import alarm
from .typed import check

METRICS="w source target joint lower shared add_target add_source volume left right".split()


def reduce_word(table,x):
    support=0
    while x and x.bit_length() in table:
        v,mask=table[x.bit_length()]
        x^=v
        support^=mask
    return x,support


def pivots(vecs,indices):
    basis={}
    for j,t in enumerate(indices):
        v,other=reduce_word(basis,vecs[t])
        if v:
            basis[v.bit_length()]=(v,other^(1<<j))
    return basis


def maximum(x,y):
    """A common independent set and a cut on the finite candidate ground set."""
    check(len(x)==len(y),"parallel labels")
    ground=set(range(len(x)))
    selected=set()
    while True:
        members=sorted(selected)
        outside=sorted(ground-selected)
        a,b=(pivots(z,members) for z in (x,y))
        check(len(a)==len(b)==len(members),"invalid augmentation")
        left={j:reduce_word(a,x[j])for j in outside}
        right={j:reduce_word(b,y[j])for j in outside}
        back={j:None for j in outside if left[j][0]}
        todo=deque(back)
        pos={j:i for i,j in enumerate(members)}
        while todo:
            j=todo.popleft()
            if j in selected:
                nexts=(u for u in outside if left[u][1]>>pos[j]&1)
            elif right[j][0]:
                while j is not None:
                    selected.symmetric_difference_update([j])
                    j=back[j]
                break
            else:
                nexts=(u for u in members if right[j][1]>>pos[u]&1)
            for u in nexts:
                if u not in back:
                    back[u]=j
                    todo.append(u)
        else:
            cut=set(back)
            check(len(pivots(x,ground-cut))+len(pivots(y,cut))==len(members),"cut")
            return members,cut


def complete(labels,indices):
    result=list(indices)
    table=pivots(labels,result)
    for j,z in enumerate(labels):
        v,_=reduce_word(table,z)
        if v:
            table[v.bit_length()]=(v,0)
            result.append(j)
    return result


def labels(rows,basis,w):
    sep=separators([rows[j] for j in basis],w)
    high=1<<(w-1)
    mask=(1<<w)-1
    columns=[[(k,t)for k,t in enumerate(v)if t]for v in zip(*sep,strict=True)]
    result=[]
    for row in rows:
        value=0
        for j,c in enumerate(columns):
            r=sum(row[k]*t for k,t in c)&mask
            check(r in (0,high),"not a quotient label")
            value|=(r==high)<<j
        result.append(value)
    return result


def choose(p,groups,w):
    # The full ground set can be exponentially larger. Use only concrete
    # representatives returned by the local span calculation.
    rows=sum(groups,[])
    d=1+len(p["widths"])
    check(rows and len({tuple(r[1:d]) for r in rows})==len(rows),"no or duplicate input")
    joint,_=generators(rows,w)
    def projected(part):
        chosen,_=generators([part[i]for i in joint],w)
        basis=[joint[i] for i in chosen]
        return basis,labels(part,basis,w)
    (a,x),(b,y)=(projected(part) for part in project(p,rows))
    common,side=maximum(x,y)
    both=sorted(set(complete(x,common))|set(complete(y,common)))
    check(len(both)==len(a)+len(b)-len(common),"wrong sharing")
    # Prefer a cut that is constant on each prefix. The verifiers will
    # compute its actual lower bound on the entire domain.
    u=pivots(x,sorted(set(range(len(rows)))-side))
    v=pivots(y,sorted(side))
    cut=[]
    i=0
    for cell in groups:
        inds=range(i,i+len(cell))
        first=all(not reduce_word(u,x[j])[0] for j in inds)
        second=all(not reduce_word(v,y[j])[0] for j in inds)
        cut.append(int(not first and second))
        i+=len(cell)
    # Repartition whole cells when individual assignments from a cell
    # have different roles in the finite exchange search.
    if len(groups)<=8 and len(common)<min(len(a),len(b)):
        grid=[j for j,g in enumerate(groups) for _ in g]
        def price(c):
            return (len(pivots(x,[h for h,k in enumerate(grid) if not c[k]]))+
                    len(pivots(y,[h for h,k in enumerate(grid) if c[k]])))
        best=price(cut)
        for z in range(1<<len(groups)):
            if best==len(common):
                break
            alt=[z>>j&1 for j in range(len(groups))]
            cost=price(alt)
            if cost<best:
                cut,best=alt,cost
    include=sorted(set(both+joint))
    lookup={t:i for i,t in enumerate(include)}
    def keys(indices):
        return [lookup[t]for t in indices]
    return dict(points=[[str(v) for v in rows[i][1:d]]for i in include],
                joint=keys(joint),source=keys(a),target=keys(b),shared=keys(both),cut=cut)


def enrich(p,q,groups,order,split,w,proof):
    """Keep a subfamily spanning the observed binary rank-one products."""
    ns=p["widths"]
    d=1+len(ns)
    rows=sum(groups,[])
    observed={tuple(r[1:d]) for r in rows}
    extra=[]
    pool=list(points(ns))
    random=Random(30122026)
    for _ in range(256):
        pool.append([str(random.getrandbits(n if random.randrange(2) else min(5,n))) for n in ns])
    for point in pool:
        nums=tuple(map(int,point))
        if nums in observed:
            continue
        observed.add(nums)
        try:
            extra.append(at(p,point)+at(q,point)[d:])
        except ValueError:
            continue
    if not extra:
        return proof
    joined=rows+extra
    x,y=project(p,joined)
    a=generators(x[:len(rows)],w)[0]
    b=generators(y[:len(rows)],w)[0]
    sx,sy=labels(x,a,w),labels(y,b,w)
    # Eliminate on outer products over F2. A row already in the span
    # cannot invalidate a cut that covers all retained rows.
    table={}
    extended=[list(g) for g in groups]
    for i,(l,r) in enumerate(zip(sx,sy,strict=True)):
        z=sum(r<<(j*len(b)) for j in range(len(a)) if l>>j&1)
        v,_=reduce_word(table,z)
        if v:
            table[v.bit_length()]=(v,0)
            if i>=len(rows):
                row=joined[i]
                cell=sum(((row[1+t]>>bit)&1)<<j for j,(t,bit) in enumerate(order[:split]))
                extended[cell].append(row)
    value=choose(p,extended,w)
    return value if len(value["shared"])<len(proof["shared"]) else proof

def specialization(p,q):
    # One deterministic plan. Applies only after totalizing flags.
    w=max(widths(p)[1],widths(q)[1])
    for i,n in enumerate(p["widths"]):
        if n!=w:
            continue
        x="%a"+str(i)
        uses=[t for z in (p,q) for t in z["ops"] if x in t[2]]
        if not uses or not all(op=="mul" and n==w and fs==[] and not m and args.count(x)==1
                                and args[1-args.index(x)].isdecimal() for op,n,args,fs,m in uses):
            continue
        ks=[int(args[1-args.index(x)]) for _,_,args,_,_ in uses]
        odd={k//(k&-k) for k in ks if k}
        if len(odd)==1 and 1 not in odd:
            return ["unit",i,str(odd.pop())]
    if len(p["widths"])<12:
        for i,t in enumerate(p["ops"]):
            if t[0]!="mul" or any(not a.startswith("%") for a in t[2]):
                continue
            for j,u in enumerate(q["ops"]):
                if u[0]!="mul":
                    continue
                mode=["product",i,j]
                try:
                    transform(p,q,mode)
                except ValueError:
                    continue
                return mode
    good=[]
    for i,n in enumerate(p["widths"]):
        try:
            partition_bound(p,[i,min(n,6)])
        except (ValueError,Limit):
            continue
        for k in range(min(n,6)+1):
            try:
                partition_bound(p,[i,k])
            except (ValueError,Limit):
                continue
            if k>0 and n>k:
                good.append((k,i))
            break
    if good:
        k,i=min(good)
        return ["count",i,k]
    return []


def actual(p,q,groups,w):
    # Try to attain a span computed with a free value in place of the
    # product, using only actual inputs to the unchanged programs.
    ns=p["widths"]
    d=len(ns)+1
    rows=sum(groups,[])
    bound=volume(rows,w)
    rng=Random(128024)
    pool=[[str(x)for x in row[1:d]]for row in rows]+list(points(ns))
    for _ in range(192):
        pool.append([str(rng.getrandbits(n if rng.randrange(2) else min(n,5))) for n in ns])
    seen=set()
    basis=[]
    for point in pool:
        if tuple(point) in seen:
            continue
        seen.add(tuple(point))
        try:
            row=at(p,point)+at(q,point)[d:]
        except ValueError:
            continue
        basis.append(row)
        keep,size=generators(basis,w)
        basis=[basis[j]for j in keep]
        if size==bound:
            return [basis]
    raise LooseBound()


def plans(p,q,code):
    if code=="assist":
        mode=specialization(p,q)
        if not mode:
            return
        if mode[0]=="count":
            yield mode,[],mode[2]
            return
        left,_,_=transform(p,q,mode)
    else:
        mode=[]
        left=p
    for order,split in schedules(left):
        if mode and mode[0]=="product" and split:
            break
        yield mode,order,split


class LooseBound(Exception):
    pass


class NoSharedInput(Exception):
    pass


def propose(p,q,order,split,mode=None):
    mode=mode or []
    w,groups=cells(p,q,order,split,mode)
    if not any(groups):
        raise NoSharedInput()
    if mode and mode[0]=="product":
        groups=actual(p,q,groups,w)
    certificate=choose(p,groups,w)
    if not mode and len(certificate["shared"])>max(len(certificate[t])for t in ("source","target")):
        certificate=enrich(p,q,groups,order,split,w,certificate)
    return dict(order=order,split=split,mode=mode,**certificate)


def replay(p,q,proof,seconds=90):
    cmdpy=[sys.executable,"-B","-O",ROOT/"tools/verify_transfer.py"]
    cmdjs=["node",ROOT/"tools/verify_transfer.mjs"]
    def wire(c):
        return (dumps(dict(left=p,right=q,proof=c))+"\n").encode()
    data=wire(proof)
    invalid=wire(dict(proof,joint=proof["joint"][:-1]))+wire(dict(proof,shared=[]))
    result=[]
    for cmd in (cmdpy,cmdjs):
        try:
            t=subprocess.run(cmd,input=data+invalid,capture_output=True,timeout=seconds)
        except subprocess.TimeoutExpired:
            return "timeout",None,None
        out=t.stdout.splitlines()
        if t.returncode or len(out)!=3:
            return "process",None,None
        check(out[1:]==[b"REJECTED",b"REJECTED"],"mutation accepted")
        if out[0]==b"REJECTED":
            return "rejected",None,None
        answer=json.loads(out[0])
        check(set(answer)==set(METRICS),"metrics")
        result.append(answer)
    check(result[0]==result[1],"disagreement")
    return "verified",result[0],data

def attempt(job):
    t,out,code=job
    resource.setrlimit(resource.RLIMIT_CORE,(0,0))
    sys.setrecursionlimit(10000)
    signal.signal(signal.SIGALRM,alarm)
    p,q=t["left"],t["right"]
    check(t["pair"]==fingerprint(p,q),"wrong pair")
    r=dict(id=t["id"],pair=t["pair"],wave=t["wave"],plan=code,status="size",tries="",method=-1,
           split=-1,proof="",bytes=0,us=0,**{k:-1 for k in METRICS})
    start=time.monotonic()
    if max(len(x["ops"])for x in (p,q))<=80:
        tries=[]
        r["status"]="inapplicable"
        for i,(mode,order,split) in enumerate(plans(p,q,code)):
            if time.monotonic()-start>=150:
                break
            r.update(method=i,split=split,plan=mode[0] if mode else "direct")
            try:
                signal.setitimer(signal.ITIMER_REAL,25)
                proof=propose(p,q,order,split,mode)
            except LooseBound:
                r.update(status="loose")
                tries.append("LooseBound")
                continue
            except NoSharedInput:
                tries.append("Empty")
                r.update(status="empty")
                break
            except (TimeoutError,Limit,LayerLimit,MemoryError,RecursionError) as e:
                tries.append(type(e).__name__)
                r.update(status="budget")
                continue
            finally:
                signal.setitimer(signal.ITIMER_REAL,0)
            status,answer,data=replay(p,q,proof)
            tries.append(status)
            r.update(status=status)
            if status=="verified":
                with (out/(t["id"]+".jsonl")).open("xb") as fp:
                    fp.write(data)
                r.update(proof=sha256(data).hexdigest(),bytes=len(data),**answer)
                break
        r["tries"]=" ".join(tries)
    r["us"]=int(1e6*(time.monotonic()-start))
    print(t["id"][:8],r["status"],r["source"],r["target"],r["joint"],r["lower"],r["shared"],
          r["add_target"],r["add_source"],flush=True)
    return r


def run(opt):
    out=opt.output
    out.mkdir(parents=True,exist_ok=False)
    data=[(json.loads(l),out,"assist" if opt.assist else "direct") for f in opt.folders for l in (f/"inputs.jsonl").read_text().splitlines()]
    with ProcessPoolExecutor(opt.jobs) as pool:
        results=list(pool.map(attempt,data))
    with (out/"transfer.csv").open("x",encoding="ascii",newline="") as fp:
        names="id pair wave plan status tries method split proof bytes us".split()+METRICS
        tab=csv.DictWriter(fp,fieldnames=names,lineterminator="\n")
        tab.writeheader()
        tab.writerows(results)
    print(Counter(r["status"]for r in results))


if __name__=="__main__":
    ap=ArgumentParser(description=__doc__)
    ap.add_argument("output",type=Path)
    ap.add_argument("folders",type=Path,nargs="+")
    ap.add_argument("--jobs",type=int,default=3)
    ap.add_argument("--assist",action="store_true")
    run(ap.parse_args())
