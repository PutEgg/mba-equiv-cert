"""Exploratory partition replay for the over-budget body.

The candidate generator proposes points, then searches for violations of
their triangular equations over decision diagrams with fixed counts. Only
joint replay on the original program establishes the reported quantities.
"""
from argparse import ArgumentParser
import csv
from functools import lru_cache
from hashlib import sha256
from pathlib import Path
from random import Random
import sys

from experiments.check_sets import separators
from tools.verify_barrel import Diagram
from tools.verify_count_cone import cone
from tools.verify_diagram_set import generators
from tools.verify_trace import evaluate, fixed_inputs, grouped, partition_bound, substitute
from .blind import record
from .count_models import exact, independent
from .exposure import certify, columns as normal, insert, packed
from .extract import fingerprint
from .incremental import certificate, appended
from .observation import augment, order
from .post_e import read
from .trace_bundle import replay, scaled, sparse
from .trace_proof import at, columns, widths
from .typed import check

PART = [2,5]


def uncovered(d,live,words,w,col):
    # Search the original two cofactors. Use no differences between
    # the branches, so that the returned bit choices are a real input.
    mask = (1<<w)-1
    def combine(terms):
        tally = {}
        for u,x in terms:
            if u:
                tally[u] = (tally.get(u,0)+x)&mask
        return tuple(sorted((u,t) for u,t in tally.items() if t))

    @lru_cache(200000)
    def descend(g,items):
        if not g or not items:
            return None
        if items[-1][0]==1:
            tail = []
            while g>1:
                i,l,r = d.nodes[g]
                if not l:
                    tail.append(i)
                g = l or r
            return tuple(tail)
        u,l,r = d.nodes[g]
        top = min(u,*(d.nodes[v][0] for v,_ in items))
        for i,root in [(1,l),(2,r)]:
            child = combine((d.nodes[v][i] if d.nodes[v][0]==top else v,x) for v,x in items)
            witness = descend(root if u==top else g,child)
            if witness is not None:
                return (top,)+witness if i==2 else witness
        return None
    expr = combine((v,q<<i) for q,word in zip(col,words,strict=True) if q
                   for i,v in enumerate(word) if v)
    proof = descend(live,expr)
    descend.cache_clear()
    return proof


def diagrams(t):
    p,q,j = t["left"],t["right"],t["site"]
    ns,_ = widths(p)
    arg,bits = partition_bound(p,PART)
    for u in range(1<<bits):
        axis = grouped(ns,arg,u)
        d = Diagram(axis)
        try:
            inputs = fixed_inputs(d,ns,axis,arg,u)
            live,fail,words = evaluate(p,q,j,d,inputs)
            yield u,d,live,fail,words
        finally:
            d.ite.cache_clear()
            del d.ite


def refine(t,tests,kind):
    p = t["left"]
    ns,_ = widths(p)
    if not tests:
        return []
    out = []
    for u,d,live,bad,words in diagrams(t):
        if kind=="fail":
            live = bad
        elif kind=="pass":
            live = d.both(live,d.inv(bad))
        data = words if kind=="word" else words[:-1]
        for bits,col in tests:
            sample = uncovered(d,live,data,bits,col)
            if sample is None:
                continue
            xs = [0]*len(ns)
            xs[PART[0]] = u
            for v in sample:
                a,k = d.order[v]
                xs[a] |= 1<<k
            out.append(list(map(str,xs)))
            if len(out)>=12:
                return out
    return out


def initial(t):
    rng = Random(1)
    for i in range(1100):
        x,y = rng.getrandbits(64),rng.getrandbits(64)
        for _ in range((i//8)%5):
            y |= rng.getrandbits(64)
        c = rng.choice([0,1,2,3,rng.randrange(32),rng.randrange(32),rng.randrange(32)])
        yield list(map(str,[x,y,c]))


def proposal(t):
    p,q,j = t["left"],t["right"],t["site"]
    ns,w = widths(p)
    check(ns==[64,64,32] and q==substitute(p,j) and fingerprint(p,q)==t["pair"],"different goal")
    pool = [(pt,augment(p,q,pt)) for pt in initial(t)]
    old = -1
    while True:
        chosen,size = generators([r[:-1] for _,r in pool],w)
        check(size>old,"missing source growth")
        old = size
        pts = [pool[i][0] for i in chosen]
        matrix = [pool[i][1][:-1] for i in chosen]
        constraints = columns(matrix,w,p)
        print("source",len(chosen),size,len(constraints),flush=True)
        extra = refine(t,constraints,"base")
        if not extra:
            break
        pool.extend((pt,augment(p,q,pt)) for pt in extra)
    c = separators(matrix,w)
    colors = []
    for want in range(2):
        pivots,reps = {},[]
        def add(pt,r):
            if r[-1]==want and insert(pivots,packed(r[:-1],c,w)):
                reps.append(pt)
        for pt,r in pool:
            add(pt,r)
        while len(pivots)<len(pts):
            before = len(pivots)
            tests = list(normal(matrix,c,w,list(pivots.values())))
            fresh = refine(t,tests,"fail" if want else "pass")
            print("color",want,before,len(fresh),flush=True)
            if not fresh:
                break
            for v in fresh:
                row = augment(p,q,v)
                pool.append((v,row))
                add(v,row)
            check(before<len(pivots),"missing color growth")
        colors.append(reps)
    lo,hi,hits,forms = certify(p,q,pts,colors,size)
    print("range",lo,hits,hi,flush=True)
    # All old inputs remain in both proposed extensions.
    full,pos = appended(t)
    sources = [at(full,pt) for pt in pts]
    marked = [augment(p,q,v) for v in pts]
    bits = []
    values = []
    seen = order(sources,w)
    for pt,row in pool:
        if not bits and generators(marked+[row],w)[1]==size+w:
            bits = [pt]
        val = at(full,pt)
        result = generators(sources+[val],w)[1]
        if result>seen:
            seen,values = result,[pt]
        if bits and seen>=size+w-1:
            break
    check(bits,"missing full bit lift")
    word_old = -1
    while True:
        h,col = certificate(sources+[at(full,v) for v in values],w,size,pos)
        print("word",h,flush=True)
        check(h>word_old,"word growth")
        word_old = h
        newer = refine(t,[(w,col)],"word")
        if not newer:
            break
        values = [newer[0]]
    cert = dict(points=pts,base=scaled(constraints,w),extension=[sparse(col)],extra=values,
                colors=[dict(points=x,normal=scaled(qs,w)) for x,qs in zip(colors,forms,strict=True)],
                flag=bits,partition=PART)
    need = dict(k=len(pts),log_card=size,word=len(pts)+len(values),flag=len(pts)+1,
                low=lo,hits=hits,high=hi)
    return dict(program=p,site=j,certificate=cert),need

def counts(p,q,ns,k,b):
    # Project data off the legal-count check, retaining all ordinary
    # count computations. Both programs were type checked above.
    order = [[i,j] for i,n in enumerate(ns) for j in range(n)]
    left,right = cone(p),cone(q)
    global_count,_ = exact(left,right,order)
    separate = independent(left,right,order)
    check(global_count=={i:int(v) for i,v in separate["counts"].items()},"count domain")
    check(global_count["live"]==global_count["target"]==1<<(sum(ns)-ns[k]+b)
          and not global_count["lost"] and not global_count["gain"],"not a full partition")

    def specialize(src,x):
        # The measured parameter is last. Every case still includes the
        # complete marker as well as the original arithmetic.
        param = "%a"+str(k)
        check(k==len(ns)-1 and src["ret"][1]!=param,"parameter position")
        ops = [[op,w,[str(x) if t==param else t for t in args],f,dst]
               for op,w,args,f,dst in src["ops"]]
        return dict(widths=ns[:-1],ops=ops,ret=src["ret"])

    rows = []
    for x in range(1<<b):
        a,z = specialize(p,x),specialize(q,x)
        order = [list(t) for t in grouped(ns,k,x)]
        answer,nodes = exact(a,z,order)
        other = independent(a,z,order)
        check({i:int(v) for i,v in other["counts"].items()}==answer,"per-part counts")
        check(answer["live"]==answer["target"]==1<<sum(ns[:-1]),"part size")
        rows.append(dict(part=x,python=nodes,js=other["nodes"],**answer))
    check(sum(r["live"] for r in rows)==global_count["live"],"partition size")
    return rows


def report(file,rows):
    with file.open("x",encoding="ascii",newline="") as fp:
        tab = csv.DictWriter(fp,fieldnames=list(rows[0]),lineterminator="\n")
        tab.writeheader()
        tab.writerows(rows)


def run(args):
    sys.setrecursionlimit(20000)
    t, = read(args.folder/"inputs.jsonl")
    out = args.output
    out.mkdir(parents=True,exist_ok=False)
    msg,want = proposal(t)
    wire = record(msg)
    (out/"partitioned.jsonl").write_bytes(wire)
    ans = dict(id=t["id"],pair=t["pair"],proof=sha256(wire).hexdigest(),size=len(wire),**want)
    for lang in ("python","js"):
        label,detail = replay(lang,wire,want,180)
        check(label=="verified","missing joint verification")
        ans[lang] = detail["nodes"]
    parts = counts(t["left"],t["right"],t["left"]["widths"],*PART)
    report(out/"replay.csv",[ans])
    report(out/"parts.csv",parts)
    print(want,"peak nodes",ans["python"],ans["js"])
    print("failures",sum(r["different"] for r in parts),"of",sum(r["live"] for r in parts))


if __name__=="__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("folder",type=Path)
    ap.add_argument("output",type=Path)
    run(ap.parse_args())
