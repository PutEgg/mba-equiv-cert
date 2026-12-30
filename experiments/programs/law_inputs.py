"""Post-study weight histograms for the changed returns in J and K.

Compare the prefix and suffix diagram counts. Keep all comparisons,
including a high product that requires separate treatment.
"""
from argparse import ArgumentParser
from collections import Counter
import csv
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import subprocess

from tools.verify_trace import concrete, substitute
from tools.verify_diagram_set import generators
from .basis_count import diagram_histogram
from .basis_polynomial import span
from .blind import prepare, record
from .count_models import schedules
from .extract import fingerprint
from .paired import table
from .post_e import read
from .product_counts import shape
from .trace_proof import at, widths
from .typed import check


def trimmed(t,points,order):
    p,q=t["left"],t["right"]
    ns,w=widths(p)
    def used(a):
        return {u for _,_,args,_,_ in a["ops"] for u in args}|{a["ret"][1]}
    keep=[i for i in range(len(ns)) if "%a"+str(i) in used(p)|used(q)]
    trim=len(ns)-len(keep)
    if not trim:
        return t,points,order,0,0
    mapping={"%a"+str(x):"%a"+str(y) for y,x in enumerate(keep)}
    def trans(a):
        ops=[[op,n,[mapping.get(x,x) for x in args],flags,z] for op,n,args,flags,z in a["ops"]]
        ret,rx=a["ret"]
        return dict(ops=ops,ret=[ret,mapping.get(rx,rx)],widths=[ns[i] for i in keep])
    a,b=trans(p),trans(q)
    xs=[[v[i] for i in keep] for v in points]
    basis,size=generators([at(a,x) for x in xs],w)
    check(widths(a)[1]==w and len(basis)+trim==len(points),"independent unused coordinates")
    ord2=[[keep.index(i),j] for i,j in order if i in keep]
    return dict(t,left=a,right=b),[xs[i] for i in basis],ord2,trim,sum(ns[i] for i in range(len(ns)) if i not in keep)

def groups(meta):
    """For the infrequent cases group 1 reaches the changed return."""
    file = Path(meta["file"]).name
    if file=="bf.c" and meta["function"]=="extu" and meta["stage"]=="early":
        return (2,0)
    if file in ("pr47148.c","pr42006.c"):
        return (1,5)
    if file=="pr38926.c":
        return (1,3)
    return None


def diagrams(t,xs,model,group):
    order,split = list(schedules(t["left"]))[int(model["method"])]
    check(not split and fingerprint(order)==model["order"],"different order")
    t,points,order,free,extra = trimmed(t,xs,order)
    check(not (group and free),"ambiguous branch")
    h,python,c = diagram_histogram(t,points,order,0,high=group)
    hist = Counter()
    for (g,v,b),n in h.items():
        hist[1-g if group else 0,v,b] += n
    request = dict(left=t["left"],right=t["right"],order=order,points=points,subset=group,
                   columns=[list(map(str,col)) for col in zip(*c,strict=True)])
    js = Path(__file__).with_name("law_histogram.mjs")
    val = subprocess.run(["node",str(js)],text=True,check=True,input=json.dumps(request)+"\n",
                         stdout=subprocess.PIPE,timeout=180)
    result = json.loads(val.stdout)
    other = {(g,v,b):int(n) for g,v,b,n in result["data"]}
    check(len(other)==len(result["data"]) and hist==other,"different class counts")
    return hist,free,extra,python,result["nodes"]


def scale_hist(n,d):
    """Relabel x by the odd multiple u. Its low bit is unchanged."""
    out = Counter()
    for c in range(n):
        bits = {0,n-d-1}
        if c>=d:
            bits.add(c-d)
        for seq in product((0,1),repeat=len(bits)):
            z = dict(zip(sorted(bits),seq,strict=True))
            v = 1+2*z[0]+4*((n-c)&1)+8*z.get(c-d,0)
            bad = int(c>0 and z[n-d-1])
            out[0,v,bad] += 1<<(n-len(bits))
    return out


def projection(t,xs,k):
    """Projection to k original trace coordinates, each reduced mod 2."""
    p,j = t["left"],t["site"]
    kind,n,d = shape(p,j)
    fields = [0,1,2]
    if kind=="high":
        fields.extend([3,4+next(i for i,r in enumerate(p["ops"]) if r[0]=="mul"),
                       4+next(i for i,r in enumerate(p["ops"]) if r[0]=="trunc")])
    fields.append(1+len(p["widths"])+j)
    labels = []
    for x in xs:
        values,bad = concrete(p,t["right"],j,x)
        v = sum((values[pos]&1)<<bit for bit,pos in enumerate(fields))
        labels.append(v)
    check(len(fields)==len(span(labels))==k,"insufficient low bits")
    return kind,n,d


FIELDS = "id pair basis k reduced unused bits arg limit python js kind".split()


def study(args):
    root,post,dest = args.selection,args.post,args.output
    cases = {t["id"]:t for t in read(root/"inputs.jsonl")}
    meta = {t["id"]:t for t in read(root/"ledger.jsonl") if t["decision"]=="keep"}
    models = {r["id"]:r for r in table(root/"models/models.csv")}
    traces = {r["id"]:r for r in table(root/"proofs/results.csv")}
    repairs = {r["id"]:r for r in table(post/"repair/repair.csv")}
    products = {r["id"]:r for r in table(post/"product.csv")}
    check(cases.keys()==meta.keys()==models.keys()==traces.keys(),"selection mismatch")
    dest.mkdir(parents=True,exist_ok=False)
    with (dest/"weights.csv").open("x",encoding="ascii",newline="") as h, \
         (dest/"coverage.csv").open("x",encoding="ascii",newline="") as f:
        log = csv.writer(h,lineterminator="\n")
        log.writerow("id active label bad weight".split())
        summary = csv.DictWriter(f,fieldnames=FIELDS,lineterminator="\n")
        summary.writeheader()
        for uid,t in cases.items():
            trace,model = repairs.get(uid,traces[uid]),products.get(uid,models[uid])
            n,m = int(model["live"]),int(model["different"])
            check(trace["pair"]==model["pair"]==t["pair"]==fingerprint(t["left"],t["right"])
                  and substitute(t["left"],t["site"])==t["right"] and
                  (int(trace["high"])>0)==(m>0) and model["lost"]==model["gain"]=="0","unmatched input")
            if not m:
                continue
            if uid in repairs:
                path = post/"repair"/(uid+".jsonl")
            else:
                path = root/"proofs"/(uid+"-goal.jsonl")
            obj = json.loads(path.read_bytes())
            xs = obj["certificate"]["points"]
            check(obj["program"]==t["left"] and obj["site"]==t["site"] and
                  sha256(record(xs)).hexdigest()==trace["basis"] and len(xs)==int(trace["k"]),"point list")
            group = groups(meta[uid])
            k = len(xs)
            print(uid[:8],k,end=" ",flush=True)
            if uid in products:
                kind,w,d = projection(t,xs,k)
                hist = scale_hist(w,d) if kind=="scale" else None
                free = extra = py = js = 0
            else:
                kind = "diagram"
                hist,free,extra,py,js = diagrams(t,xs,model,group)
            if hist is not None:
                check(sum(hist.values())<<extra==n and
                      sum(v for (g,l,b),v in hist.items() if b)<<extra==m and
                      len(span(v for g,v,b in hist))==k-free and
                      len(span(v for g,v,b in hist if b))+free==int(trace["high"]) and
                      k-len(span(v for g,v,b in hist if not b))-free==int(trace["low"]),"model or rank")
                for (g,v,b),value in sorted(hist.items()):
                    log.writerow((uid,g,v,b,value))
            arg,low = group or (-1,-1)
            summary.writerow(dict(id=uid,pair=t["pair"],basis=trace["basis"],k=k,reduced=k-free,
                                  unused=free,bits=extra,arg=arg,limit=low,python=py,js=js,kind=kind))
            print(kind,py,js,len(hist or ()),flush=True)


if __name__=="__main__":
    ap = ArgumentParser(description=__doc__)
    for name in ("selection","post","output"):
        ap.add_argument(name,type=Path)
    prepare()
    study(ap.parse_args())
