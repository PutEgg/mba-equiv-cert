"""Post-study support enumeration for the projected L comparisons.

Find every projected label and one witness. Recount all weights with the
JavaScript implementation, including a direct count of each projection.
Extend the concrete proposal pool on the complete support and replay the
result with both checkers.
"""
from argparse import ArgumentParser
from collections import Counter
from pathlib import Path
import sys

from experiments.check_sets import separators
from tools.verify_barrel import Diagram
from tools.verify_diagram_set import at, generators
from tools.verify_trace import evaluate
from tools.verify_transfer import joint, observed
from .basis_count import coordinates, histogram
from .extract import fingerprint
from .observations import check
from .paired import table
from .path_order import orders
from .publish import digest, read, require, write
from .rescue_stages import SCORE, save
from .stage_law import recover, run_node
from .transfer import choose, labels, maximum

FIELDS = "id pair label source target weight".split()
SUMMARY = "id pair classes inputs python js_joint js_source js_target common samples".split()


def witnesses(d,ns,roots):
    """One prefix per tuple of residual functions. Unvisited bits are zero."""
    stack=[(tuple(roots),[0]*len(ns))]
    seen=set()
    result={}
    while stack:
        residual,values=stack.pop()
        if not residual[0] or residual in seen:
            continue
        seen.add(residual)
        i=min(d.nodes[x][0] for x in residual)
        if i==len(d.order):
            v=sum(x<<j for j,x in enumerate(residual[1:]))
            result[v]=list(map(str,values))
            continue
        arg,b=d.order[i]
        for bit in (1,0):
            nodes=tuple(d.nodes[x][bit+1] if d.nodes[x][0]==i else x for x in residual)
            vs=values.copy()
            vs[arg]|=bit<<b
            stack.append((nodes,vs))
    return result


def embed(dims,indices,rows,w):
    sep=separators(rows,w)
    require(len(indices)==len(sep) and len(indices)==len(set(indices)),"column selection")
    full=[[0]*len(rows) for _ in range(dims)]
    for i,col in zip(indices,sep,strict=True):
        full[i]=col
    return full


def python_count(p,order,c,w):
    d=Diagram(order)
    ns=p["widths"]
    try:
        arg={tuple(bit):d.intern(i,0,1)for i,bit in enumerate(order)}
        xs=[tuple(arg[i,b]for b in range(n))for i,n in enumerate(ns)]
        live,bad,trace=evaluate(p,p,0,d,xs)
        require(not bad,"self comparison")
        roots=coordinates(d,live,trace[:-1],c,w)
        hist=histogram(d,[live,*roots])
        weights={sum(t<<i for i,t in enumerate(bits)):n for bits,n in hist.items()}
        points=witnesses(d,ns,[live,*roots])
        require(0 not in weights and weights.keys()==points.keys(),"label coverage")
        return weights,points,len(d.nodes)
    finally:
        d.ite.cache_clear()
        del d.ite


def one(msg):
    p,q,cols,z=(msg[t] for t in ("left","right","columns","proof"))
    pts=[z["points"][i] for i in z["joint"]]
    u,w=joint(p,q)
    d=1+len(p["widths"])
    n=d+len(u["ops"])
    order=next(orders(p))
    prefix=list(range(d))
    left=[d+i for i in cols[0]]
    right=[d+len(p["ops"])+i for i in cols[1]]
    maps=[prefix+left,prefix+right]

    def matrices(points):
        a,b=[observed(t,[at(t,x) for x in points],c) for t,c in zip((p,q),cols,strict=True)]
        return a,b,[x+y[d:] for x,y in zip(a,b,strict=True)]

    a,b,rows=matrices(pts)
    c=embed(n,prefix+left+right,rows,w)
    counts,points,size=python_count(u,order,c,w)
    js=[run_node(u,pts,order,c,counts)]
    tags=[]
    for part,indices in zip((a,b),maps,strict=True):
        basis=generators(part,w)[0]
        change=labels(part,basis,w)
        projected={v:recover(v,change) for v in counts}
        weights=Counter()
        for v,mass in counts.items():
            weights[projected[v]]+=mass
        col=embed(n,indices,[part[j] for j in basis],w)
        js.append(run_node(u,[pts[i] for i in basis],order,col,weights))
        tags.append(projected)
    v=sorted(counts)
    _,_,all_rows=matrices([points[j] for j in v])
    # Check each concrete witness in the original joint coordinates.
    require(labels(rows+all_rows,list(range(len(rows))),w)[len(rows):]==v,"wrong representative")
    common,_=maximum([tags[0][j] for j in v],[tags[1][j] for j in v])
    template=dict(p,ops=[p["ops"][i] for i in cols[0]])
    proof=choose(template,[all_rows],w)
    proof.update(mode=z["mode"],order=z["order"],split=z["split"],cut=[0]*(1<<z["split"]))
    require(len(proof["shared"])==len(proof["source"])+len(proof["target"])-len(common),
            "unexpected optimum")
    metrics,data=check(p,q,cols,proof)
    require(metrics["lower"]==metrics["shared"],"open interval")
    detail=dict(classes=len(v),inputs=sum(counts.values()),python=size,
                js_joint=js[0],js_source=js[1],js_target=js[2],common=len(common),
                samples=fingerprint([points[j] for j in v]))
    result=[dict(label=j,source=tags[0][j],target=tags[1][j],weight=counts[j]) for j in v]
    return detail,result,metrics,data


def run(root,out):
    from time import monotonic_ns
    sys.setrecursionlimit(10000)
    out.mkdir(parents=True,exist_ok=False)
    (out/"support").mkdir()
    values,replays,checks=[],[],[]
    for r in table(root/"observations.csv"):
        if (r["kind"]!="guarded" or int(r["joint"])<=max(int(r["source"]),int(r["target"]))):
            continue
        path=root/"guarded"/(r["id"]+".jsonl")
        require(digest(path)==r["proof"],"different observations")
        msg,=read(path)
        start=monotonic_ns()
        detail,labels_,metrics,data=one(msg)
        info=save(out/"support",r,data,"guarded",start)
        replays.append(dict(info,**metrics))
        keys=dict(id=r["id"],pair=r["pair"])
        checks.append(dict(keys,**detail))
        values.extend(dict(keys,**u) for u in labels_)
        print(r["id"][:8],detail,metrics,flush=True)
    write(out,"classes",FIELDS,values)
    write(out,"support",SCORE.split(),replays)
    write(out,"projections",SUMMARY,checks)


if __name__=="__main__":
    ap=ArgumentParser(description=__doc__)
    ap.add_argument("measurements",type=Path)
    ap.add_argument("output",type=Path)
    a=ap.parse_args()
    run(a.measurements,a.output)
