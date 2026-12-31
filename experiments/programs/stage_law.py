"""Post-study assignment counts for the L pairs where both ranks fall short of k.

Uses joint labels in Python, then replays their weights in a second
implementation. Also count the two projected distributions directly.
Never release expressions, concrete assignments or basis points here.
"""
from argparse import ArgumentParser
from collections import Counter
import json
from pathlib import Path
import subprocess
import sys

from experiments.check_sets import separators
from tools.verify_barrel import Diagram, constant
from tools.verify_diagram_set import at, generators
from tools.verify_trace import evaluate
from tools.verify_transfer import joint, project
from .basis_count import coordinates, histogram
from .extract import fingerprint
from .paired import table
from .path_order import orders
from .publish import digest, read, require, write
from .transfer import labels

COLUMNS = "id pair label source target weight region".split()
CHECKS = "id pair inputs classes special python js_joint js_source js_target".split()


def recover(v, projection):
    x = 0
    for j,r in enumerate(projection):
        if (v>>j)&1:
            x ^= r
    return x


def count_python(p,points,order):
    ns = p["widths"]
    require(ns==[64,64],"unexpected signature")
    require(sorted(order)==[[i,b] for i in range(2) for b in range(64)],"bit order")
    d = Diagram(order)
    try:
        table = {tuple(bit):d.intern(k,0,1) for k,bit in enumerate(order)}
        xs = [tuple(table[i,b] for b in range(n)) for i,n in enumerate(ns)]
        live,bad,trace = evaluate(p,p,0,d,xs)
        require((live,bad)==(1,0),"partial domain")
        c = separators([at(p,x) for x in points],64)
        roots = coordinates(d,live,trace[:-1],c,64)
        y = xs[1]
        near = d.both(d.lt(y,constant(64,64),True),d.inv(d.lt(y,constant(64,-63),True)))
        edge = d.equal(y,constant(64,1<<63))
        rows = {}
        for (a,b,*bits),n in histogram(d,[live,near,edge,*roots]).items():
            v = sum(t<<j for j,t in enumerate(bits))
            require(v and v not in rows and not a*b,"region is not determined by label")
            rows[v] = (n,a+2*b)
        mass = [sum(n for n,g in rows.values() if g==j) for j in range(3)]
        require(mass==[((1<<64)-128)<<64,127<<64,1<<64],"region weights")
        return rows,len(d.nodes)
    finally:
        d.ite.cache_clear()
        del d.ite


def replay(p,points,order,expected):
    cols = separators([at(p,x) for x in points],64)
    return run_node(p,points,order,cols,expected)


def run_node(p,points,order,cols,expected):
    message = dict(left=p,right=p,order=order,points=points,subset=None,
                   columns=[list(map(str,col)) for col in zip(*cols,strict=True)])
    proc = subprocess.run(["node",str(Path(__file__).with_name("law_histogram.mjs"))],
                          text=True,check=True,input=json.dumps(message)+"\n",
                          stdout=subprocess.PIPE,timeout=180)
    result = json.loads(proc.stdout)
    got = {v:int(n) for g,v,b,n in result["data"] if not g and not b}
    require(len(got)==len(result["data"]) and got==expected,"histogram replay")
    return result["nodes"]


def one(r,file):
    require(digest(file)==r["proof"],"certificate")
    msg, = read(file)
    p,q,z = msg["left"],msg["right"],msg["proof"]
    program,w = joint(p,q)
    require(w==64 and fingerprint(p,q)==r["pair"],"word problem")
    points = [z["points"][i] for i in z["joint"]]
    order = next(orders(p))
    rows = [at(program,x) for x in points]
    require(len(rows)==len(generators(rows,w)[0])==int(r["joint"]),"joint rank")
    classes,size = count_python(program,points,order)
    costs = [replay(program,points,order,{v:n for v,(n,_) in classes.items()})]
    images = {}
    for name,side,comp in zip(("source","target"),(p,q),project(p,rows),strict=True):
        basis = generators(comp,w)[0]
        require(len(basis)==int(r[name]),"projected rank")
        change = labels(comp,basis,w)
        images[name] = {v:recover(v,change) for v in classes}
        counts = Counter()
        for v,(n,_) in classes.items():
            counts[images[name][v]] += n
        costs.append(replay(side,[points[i] for i in basis],order,counts))
    keys = dict(id=r["id"],pair=r["pair"])
    data = [dict(keys,label=v,source=images["source"][v],target=images["target"][v],
                 weight=n,region=g) for v,(n,g) in sorted(classes.items())]
    audit = dict(keys,inputs=sum(n for n,g in classes.values()),classes=len(data),
                 special=sum(n for n,g in classes.values() if g),python=size,
                 js_joint=costs[0],js_source=costs[1],js_target=costs[2])
    return data,audit


def run(locked,extra,out):
    sys.setrecursionlimit(10000)
    out.mkdir(exist_ok=False,parents=True)
    available = set()
    weights,counts = [],[]
    for name,folder,csv in [("transfer",locked/"transfer","transfer"),
                            ("assisted",locked/"assisted","transfer"),("traces",extra/"traces","traces")]:
        for r in table(folder.parent/"traces.csv" if name=="traces" else folder/(csv+".csv")):
            if not r["proof"] or r["id"] in available:
                continue
            available.add(r["id"])
            if int(r["joint"])>max(int(r["source"]),int(r["target"])):
                data,audit = one(r,folder/(r["id"]+".jsonl"))
                weights.extend(data)
                counts.append(audit)
                print(name,r["id"][:8],len(data),flush=True)
    require(available=={t["id"] for t in read(locked/"inputs.jsonl")},"missing case")
    write(out,"weights",COLUMNS,weights)
    write(out,"counts",CHECKS,counts)


if __name__=="__main__":
    ap=ArgumentParser(description=__doc__)
    for arg in ("locked","extra","out"):
        ap.add_argument(arg,type=Path)
    a=ap.parse_args()
    run(a.locked,a.extra,a.out)
