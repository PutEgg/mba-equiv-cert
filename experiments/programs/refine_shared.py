"""Post-study search for a smaller shared suite at untied bounds.

Recheck the complete domain. A successful finite search merely proposes
a witness. The old lower bound must still be attained for an exact answer.
"""
from argparse import ArgumentParser
from pathlib import Path
from random import Random

from tools.verify_cofactors import at
from .paired import table
from .publish import read,require,digest,write
from .root_suites import replay
from .transfer import choose

FIELDS=("id pair mode parent proof bytes samples old lower shared source target joint "
        "add_target add_source damaged").split()


def candidates(ns):
    # Probe the boundaries of signed shift branches and their complements.
    if len(ns)==2:
        for y in range(-ns[0]-4,ns[0]+5):
            for x in (0,1,1<<(ns[0]-1),(1<<ns[0])-1):
                yield [str(x),str(y%(1<<ns[1]))]
    rng=Random(315)
    for _ in range(120):
        yield [str(rng.getrandbits(n))for n in ns]


def improve(msg):
    a,b,v,p=[msg[k] for k in ("left","right","views","proof")]
    ns=a["widths"]
    seen=set()
    rows=[]
    for pt in [*p["points"],*candidates(ns)]:
        if tuple(pt) in seen:
            continue
        seen.add(tuple(pt))
        try:
            r,stop=at(a,b,v,pt)
        except ValueError:
            continue
        rows.append(r)
    projected=dict(widths=ns,ops=[None]*(stop-1-len(ns)))
    plan=choose(projected,[rows],max([*ns,*(max(t[1],t[4]) for t in a["ops"])]))
    plan["cut"]=p["cut"]
    # The previous global lower certificate is unchanged. A new source
    # or target basis may alter the directional costs of retention.
    return dict(msg,proof=p|plan),len(rows)


def run(suites,out):
    out.mkdir(exist_ok=False,parents=True)
    data=[]
    for t in table(suites/"suites.csv"):
        if t["status"]!="verified" or t["lower"]==t["shared"] or t["method"]!="cofactors":
            continue
        name=t["id"]+"-"+t["mode"]+".jsonl"
        path=suites/name
        require(digest(path)==t["proof"],"previous proof")
        old,=read(path)
        msg,n=improve(old)
        blob,values=replay("cofactors",msg)
        for k in ("source","target","joint","w","lower","left","right","volume"):
            require(int(t[k])==values[k],"different computation")
        target=out/name
        with target.open("xb") as f:
            f.write(blob)
        data.append(dict(id=t["id"],pair=t["pair"],mode=t["mode"],parent=t["proof"],
                         proof=digest(target),bytes=len(blob),samples=n,old=int(t["shared"]),
                         damaged=4,**{k:values[k]for k in FIELDS[8:-1]}))
        print(t["id"][:8],n,values["lower"],values["shared"])
    write(out,"shared",FIELDS,data)


if __name__=="__main__":
    ap=ArgumentParser(description=__doc__)
    ap.add_argument("suites",type=Path)
    ap.add_argument("out",type=Path)
    cfg=ap.parse_args()
    run(cfg.suites.resolve(),cfg.out.resolve())
