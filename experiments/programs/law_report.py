"""Recount all 22 changed complete controls, including prospective misses."""
from collections import Counter
from fractions import Fraction
from pathlib import Path
import csv
import json

if __package__:
    from .basis_polynomial import count, span, check
    from .high_law import high
    from .minimum_law import free_lift, conditional, masses, random_hit
else:
    from basis_polynomial import count, span, check
    from high_law import high
    from minimum_law import free_lift, conditional, masses, random_hit


def rows(path):
    with path.open("r",encoding="ascii",newline="") as fp:
        return list(csv.DictReader(fp))


def keyed(path):
    data = rows(path)
    out = {r["id"]:r for r in data}
    check(len(out)==len(data),"duplicate ID")
    return out


def read(root,folder=None):
    folder = folder or root/"followup/law"
    a = root/"first"
    f = root/"followup"
    meta = {i:t for i,t in keyed(a/"ledger.csv").items() if t["decision"]=="keep"}
    model = keyed(a/"controls/models.csv")
    model.update(keyed(f/"product.csv"))
    trace = keyed(a/"controls/trace.csv")
    trace.update(keyed(f/"repair.csv"))
    check(meta.keys()==trace.keys()==model.keys() and len(meta)==35,"original control set")
    files = keyed(folder/"coverage.csv")
    check(files.keys()=={i for i,t in model.items() if int(t["different"])>0},"all changes")
    weights = {i:Counter() for i in files}
    for row in rows(folder/"weights.csv"):
        h = weights[row["id"]]
        key = tuple(int(row[k]) for k in ("active","label","bad"))
        check(key not in h,"repeated weight")
        h[key] = int(row["weight"])
    for i,r in files.items():
        mo,m,tr = meta[i],model[i],trace[i]
        check(r["pair"]==mo["pair"]==m["pair"]==tr["pair"] and r["basis"]==tr["basis"] and
              r["k"]==tr["k"] and m["lost"]==m["gain"]=="0","original measurements")
        k,free,bits = [int(r[s]) for s in ("k","unused","bits")]
        check(int(r["reduced"])==k-free and 32*free==bits and free in (0,6),"free arguments")
        kind = r["kind"]
        check(kind==m.get("kind","diagram") and all((int(r[x])>0)==(kind=="diagram") for x in ("python","js")),
              "computation type")
        h = weights[i]
        if kind!="high":
            check(sum(h.values())<<bits==int(m["live"]) and
                  sum(v for (g,l,b),v in h.items() if b)<<bits==int(m["different"]) and
                  len(span(masses(h)))==k-free and min(l for g,l,b in h)>0 and
                  len(span(l for g,l,b in h if b))+free==int(tr["high"]) and
                  k-len(span(l for g,l,b in h if not b))-free==int(tr["low"]),"class weights")
        else:
            check(not h and k==7 and int(m["live"])==32<<64 and int(m["different"])==31*int(m["rows"]),
                  "high product")
        yield r,mo,m,tr,h


def quotas(h,joint,m,maximum,error):
    active = sum(w for (g,l,b),w in h.items() if g)
    check(active>=m and not any(b and not g for g,l,b in h),"inactive failure")
    indirect = {maximum-j:sum(a) for j,a in joint.items() if sum(a)}
    expect = sum(random_hit(active,m,j)*w for j,w in indirect.items())/sum(indirect.values())
    return [(1-error)*expect,expect+error*(1-expect)]


def stats(root,folder=None):
    items = {}
    for r,mo,m,tr,h in read(root,folder):
        k = int(r["k"])
        n,b = int(m["live"]),int(m["different"])
        rare = n>10**6*b
        a,l = int(r["arg"]),int(r["limit"])
        check(rare==(a>=0) and ((a,l) in ((2,0),(1,5),(1,3)) if rare else l==-1),
              "small failure stratum")
        rnd = random_hit(n,b,k)
        quota,detail,poly = [],{},[]
        if r["kind"]=="high":
            low,upper,detail = high(int(m["rows"]))
            method = "product"
        elif int(r["reduced"])>9:
            poly,(low,upper),part,detail = conditional(h,k,1<<80)
            method = "contraction"
            check(len(poly)==k+1 and len(span(masses(h)))==k,"conditional count")
            if rare:
                check(all(not g and not f for (g,v,f) in h if masses(h)[v][0]>=(1<<80)),
                      "heavy class not entirely inactive")
                quota = quotas(h,part,b,k-detail["rank"],detail["error"])
        else:
            poly = free_lift(h,k,int(r["unused"]),int(r["bits"]))
            low = upper = 1-Fraction(poly[0],sum(poly))
            check([j for j,t in enumerate(poly) if t]==list(range(int(tr["low"]),int(tr["high"])+1)),
                  "outcomes in support")
            if not int(r["unused"]):
                alt,part,_,_ = count(h,k)
                check(alt==poly,"polynomial by two algorithms")
                if rare:
                    quota = quotas(h,part,b,k,0)
            method = "exact"
        check(0<=low<=upper<=1 and not low<=rnd<=upper,"overlapping bounds")
        items[r["id"]] = dict(wave=mo["wave"],unit=Path(mo["file"]).stem,stage=mo["stage"],
                symbol=mo["function"],k=k,hits=int(tr["hits"]),min_hits=int(tr["low"]),max_hits=int(tr["high"]),
                model=method,rare=rare,higher=low>rnd,random=rnd,quota=quota,
                low=low,high=upper,detail=detail,polynomial=poly)
    check(len(items)==22 and Counter((r["wave"],r["higher"]) for r in items.values())==
          {("J",True):5,("J",False):1,("K",True):9,("K",False):7},"directions")
    check(Counter(r["model"] for r in items.values())=={"exact":17,"contraction":4,"product":1}
          and sum(r["rare"] for r in items.values())==4,"method totals")
    return items


def report(root,folder=None):
    # All endpoints are rational strings. For contractions the polynomial
    # counts just the bases saturating the high-mass group.
    return json.loads(json.dumps(stats(root,folder),default=str))


if __name__=="__main__":
    for uid,r in stats(Path(__file__).parent/"holdout-JK").items():
        print(uid[:8],r["wave"],r["model"],float(r["random"]),float(r["low"]),float(r["high"]))
