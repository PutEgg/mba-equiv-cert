"""Offline verification of the guarded class tables and all four laws."""
from collections import defaultdict
import csv
from fractions import Fraction
from math import gcd
from pathlib import Path

from .basis_polynomial import span
from .coset_check import direct, inversion
from .coset_law import block_law, basis_transform
from .reuse_law import require, sequence


def audit_support(data):
    require(len({v for v,a,b,n in data})==len(data))
    require(all(min(row)>0 for row in data))
    basis_transform(data)
    for j in range(3):
        dim=len(span(r[j] for r in data))
        require(max(r[j] for r in data)<1<<dim)
    small=len(data)==24
    require([len(span(r[j] for r in data)) for j in range(3)]==([9,8,8] if small else [18,14,16]))
    if small:
        values=[sequence(data,i)[0] for i in (1,2)]
        require(values==direct(data) and values[0][0]==values[1][0])
    else:
        values=block_law(data)
        require(values==inversion(data))
    return values


def compute(path):
    groups=defaultdict(list)
    with Path(path).open(encoding="ascii") as fp:
        for r in csv.DictReader(fp):
            groups[r["id"],r["pair"]].append(tuple(int(r[k]) for k in ("label","source","target","weight")))
    require(sorted(map(len,groups.values()))==[24,188])
    result=[]
    for (uid,pair),data in groups.items():
        values=audit_support(data)
        scale=gcd(*(t[3] for t in data))
        for i,h in enumerate(values):
            k=len(span(t[i+1] for t in data))
            for extra,n in sorted(h.items()):
                frac=Fraction(n,sum(h.values()))
                count,r=divmod(n,scale**k)
                require(not r)
                result.append(dict(id=uid,pair=pair,side=i,minimum=k,step=scale,
                                   extra=extra,scaled=count,num=frac.numerator,den=frac.denominator))
    return result


if __name__=="__main__":
    root=Path(__file__).parent/"holdout-L"/"followup"
    rows=compute(root/"classes.csv")
    with (root/"retention.csv").open(encoding="ascii") as fp:
        require([{k:str(x) for k,x in r.items()} for r in rows]==list(csv.DictReader(fp)))
    for r in rows:
        print(r["id"][:8],r["side"],r["extra"],r["num"]/r["den"])
