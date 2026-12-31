"""Exact sign/exact-hit probabilities for r = (1,x,c,x >> c), w >= 3.

No program samples or solver queries. The weights count assignments of
the data word at each legal count. The labels include an implicit one.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb, prod


def weights(w):
    if w<3:
        raise ValueError("the full-rank family needs w >= 3")
    a=[Counter() for _ in range(4)]
    for p in range(2):
        a[0][p*5] += 1<<(w-1)
    for c in range(1,w):
        for p,b,s,e in product(range(2),repeat=4):
            lo=(1<<(c-1))-(1-p) if e else 1-p
            hi=int(s==b) if c==w-1 else 1<<(w-c-2)
            a[s+2*e][p+2*(c%2)+4*b]+=lo*hi
    if sum(t.total() for t in a)!=w<<w:
        raise ArithmeticError("weight sum")
    return a


def census(counts):
    # Four distinct points in the affine 3-cube span iff XOR is nonzero.
    poly=Counter()
    for a,b,c,d in combinations(range(8),4):
        if not a^b^c^d:
            continue
        terms={0:1}
        for v in (a,b,c,d):
            nxt=Counter()
            for j,t in enumerate(counts):
                if t[v]:
                    for k,amt in terms.items():
                        nxt[k+5**j]+=amt*t[v]
            terms=nxt
        for key,value in terms.items():
            poly[tuple((key//5**i)%5 for i in range(4))]+=value
    return poly


def covered(c):
    return c[1]+c[3]>0 and c[2]+c[3]>0


def report(w):
    a=weights(w)
    poly=census(a)
    n=[g.total() for g in a]
    total=comb(sum(n),4)
    cover=total-comb(n[0]+n[1],4)-comb(n[0]+n[2],4)+comb(n[0],4)
    base=poly.total()
    hit=sum(m for c,m in poly.items() if covered(c))
    return dict(w=w,counts=n,bases=base,total=total,cover=hit,all=poly[1,1,1,1],
                flags=str(Fraction(hit,base)),classes=str(Fraction(poly[1,1,1,1],base)),
                random_flags=str(Fraction(cover,total)),random_classes=str(Fraction(prod(n),total)))


def leading():
    a=[Counter() for _ in range(4)]
    for p in range(2):
        a[0][5*p]+=Fraction(1,2)
    for b,q in product(range(2),repeat=2):
        for s in range(2):
            a[s][2*q+4*b]+=Fraction(1,6 if q else 12)
    for i in (2,3):
        a[i].update({v:Fraction(1,16) for v in range(8)})
    num=census(a)[1,1,1,1]
    high=census([Counter(),Counter(),*a[2:]])
    den=high.total()
    return (num/den,24*prod(g.total() for g in a),
            sum(t for c,t in high.items() if covered(c))/den)


if __name__=="__main__":
    for n in (3,4,8,16,32,64):
        print(report(n))
    print(leading())
