"""Slower independent reconstructions for the two reductions and high product.

The base arithmetic audit in paper/verify_claims.py uses the primal
subspace recurrence. Here we sum over subspaces of the dual, calculating
the mass of each annihilator by a Walsh transform. For the high product
we sum independent subsets directly to check the sensitivity calculation.
"""
from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction
from math import factorial
from pathlib import Path

from . import high_law as hp
from .basis_polynomial import check, span
from .law_report import read
from .minimum_law import compress, dominant, free_lift, flat_sizes


def walsh(a):
    v = list(a)
    half = 1
    while half<len(v):
        for j in range(0,len(v),2*half):
            for i in range(j,j+half):
                v[i],v[i+half] = v[i]+v[i+half],v[i]-v[i+half]
        half *= 2
    return v


def dual(h,t):
    base = span(v for _,v,_ in h)
    k,encode = len(base),compress(base)
    weights = [0]*(1<<k)
    passed = weights.copy()
    for (g,v,b),w in h.items():
        v = encode(v)
        weights[v] += w
        if not b:
            passed[v] += w
    wt,wp = walsh(weights),walsh(passed)
    check(walsh(wt)==[v<<k for v in weights],"character transform")
    cnts = [Counter() for i in range(k+1)]
    for r,vs in hp.spaces(k):
        a = sum(map(wt.__getitem__,vs))
        b = sum(map(wp.__getitem__,vs))
        check(a%(1<<r)==b%(1<<r)==0,"integrality of class")
        cnts[r][a>>r,b>>r] += 1
    check([sum(c.values()) for c in cnts]==flat_sizes(k),"dual flats")
    total = passing = 0
    for rank,c in enumerate(cnts):
        mu = (-1)**rank << (rank*(rank-1)//2)
        total += mu*sum(z*a**t for (a,b),z in c.items())
        passing += mu*sum(z*b**t for (a,b),z in c.items())
    check(total>0 and 0<=passing<=total,"bad tuple count")
    return passing,total


def direct(weights):
    """Every independent seven-subset once. Differentiate its monomial."""
    labels = list(weights)
    deriv = dict.fromkeys(labels,0)
    total = 0
    def rec(start,chosen,space,prod):
        nonlocal total
        if len(chosen)==7:
            total += prod
            # Each component can be formed by division, since every
            # class has positive passing mass as well as positive mass.
            for v in chosen:
                deriv[v] += prod//weights[v]
            return
        for j in range(start,len(labels)-6+len(chosen)):
            w = labels[j]
            if space>>w&1:
                continue
            # Represent the span by a bit set, extending with one
            # additional coset obtained by XORing every index by w.
            extended = space
            if len(chosen)<6:
                prev = space
                while prev:
                    one = prev&-prev
                    extended |= 1<<((one.bit_length()-1)^w)
                    prev ^= one
            rec(j+1,chosen+[w],extended,prod*weights[w])
    check(min(weights.values())>0,"zero mass")
    rec(0,[],1,1)
    return total*factorial(7),[v*factorial(7) for v in deriv.values()]


def integral():
    """Each internal endpoint, evaluated separately with decimal logarithms."""
    with localcontext() as ctx:
        ctx.prec = 42
        n = 1<<(32-hp.CUT)
        grid = [Decimal(0)]
        for j in range(1,n+1):
            t = Decimal(j)/n
            grid.append(t*(1-t.ln()))
        hh,model = hp.continuous()
        for z in range(2):
            mid = Decimal(hh[z])/hp.PREC
            check(abs(mid-(grid[(z+1)*n//2]-grid[z*n//2]))<Decimal(2)**-60,"central mass")
            for c in range(hp.CUT,32):
                step = 1<<(c-hp.CUT)
                area = sum((grid[j+step]-grid[j])*(-1 if j&step else 1)
                           for j in range(z*n//2,(1+z)*n//2,step))
                check(abs(area-Decimal(model[c][z])/hp.PREC)<Decimal(2)**-60,"signed integral")


def product():
    integral()
    a,b,denom = hp.proxy()
    for weights in (a,b):
        total,deriv = direct(weights)
        value,g = hp.sensitivity(weights,denom,7)
        check(total==value*denom**7 and all(y==x*denom**6 for x,y in zip(g,deriv,strict=True)),
              "basis value and derivatives")
    print("integrals, two basis polynomials and all 64 derivatives agree",flush=True)


def conditional():
    for r,mo,m,tr,h in read(Path(__file__).parent/"holdout-JK"):
        k = int(r["k"])
        if int(r["reduced"])>9:
            head,tail,beta,err = dominant(h,1<<80)
            parts = [(x,len(span(v for _,v,_ in x)),0,0) for x in (head,tail)]
        elif int(r["unused"]):
            parts = [(h,k,int(r["unused"]),int(r["bits"]))]
        else:
            continue
        for data,num,free,nbits in parts:
            a,b = dual(data,num)
            p = free_lift(data,num,free,nbits)
            check(Fraction(a,b)==Fraction(p[0],sum(p)),"conditional probability")
            if not free:
                check(sum(p)*factorial(num)==b,"exact basis count")
        print(r["id"][:8],"dual counts agree",flush=True)


if __name__=="__main__":
    product()
    conditional()
