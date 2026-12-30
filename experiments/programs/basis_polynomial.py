"""Exact basis polynomial of a two-block, two-color binary representation.

Requires only the standard library. Weights are multiplicities of actual
inputs, indexed by a block bit, an integer encoding a binary vector, and
a color bit. Different blocks may contain copies of the same vector.
"""
from collections import Counter
from math import comb, gcd


def check(condition, msg):
    if not condition:
        raise ValueError(msg)


def insert(rows,v):
    """Canonical binary reduced basis; return None on dependence."""
    for x in rows:
        v = min(v,x^v)
    if not v:
        return None
    return tuple(sorted((v,*(min(x,x^v) for x in rows)),reverse=True))


def span(tags):
    basis = ()
    for t in tags:
        b = insert(basis,t)
        if b is not None:
            basis = b
    return basis


def count(h,k):
    """Specialize z at a large power of two. No digit may carry.

    Enumerate subspaces induced by independent choices from each half.
    Equal vectors in different halves are allowed. The final merge
    accepts only complements. This need not be cheap for large rank.
    """
    check(type(k) is int and k>0 and h,"invalid dimension")
    h = Counter(h)
    check(all(a in (0,1) and b in (0,1) and type(v) is int and 0<=v<1<<k and
              type(w) is int and w>0 for (a,v,b),w in h.items()),"invalid weight")
    labels = [sorted({v for a,v,b in h if a==i}) for i in (0,1)]
    dims = [len(span(s)) for s in labels]
    check(len(span(labels[0]+labels[1]))==k,"insufficient labels")
    scale = gcd(*h.values())
    n = sum(h.values())//scale
    radix = max(comb(n,i) for i in range(k+1)).bit_length()
    bounds = []
    def one(side):
        tables = [{} for _ in range(dims[side]+1)]
        tables[0][()] = 1
        for v in labels[side]:
            a,b = (h[side,v,z]//scale for z in (0,1))
            for sz in range(dims[side]-1,-1,-1):
                dest = tables[sz+1]
                for rows,poly in tables[sz].items():
                    key = insert(rows,v)
                    if key is not None:
                        dest[key] = dest.get(key,0)+poly*a+((poly*b)<<radix)
        bounds.append(sum(map(len,tables)))
        return {j:t for j,t in enumerate(tables) if j>=k-dims[1-side]}
    left,right = one(0),one(1)
    joined = 0
    strata = {}
    for j,terms in left.items():
        partial = 0
        for u,a in terms.items():
            for v,b in right[k-j].items():
                if len(span(u+v))==k:
                    partial += a*b
        joined += partial
        strata[j] = partial
    def expand(value):
        check(value>>((k+1)*radix)==0,"polynomial overflow")
        return [((value>>(j*radix))&((1<<radix)-1))*scale**k for j in range(k+1)]
    return expand(joined),{i:expand(z) for i,z in strata.items()},dims,bounds
