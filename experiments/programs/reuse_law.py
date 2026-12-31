"""Count the cost of retaining each minimum on a weighted table of paired labels.

For a joint basis, which rows can also complete an independent set in
one projection? Work with both projections separately on the same inputs.
Only depends on the released integer histogram. No solver or local data.
"""
from collections import Counter, defaultdict
from math import gcd
from fractions import Fraction
from .basis_polynomial import insert, span


def require(v):
    if not v:
        raise ValueError("inconsistent paired classes")


def remainder(v,space):
    for r in space:
        v = min(v,v^r)
    return v


def intersection(a,b):
    # Eliminate on images in the quotient by b and record the actual
    # preimages of all dependencies. Rows of a are independent.
    pivots = {}
    common = []
    for x in a:
        y = remainder(x,b)
        while y and y.bit_length() in pivots:
            t,r = pivots[y.bit_length()]
            x ^= r
            y ^= t
        if y:
            pivots[y.bit_length()] = y,x
        else:
            common.append(x)
    return span(common)


def sequence(classes,which=1,order=None):
    """At each projection, discard directions invisible to every future row."""
    scale = gcd(*(r[-1] for r in classes))
    seq = sorted(classes,key=order or (lambda t:-t[-1]))
    events = [(x,y,n//scale) if which==1 else (y,x,n//scale) for _,x,y,n in seq]
    suffix = [((),())]
    for x,y,_ in reversed(events):
        a,b=suffix[-1]
        suffix.append((insert(a,x) or a,insert(b,y) or b))
    dim,bound=map(len,suffix.pop())
    states = {(0,0,(),()):1}
    peak=1
    for x,y,n in events:
        u,v=suffix.pop()
        other=defaultdict(int)
        for (a,b,A,B),z in states.items():
            if a+len(u)>=dim:
                other[a,b,intersection(A,u),intersection(B,v)]+=z
            t=insert(A,x)
            if t is None:
                continue
            l=insert(B,y)
            other[a+1,b+int(l is not None),intersection(t,u),intersection(l or B,v)]+=n*z
        states=other
        peak=max(peak,len(states))
    require(all(a==dim and not s and not t for a,b,s,t in states))
    return {bound-b:n*scale**dim for (a,b,_,_),n in states.items()},peak


def extend(rows):
    result={0}
    for t in rows:
        result |= {z^t for z in result}
    return result


def halves(classes):
    """Independent check for equal ranks by enumerating two small sets of labels.

    Represent spaces here by all their binary elements. Each side of the
    partition has only nine independent coordinates in the example.
    """
    scale = gcd(*(r[-1]for r in classes))
    parts=[[(a,b,n//scale) for _,a,b,n in classes if (n//scale<32)==side]for side in (True,False)]
    require(all(0<len(s)<=20 for s in parts))
    dims = [len(span(row[j] for part in parts for row in part))for j in (0,1)]
    require(dims[0]==dims[1])
    k=dims[0]
    spaces = [[extend(row[j] for row in part) for j in (0,1)]for part in parts]
    meet = [spaces[0][j]&spaces[1][j]-{0} for j in (0,1)]

    def counts(part,other):
        d=max(map(len,other)).bit_length()-1
        out=Counter()
        def rec(i,count,A,B,mass):
            if count+len(part)-i+d < k or A is None and B is None:
                return
            if i==len(part):
                if count+d>=k:
                    def tag(S,j):
                        return None if S is None else frozenset(S&meet[j])
                    out[count,tag(A,0),tag(B,1)]+=mass
                return
            rec(i+1,count,A,B,mass)
            a,b,w=part[i]
            def add(S,v):
                if S is not None and v not in S:
                    return S|{v^x for x in S}
            rec(i+1,count+1,add(A,a),add(B,b),mass*w)
        rec(0,0,{0},{0},1)
        return out

    first,second = [counts(part,spaces[1-i])for i,part in enumerate(parts)]
    lhs=rhs=both=0
    for (i,a,b),u in first.items():
        for (j,x,y),v in second.items():
            if i+j!=k:
                continue
            def separate(c,d):
                return c is not None and d is not None and not c&d
            l,r=separate(a,x),separate(b,y)
            lhs+=int(l)*u*v
            rhs+=int(r)*u*v
            both+=int(l and r)*u*v
    return tuple(n*(scale**k) for n in (lhs,rhs,both))


def evaluate(data):
    a,peak=sequence(data)
    b,back=sequence(data,2)
    require(set(a)==set(b)=={0,1} and a[0]==b[0])
    require((sum(a.values()),sum(b.values()),a[0])==halves(data))
    return dict(source=sum(a.values()),target=sum(b.values()),both=a[0],
                forward=Fraction(a[0],sum(a.values())),reverse=Fraction(b[0],sum(b.values())),
                peak=peak,back=back)


def polynomials(data):
    """Extract coefficients by number of choices from the large region.

    Here each row is (joint label, source, target, weight, region).
    The last entry is 0 outside the exceptional counts, 1 for the
    signed interval [-63,63] and 2 on the signed minimum.
    """
    require(len(data)==34 and all(len({r[j] for r in data})==34 for j in range(3)))
    require([len(span(r[j] for r in data)) for j in range(3)]==[16,15,15])
    # The projections on the support must really be linear maps.
    require(len(span(j|(x<<16)|(y<<31) for j,x,y,n,g in data))==16)
    require(all(0<j<65536 and 0<x<32768 and 0<y<32768 and n>0 and 0<=g<=2
                for j,x,y,n,g in data))
    require([sum(n for j,x,y,n,g in data if g==i) for i in range(3)]==
            [((1<<64)-128)<<64,127<<64,1<<64])
    scale = gcd(*(n for j,x,y,n,g in data))
    z = (1<<62)-32
    require(scale==1<<62)
    weights = [n//scale if g else n//(scale*z) for j,x,y,n,g in data]
    require(all(1<=a<=62 and (g or a<=2) and a*scale*(1 if g else z)==n
                for a,(_,_,_,n,g) in zip(weights,data,strict=True)))
    ranks = [[len(span(r[j] for r in data if bool(r[-1])==s)) for j in (1,2)] for s in (False,True)]
    # At most 2^34 subsets and at most 62^15 choices per monomial.
    radix = 1<<192
    require((1<<34)*62**15<radix)
    packed = [(j,x,y,a*(1 if g else radix)) for (j,x,y,n,g),a in zip(data,weights,strict=True)]
    l,_ = sequence(packed)
    r,_ = sequence(packed,2)
    require(l[0]==r[0])
    values = [sum(l.values()),sum(r.values()),l[0]]
    degree = max(ranks[0])
    require(max(values)<radix**(degree+1))
    coeff = [[n//(radix**i)%radix for i in range(degree+1)] for n in values]
    factor = gcd(*(gcd(*t) for t in coeff))
    results = evaluate([row[:4] for row in data])
    for key,poly in zip(("source","target","both"),coeff,strict=True):
        require(sum(c*z**j for j,c in enumerate(poly))*scale**15==results[key])
    return dict(results,coeff=[[a//factor for a in row] for row in coeff],
                factor=factor,scale=scale,z=z,ranks=ranks)


def summarize(path):
    import csv
    groups = defaultdict(list)
    with path.open(encoding="ascii",newline="") as fp:
        for r in csv.DictReader(fp):
            groups[r["id"]].append(tuple(int(r[k]) for k in ("label","source","target","weight","region")))
    require(groups)
    return {k:polynomials(data) for k,data in groups.items()}


if __name__=="__main__":
    from pathlib import Path
    path = Path(__file__).parent/"holdout-L"/"followup"/"weights.csv"
    for key,r in summarize(path).items():
        print(key)
        for k in ("coeff","factor","scale","z","ranks","peak","back","forward","reverse"):
            print(k,r[k])
