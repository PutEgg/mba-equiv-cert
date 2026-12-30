"""Uniform minimum sets for trace labels with two optional reductions.

Free columns can be removed exactly. A high-mass group can be contracted
with a deterministic total-variation bound. No sampling, compiler or
proof checker is needed for the numerical part.
"""
from collections import Counter
from fractions import Fraction
from math import comb, factorial, prod

if __package__:
    from .basis_polynomial import check, count, span
else:
    from basis_polynomial import check, count, span


def compress(rows):
    """Positions of the pivots give coordinates in a reduced binary basis."""
    pivots = [r.bit_length()-1 for r in rows]
    return lambda x: sum(((x>>p)&1)<<i for i,p in enumerate(pivots))


def reduce_by(rows,x):
    for r in rows:
        x = min(x,x^r)
    return x


def masses(h):
    """(Total, failing) per vector. The first key component is a stratum."""
    hist = Counter()
    for (g,v,b),t in h.items():
        check(g in (0,1) and b in (0,1) and v>=0 and t>0,"weight")
        hist[v,b] += t
    return {v:(hist[v,0]+hist[v,1],hist[v,1]) for v,_ in hist}


def flat_sizes(r):
    # Number of j-planes. Separate those in a fixed hyperplane from
    # those meeting it in a (j-1)-plane.
    sizes = [1]
    for i in range(1,r+1):
        sizes = [1]+[(sizes[j] if j<i else 0)+(sizes[j-1]<<(i-j)) for j in range(1,i+1)]
    return sizes


def subspaces(weights,r):
    """Enumerate row-reduced bases in increasing order of pivot position.

    The array at each node holds the mass of each coset. Adding a
    reduced row folds two cosets together and removes its pivot bit.
    Coordinate zero is the mass of the subspace itself. The two input
    weights are packed without carry at a radix exceeding total mass.
    """
    radix = sum(t for t,f in weights.values()).bit_length()
    mask = (1<<radix)-1
    data = [0]*(1<<r)
    for v,(t,f) in weights.items():
        check(0<=v<len(data) and 0<=f<=t,"packed weight")
        data[v] = (t<<radix)+f
    forms = [Counter() for _ in range(r+1)]

    def walk(old,start,n,level):
        forms[level][old[0]] += 1
        if n==start:
            return
        for p in range(start,n-1):
            m = 1<<p
            for tail in range(m):
                folded = [old[i]+old[i^m^tail] for base in range(0,len(old),m*2)
                          for i in range(base,base+m)]
                walk(folded,p,n-1,level+1)
        # A pivot in the highest remaining position leaves no recursion.
        half = 1<<(n-1)
        dst = forms[level+1]
        z = old[0]
        dst.update(z+old[v] for v in range(half,half*2))

    walk(data,0,r,0)
    check([sum(d.values()) for d in forms]==flat_sizes(r),"subspace census")
    for degree,h in enumerate(forms):
        delta = r-degree
        mu = (-1)**delta << (delta*(delta-1)//2)
        for value,volume in h.items():
            yield value>>radix,value&mask,mu*volume


def spanning(h,k):
    """Ordered k-tuples spanning the label space, repetitions allowed.

    Returns integer coefficients of the number of tuples by hit count.
    At k=rank each coefficient is k! times the unordered basis count.
    At larger k these project uniform bases with free coordinates.
    """
    weights = masses(h)
    vectors = span(weights)
    r = len(vectors)
    check(0<r<=9 and r<=k,"lattice dimension")
    encode = compress(vectors)
    small = {encode(v):t for v,t in weights.items()}
    check(len(small)==len(weights),"basis encoding")
    # Use a common scalar to reduce the size of the intermediate powers.
    from math import gcd
    scale = gcd(*(z for pair in small.values() for z in pair))
    small = {v:(a//scale,b//scale) for v,(a,b) in small.items()}
    coeff = [0]*(k+1)
    for n,b,mult in subspaces(small,r):
        a = n-b
        if not n:
            continue
        for j in range(k+1):
            coeff[j] += mult*a**(k-j)*b**j
    out = [x*comb(k,j)*scale**k for j,x in enumerate(coeff)]
    check(min(out)>=0 and sum(out)>0,"invalid spanning polynomial")
    return out


def free_lift(h,k,free,nbits):
    """Recover unordered counts at full rank k from a projection.

    free omitted coordinates are separate nonempty word arguments with
    nbits bits in total. Every parity vector has the same multiplicity.
    """
    r = k-free
    check(0<=free<=nbits and r==len(span(masses(h))),"free dimension")
    lift = (1<<(free*r+(nbits-free)*k))*prod((1<<free)-(1<<j) for j in range(free))
    out = [n*lift for n in spanning(h,k)]
    check(all(x%factorial(k)==0 for x in out),"nonintegral lifting")
    return [x//factorial(k) for x in out]


def dominant(h,threshold):
    """Split by class weight, contract the large group and bound the tail.

    The same label can be split across strata or outcomes. Aggregate its
    total weight before comparing with the threshold. Preserve the
    stratum in the contraction for joint counts on the residual space.
    """
    weights = masses(h)
    large = {v:t for v,(t,_) in weights.items() if t>=threshold}
    a = span(large)
    k,d = len(span(weights)),len(a)
    check(0<d<k and d<=9,"nontrivial heavy group required")
    code = compress(a)
    base = {code(v):m for v,m in large.items()}
    check(len(base)==len(large),"large group coding")
    beta = min(sum(m for v,m in base.items() if (v&q).bit_count()&1) for q in range(1,1<<d))
    rest = span(reduce_by(a,v) for v in weights)
    check(len(rest)==k-d,"rank after contraction")
    short = compress(rest)
    head,tail = Counter(),Counter()
    for (g,v,b),n in h.items():
        if v in large:
            head[g,code(v),b] += n
        else:
            tail[g,short(reduce_by(a,v)),b] += n
    error = min(Fraction(1),Fraction(d*sum(tail.values()),beta))
    return head,tail,beta,error


def convolve(a,b):
    result = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            result[i+j] += x*y
    return result


def conditional(h,k,threshold):
    """The conditional polynomial and a two-sided unconditional interval."""
    head,tail,beta,error = dominant(h,threshold)
    d = len(span(masses(head)))
    right = free_lift(tail,k-d,0,0)
    # Check the contracted polynomial by the independent label DP.
    other,parts,_,_ = count(tail,k-d)
    check(right==other,"projection polynomial")
    left = free_lift(head,d,0,0)
    poly = convolve(left,right)
    prob = 1-Fraction(poly[0],sum(poly))
    bounds = ((1-error)*prob,prob+error*(1-prob))
    return poly,bounds,parts,dict(rank=d,labels=len(masses(head)),rest=len(masses(tail)),
                                 light=sum(tail.values()),beta=beta,error=error)


def random_hit(n,b,k):
    check(0<=b<=n and 0<=k<=n,"sampled population")
    return 1-Fraction(comb(n-b,k),comb(n,k))
