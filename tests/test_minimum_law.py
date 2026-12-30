"""Small exact tests of the post-study hit probability calculations."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import factorial
from random import Random

from experiments.programs import high_law as hp
from experiments.programs.audit_law import dual
from experiments.programs.basis_polynomial import span, count
from experiments.programs.minimum_law import compress, conditional, free_lift, spanning


def independent(vectors,r):
    # Enumerate combinations, using an explicit set of all binary sums.
    xs = {0}
    for x in vectors:
        xs.update(z^x for z in list(xs))
    return len(xs)==1<<r


def test_inversion():
    rng = Random(3570)
    for k in range(1,7):
        for _ in range(4):
            h = Counter({(0,1<<i,i%2):1 for i in range(k)})
            for _ in range(k*2+1):
                h[rng.randrange(2),rng.randrange(1<<k),rng.randrange(2)] += rng.randrange(1,10)
            expected = count(h,k)[0]
            assert spanning(h,k)==[v*factorial(k) for v in expected]
            assert free_lift(h,k,0,0)==expected
            a,b = dual(h,k)
            assert Fraction(a,b)==Fraction(expected[0],sum(expected))


def test_unused_inputs():
    base = [(1,0),(1,1),(3,1),(1,0)]
    h = Counter((0,u,b) for u,b in base)
    for bits in [(1,),(2,),(1,1)]:
        k = 2+len(bits)
        points = [(v+4*sum((a&1)<<j for j,a in enumerate(word)),b)
                  for v,b in base for word in product(*(range(1<<t) for t in bits))]
        hist = Counter()
        for group in combinations(points,k):
            if independent([v for v,b in group],k):
                hist[sum(b for v,b in group)] += 1
        assert free_lift(h,k,len(bits),sum(bits))==[hist[j] for j in range(k+1)]


def test_contraction():
    rng = Random(601)
    for d in (1,2,3):
        for _ in range(6):
            k = d+2
            thin = [1<<d,1<<(d+1),rng.randrange(1<<k),rng.randrange(1<<k)]
            # Some light vectors can become loops, and labels may have
            # either color or both. Supports use integer multiplicities.
            h = Counter({(0,1<<j,0):120 for j in range(d)})
            h.update({(1,1<<j,1):1 for j in range(d)})
            h.update((0,v,rng.randrange(2)) for v in thin if not (v and not v&(v-1) and v<1<<d))
            full = count(h,k)[0]
            part,(lo,hi),_,meta = conditional(h,k,64)
            assert meta["rank"]==d and meta["error"]<1
            assert 0<=1-Fraction(sum(part),sum(full))<=meta["error"]
            assert lo<=1-Fraction(full[0],sum(full))<=hi
            assert all(0<=p<=f for p,f in zip(part,full,strict=True))


def test_small_high_product():
    from experiments.programs.high_law import label
    for n in range(1,7):
        h = Counter()
        for x,y,c in product(range(1<<n),range(1<<n),range(n)):
            t = x*y>>n
            v = label(x&1,y&1,c,t&1,(t>>c)&1)
            h[0,v,int(c>0 and t>=1<<(n-1))] += 1
        space = span(v for g,v,b in h)
        k = len(space)
        a,b = dual(h,k)
        encode = compress(space)
        p = count({(g,encode(v),b):s for (g,v,b),s in h.items()},k)[0]
        assert sum(p)*factorial(k)==b and p[0]*factorial(k)==a


def test_polynomial_and_derivatives():
    for k in range(1,5):
        support = {i:i*i+3 for i in range(1,1<<k)}
        total = sum(support.values())
        value,partials = hp.sensitivity(support,total,k)
        ordered = lambda x:spanning(Counter({(0,v,0):t for v,t in x.items()}),k)[0]
        z = ordered(support)
        assert z==value*total**k
        for v,g in zip(support,partials,strict=True):
            # A basis never uses the same label twice.
            delta = ordered({**support,v:support[v]+1})-z
            assert g*total**(k-1)==delta


def test_integral_grid():
    from decimal import Decimal, localcontext
    with localcontext() as ctx:
        ctx.prec = 48
        for bits in range(1,9):
            for i in range(1,1<<bits):
                x = Decimal(i)/(1<<bits)
                f = Decimal(hp.product_cdf(i,bits))/hp.PREC
                assert abs(x*(1-x.ln())-f)<Decimal(2)**-60
    for cut in (1,3,5):
        m,w = hp.continuous(cut,8)
        assert sum(m)==hp.PREC and w[-1]==(m[0],-m[1])
    assert 2*sum(hp.discrepancy(c) for c in range(32))/32<Fraction(537,10**6)


def test_scaled_product_hist():
    # This import needs the Unix-only extraction dependencies.
    import pytest
    pytest.importorskip("resource")
    from experiments.programs.law_inputs import scale_hist
    for n in range(1,7):
        for d in range(n):
            for a in range(1,1<<n,2):
                h = Counter()
                for c in range(n):
                    for x in range(1<<n):
                        t = (a*x<<d)%(1<<n)
                        h[0,1+2*(x&1)+4*((n-c)&1)+8*((t>>c)&1),int(c>0 and t>=1<<(n-1))]+=1
                assert h==scale_hist(n,d)
