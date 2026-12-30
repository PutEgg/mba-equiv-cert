"""Deterministic bounds on the seven-point test law for a shifted high product.

See the manuscript for the error proof. All model masses, derivatives,
remainder bounds and probability endpoints are rational. Only the CLI
summary converts the final endpoints to floating point.
"""
from fractions import Fraction as F
from functools import lru_cache
from math import comb

if __package__:
    from .minimum_law import check, flat_sizes, random_hit
else:
    from minimum_law import check, flat_sizes, random_hit

N = 1<<32
M = N//2
CUT = 12
PREC = 1<<88


def log_unit(x,a):
    """floor-based fixed-point sum for log(x/a), 1 <= x/a <= 2."""
    v = ((x-a)<<88)//(x+a)
    u = v*v>>88
    out = 0
    for j in range(1,44,2):
        out += v//j
        v = v*u>>88
    return 2*out


LN2 = log_unit(2,1)


def product_cdf(x,bits):
    """CDF of the product of two independent continuous uniform units."""
    if not x:
        return 0
    p = x.bit_length()-1
    return x*(PREC+(bits-p)*LN2-log_unit(x,1<<p))>>bits


@lru_cache(None)
def continuous(cut=CUT,n=32):
    """Twice-sided alternating interval sums on a single dyadic grid.

    Entry (c,z) is the signed integral of (-1)^bit_c, within sign z.
    Each internal dyadic endpoint occurs once in each applicable sum.
    """
    bits = n-cut
    check(1<=bits<=20,"integration grid")
    endpoints = 1<<bits
    result = [[0,0] for c in range(n)]
    for x in range(1,endpoints):
        y = product_cdf(x,bits)
        if x==endpoints//2:
            # x is the last endpoint on side zero and the first on side one.
            mid = y
            continue
        side = int(x>endpoints//2)
        for d in range((x&-x).bit_length()):
            result[cut+d][side] += 2*y*(1 if (x>>d)&1 else -1)
    for c in range(cut,n):
        result[c][0] += mid*(1 if c==n-1 else -1)
        result[c][1] += mid*(1 if c==n-1 else -1)-PREC
    return (mid,PREC-mid),tuple(map(tuple,result))


def discrepancy(c):
    """L1 error in one sign half and a single fixed input-parity pair."""
    # F(x) at each grid point is within 2^-60. A monotone threshold has
    # discrepancy <=2/M on either parity grid.
    cdf = F(1,1<<60)
    sign = F(2,M)+cdf
    # Discrete Fourier bound on a periodic square wave.
    def bit(i):
        return (2+F(7,10)*(32+i))*(1+23*(1<<i))/M
    u = bit(0)
    if c==0:
        return sign+u
    v = bit(c) if c<CUT else F(4,1<<c)+(N>>c)*cdf
    # The cross moment uses convolution with two centered boxes,
    # together supported on [-delta,delta].
    delta = F(1,18000)
    low = F(20,3*M)*(F(1,2)+23*(1+F(7,20)*c))
    high = F(8,9*M)*(2+F(7,10)*c)*(235+12000+F(25,2)*11+23)
    cross = min(bit(c)*(2+F(7,10)*32),2*delta+F(32,M)+low+high)
    return sign+u+v+cross


def label(e,f,c,r,s):
    return 1+2*e+4*f+8*(c&1)+16*e*f+32*r+64*s


@lru_cache(None)
def proxy():
    """Nonnegative proxy masses on 32 possible labels, sign split first."""
    prob,alt = continuous()
    labels = {label(e,f,c,r,s) for e in (0,1) for f in (0,1)
              for c in (0,1) for r in (0,1) for s in (0,1)}
    check(len(labels)==32,"support")
    allmass,passmass = ({v:0 for v in labels} for _ in range(2))
    for c in range(32):
        for z in (0,1):
            for v in labels:
                if c&1 != v>>3&1:
                    continue
                r,s = v>>5&1,v>>6&1
                if c==0:
                    value = 2*prob[z] if r==s else 0
                else:
                    value = prob[z]+(1-2*s)*alt[c][z]
                check(value>=0,"negative mass")
                allmass[v] += value
                if not (z and c):
                    passmass[v] += value
    total = PREC*32*4*4
    check(sum(allmass.values())==total and sum(passmass.values())==(32*PREC-31*prob[1])*16,
          "normalization")
    return allmass,passmass,total


def spaces(n):
    """Explicit pivot positions for a second enumeration of binary flats."""
    def go(rank,start,used,subset):
        yield rank,subset
        for i in range(start,n):
            p = 1<<i
            for v in range(p,p*2):
                if not v&used:
                    yield from go(rank+1,i+1,used|p,subset+tuple(u^v for u in subset))
    yield from go(0,0,0,(0,))


def sensitivity(weights,scale,k):
    """Value and all partial derivatives of the ordered basis polynomial."""
    totals = [0]*(k+1)
    value = 0
    grad = {v:0 for v in weights}
    for j,points in spaces(k):
        totals[j] += 1
        r = k-j
        mu = (-1)**r << (r*(r-1)//2)
        chosen = [v for v in points if v in weights]
        size = sum(weights[v] for v in chosen)
        value += mu*size**k
        deriv = mu*k*size**(k-1)
        for v in chosen:
            grad[v] += deriv
    check(totals==flat_sizes(k) and sum(grad[v]*w for v,w in weights.items())==k*value,
          "gradient or lattice census")
    return F(value,scale**k),tuple(F(g,scale**(k-1)) for g in grad.values())


def enclose(weights,scale,err,mass):
    k = 7
    center,gradient = sensitivity(weights,scale,k)
    radius = (max(gradient)-min(gradient))/2
    offset = (max(gradient)+min(gradient))/2
    # The total signed mass of the perturbation is known exactly.
    center += offset*(mass-F(sum(weights.values()),scale))
    rem = sum(comb(k,j)*err**j for j in range(2,k+1))
    return center-radius*err-rem,center+radius*err+rem


@lru_cache(None)
def high(count):
    check(0<count<N*N,"number of high products")
    a,b,scale = proxy()
    err = sum(discrepancy(c) for c in range(32))/32
    base = enclose(a,scale,2*err,F(1))
    passed = enclose(b,scale,err+discrepancy(0)/32,1-F(31*count,32*N*N))
    check(0<passed[0]<passed[1]<base[0]<base[1]<1,"invalid enclosure")
    lo = 1-passed[1]/base[0]
    hi = 1-passed[0]/base[1]
    return lo,hi,dict(full=2*err,pass_error=err+discrepancy(0)/32,base=base,passed=passed)


if __name__=="__main__":
    count = 2830217712105931948
    lo,hi,meta = high(count)
    print("minimum",float(lo),float(hi),"random",float(random_hit(32*N*N,31*count,7)))
    print("L1",float(meta["full"]),float(meta["pass_error"]))
