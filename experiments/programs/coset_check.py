"""Independent rank-law check by counting ordered tuples and inverting.

The masks below are coordinates in two released histograms. No word
program, generator, projector or binary elimination routine is imported.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
from math import comb, factorial, gcd


def test(v):
    if not v:
        raise ValueError("invalid counting input")


def binary_rank(values):
    pivots={}
    for x in values:
        while x:
            low=x&-x
            if low not in pivots:
                pivots[low]=x
                break
            x^=pivots[low]
    return len(pivots)


def direct(data):
    """Enumerate all 735,471 eight-subsets of the small support."""
    test(len(data)==24)
    scale=gcd(*(t[-1] for t in data))
    rows=[(x,y,n//scale) for _,x,y,n in data]
    ans=[Counter(),Counter()]
    for subset in combinations(rows,8):
        x=binary_rank(r[0] for r in subset)
        y=binary_rank(r[1] for r in subset)
        if max(x,y)==8:
            n=1
            for row in subset:
                n*=row[-1]
            if x==8:
                ans[0][8-y]+=n
            if y==8:
                ans[1][8-x]+=n
    return [{j:n*scale**8 for j,n in hist.items()} for hist in ans]


def expand(gens):
    result=[0]
    for x in gens:
        result.extend([x^y for y in result])
    return result


def indices(mask):
    while mask:
        v=mask&-mask
        yield v.bit_length()-1
        mask^=v


@lru_cache(None)
def lattice(k):
    # All subspaces, represented as membership bitsets. To pass from
    # k-1 to k, keep a subspace or add one coset in the upper half.
    if k==0:
        return [(1,())]
    half=1<<(k-1)
    small=lattice(k-1)
    result=small.copy()
    for mask,basis in small:
        low=tuple(indices(mask))
        left=(1<<half)-1
        while left:
            first=(left&-left).bit_length()-1
            part=sum(1<<(x^first) for x in low)
            left^=part
            result.append((mask|(part<<half),basis+(first+half,)))
    test(len(result)==(1,2,5,16,67,374,2825,29212)[k])
    return result


def tuples(groups,k,mask):
    """G_U(n) counts n-tuples with all same-group differences in U."""
    offsets=tuple(indices(mask))
    num=[1]
    for g,group in enumerate(groups,1):
        sums=Counter()
        tags={}
        for i,w in group:
            if i not in tags:
                for j in offsets:
                    tags[i^j]=i
            sums[tags[i]]+=w
        factors=[sum(x**n for x in sums.values()) for n in range(1,k+2)]
        num=[sum(comb(d+g,j+1)*factors[j]*num[d-j] for j in range(d+1) if d-j<len(num))
             for d in range(k+1)]
    return num


def orders(roots,basis,table,report):
    k=len(basis)
    m=len(roots)
    vectors=expand(basis)
    letters=[[ (i,table[v^r]) for i,v in enumerate(vectors) if v^r in table] for r in roots]
    test(all(letters))
    lookup={mask:tuples(letters,k,mask) for mask,_ in lattice(k)}
    # Count only tuples for which the span of the differences is the
    # specified subspace. At n = r + m all these tuples are independent.
    for mask,b in lattice(k):
        r=len(b)
        ambient=expand(b)
        power=[1<<x for x in ambient]
        total=0
        for u,t in lattice(r):
            d=r-len(t)
            sub=sum(power[y] for y in indices(u))
            mu=(-1)**d << (d*(d-1)//2)
            total+=mu*lookup[sub][r]
        count,rem=divmod(total,factorial(r+m))
        test(not rem and count>=0)
        if count:
            yield [vectors[x] for x in b],count
    if report:
        print("subspaces",k,len(lookup),flush=True)


# The private offsets and difference directions are given in joint
# coordinates, in the same order as the two certificate projections.
PARTS=(
    ((1,32,64,512,1024,2048),(65537,32800,4097,288,192,12,3)),
    ((4,16),(131076,32800,16388,8196,12))
)


def inversion(data,*,verbose=False):
    scale=gcd(*(t[-1] for t in data))
    w={j:n//scale for j,x,y,n in data}
    test(len(data)==len(w)==188 and scale==1<<60)
    projections=[]
    for pos in (1,2):
        unit={r[0]:r[pos] for r in data if r[0].bit_count()==1}
        transform=expand(unit[1<<i] for i in range(18))
        test(all(transform[r[0]]==r[pos] for r in data))
        projections.append(transform)
    roots=[x for r,b in PARTS for x in r]
    cosets=[{x^i for i in expand(b)} for r,b in PARTS for x in r]
    test(sum(len(v&w.keys()) for v in cosets)==len(w) and set(w)<=set.union(*cosets))
    groups=[[i for i in w if i in c] for c in cosets]
    diffs=[v for r,b in PARTS for v in b]
    for q,n in zip(projections,(14,16),strict=True):
        test(binary_rank(q[v] for v in w)==n)
        test(binary_rank(q[v] for v in diffs+roots)==n)
        test(binary_rank(q[v] for v in diffs)==n-len(roots))
        test(all(r in w for r in roots) and all(groups))
    boundary=[]
    for q in projections:
        a,b=(set(expand(q[t] for t in block)) for _,block in PARTS)
        boundary.append((a&b)-{0})

    def side(r,b):
        ans=Counter()
        for sub,count in orders(r,b,w,verbose):
            tag=[]
            for q,inter in zip(projections,boundary,strict=True):
                space=set(expand(q[x] for x in sub))
                tag.extend((len(space).bit_length()-1,frozenset(space&inter)))
            ans[len(sub),*tag]+=count
        return ans

    l,r=(side(*s) for s in PARTS)
    result=[Counter(),Counter()]
    for (s,x,A,y,B),u in l.items():
        for (t,z,C,h,D),v in r.items():
            n=s+t+8
            if n not in (14,16):
                continue
            left=8+x+z-((1+len(A&C)).bit_length()-1)
            right=8+y+h-((1+len(B&D)).bit_length()-1)
            if left==n==14:
                result[0][16-right]+=u*v
            if right==n==16:
                result[1][14-left]+=u*v
    return [{d:n*scale**(14+2*i) for d,n in c.items()} for i,c in enumerate(result)]
