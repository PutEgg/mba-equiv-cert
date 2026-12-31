"""Minimum enlargement forcing every future basis to visit every class.

Work with at most four nonempty disjoint classes of evaluation rows. Each
row begins with an intercept. The high-bit lifts in the proof allow arbitrary
new word observations, not just functions of the class index.
"""
from itertools import combinations, product


def rank(vectors):
    piv={}
    for v in vectors:
        while v:
            key=v.bit_length()
            if key not in piv:
                piv[key]=v
                break
            v^=piv[key]
    return len(piv)


def coordinates(rows,w):
    # Sweep columns of minimum valuation. Parity of the normalized column
    # defines one functional on the current module. The residual operation
    # is linear since the chosen pivot row is divisible by the pivot.
    modulus=1<<w
    m=[r.copy()for r in rows]
    result=[0]*len(m)
    count=0
    while True:
        power=modulus
        for r in m:
            for j,x in enumerate(r):
                if x and x&-x<power:
                    power=x&-x
                    head,col=r,j
            if power==1:
                break
        if power==modulus:
            return result
        unit=pow(head[col]//power,-1,modulus)
        v=[(j,x*unit%modulus) for j,x in enumerate(head) if x]
        for i,r in enumerate(m):
            q=r[col]//power
            result[i]|=(q&1)<<count
            if q:
                for j,x in v:
                    r[j]=(r[j]-q*x)%modulus
        count+=1


def equations(u,d,v,k):
    # Linear maps L with L(u) contained in the line spanned by v.
    # v can also be zero for an inclusion-exclusion term.
    first=(v&-v).bit_length()-1
    for j in range(d):
        if j==first:
            continue
        for x in u:
            yield (x<<(k*j))^((x<<(k*first)) if v>>j&1 else 0)


def feasible(classes,k,d):
    # Name d image lines forming a basis. By a change of coordinates
    # make these the axes, and require a nonzero on each such axis.
    m=len(classes)
    for active in combinations(range(m),d):
        others=[j for j in range(m) if j not in active]
        for rest in product(range(1,1<<d),repeat=m-d):
            common=[r for j,t in zip(others,rest,strict=True)
                    for r in equations(classes[j],d,t,k)]
            total=0
            for mask in range(1<<d):
                system=common.copy()
                for i,j in enumerate(active):
                    tag=0 if mask>>i&1 else 1<<i
                    system.extend(equations(classes[j],d,tag,k))
                free=k*d-rank(system)
                total+=(-1)**mask.bit_count()*(1<<free)
            if total:
                if total<0:
                    raise ValueError("negative map count")
                return True
    return False


def price(bag,k,w,ranks,indicator):
    support=sum(1<<i for i,v in enumerate(bag) if v)
    m=support.bit_count()
    minimum=max(m-(s&support).bit_count() for s in range(16) if ranks[s]==k)
    if m>4 or not 0<=minimum<=indicator<=m-1:
        raise ValueError("bounds")
    if minimum==indicator:
        return dict(universal=minimum,lower=minimum,top=indicator)
    rows=[r for g in bag for r in g]
    coords=coordinates(rows,w)
    groups=[]
    pos=0
    for g in bag:
        groups.append(coords[pos:pos+len(g)])
        pos+=len(g)
    if not all(rank(x for j,v in enumerate(groups) if s>>j&1 for x in v)==ranks[s] for s in range(16)):
        raise ValueError("invalid labels")
    # Using H times each indicator instead of the unit indicators may
    # avoid a generator caused by a longer cyclic factor.
    h=1<<(w-1)
    augmented=[r+[h*int(i==j) for i in range(4)] for j,g in enumerate(bag) for r in g]
    high=rank(coordinates(augmented,w))-k
    if not minimum<=high<=indicator:
        raise ValueError("indicator rank")
    active=[g for g in groups if g]
    for j in range(minimum,high):
        if feasible(active,k,m-j):
            return dict(universal=j,lower=minimum,top=high)
    return dict(universal=high,lower=minimum,top=high)
