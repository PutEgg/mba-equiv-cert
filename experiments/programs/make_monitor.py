"""Construct high-bit, class-gated linear monitors from quotient labels."""
from itertools import combinations,product

from experiments.check_sets import separators
from tools.monitor import equations
from tools.verify_barrel import require
from tools.verify_diagram_set import generators
from .profile_proof import labels


def solution(rows,n):
    """Solve a binary affine system with RHS in bit n."""
    rhs=1<<n
    pivots={}
    for row in rows:
        while row&(rhs-1):
            bit=row&-row
            if bit not in pivots:
                pivots[bit]=row
                break
            row^=pivots[bit]
        else:
            if row:
                return 0,None
    value=rhs
    for key in sorted(pivots,reverse=True):
        if (pivots[key]&value).bit_count()&1:
            value|=key
    return 1<<(n-len(pivots)),value^rhs


def feasible(system,blocks,n):
    total=0
    for mask in range(1<<len(blocks)):
        rows=system+[x for i,b in enumerate(blocks) if mask>>i&1 for x in b]
        total+=(-1)**mask.bit_count()*solution(rows,n)[0]
    require(total>=0)
    return bool(total)


def find(groups,k,d):
    """Surjection to d axes with each class image of rank at most one.

    The constraints for each named axis must include at least one true
    bit. Inclusion-exclusion keeps the remaining requirements feasible
    as we choose one such bit per named axis.
    """
    for active in combinations(groups,d):
        sides=[j for j in groups if j not in active]
        for rest in product(range(1,1<<d),repeat=len(sides)):
            directions=dict(zip(sides,rest,strict=True))
            directions.update((j,1<<i)for i,j in enumerate(active))
            system=[r for j,t in directions.items() for r in equations(groups[j],d,t,k)]
            blocks=[[x<<(k*i) for x in groups[j]] for i,j in enumerate(active)]
            n=d*k
            if not feasible(system,blocks,n):
                continue
            for i,block in enumerate(blocks):
                for r in block:
                    extra=r|(1<<n)
                    if feasible(system+[extra],blocks[i+1:],n):
                        system.append(extra)
                        break
                else:
                    raise ArithmeticError("missing nonzero image")
            _,u=solution(system,n)
            require(u is not None)
            return {j:(u>>(k*((t&-t).bit_length()-1)))&((1<<k)-1) for j,t in zip(sides,rest,strict=True)}
    raise ArithmeticError("no monitor map at the reported price")


def extend(bag,report,n):
    k,w=report["k"],report["w"]
    rows=[r for g in bag for r in g]
    chosen,_=generators(rows,w)
    matrix=separators([rows[j] for j in chosen],w)
    coords=iter(labels(rows,w))
    groups={i:[next(coords) for _ in g] for i,g in enumerate(bag) if g}
    d=len(groups)-report["universal"]
    require(1<=d<=len(groups))
    gates=find(groups,k,d)
    high=1<<(w-1)
    def weights(j,form):
        if not any((v&form).bit_count()&1 for v in groups[j]):
            return [high]+[0]*(len(matrix)-1)
        return [sum(c for t,c in enumerate(line) if form>>t&1)%(2*high) for line in matrix]
    payload=[dict(group=j,weights=list(map(str,weights(j,f)))) for j,f in gates.items()]
    lifted=[]
    for i,g in enumerate(bag):
        for r in g:
            extra=[sum(x*int(y) for x,y in zip(r,e["weights"],strict=True))%(2*high)
                   if e["group"]==i else 0 for e in payload]
            lifted.append(r+extra)
    selected,_=generators(lifted,w)
    points=[list(map(str,lifted[j][1:1+n])) for j in selected]
    return dict(gates=payload,points=points)
