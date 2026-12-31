"""Construct concrete suites for a simultaneous signedness and exactness audit."""
from itertools import chain

from experiments.check_sets import separators
from tools.verify_barrel import require
from tools.verify_diagram_set import generators
from tools.verify_profile import derive, measure, normalize, quotas


def labels(rows,w):
    selected,_=generators(rows,w)
    matrix=separators([rows[j] for j in selected],w)
    high=1<<(w-1)
    cols=[[(j,v) for j,v in enumerate(s) if v] for s in zip(*matrix,strict=True)]
    result=[]
    for r in rows:
        vals=[sum(r[j]*v for j,v in pairs)%(2*high) for pairs in cols]
        require(all(v in (0,high) for v in vals))
        result.append(sum(1<<b for b,v in enumerate(vals) if v==high))
    return result


def extend(basis,x):
    while x:
        k=x.bit_length()
        if k not in basis:
            basis[k]=x
            return True
        x^=basis[k]
    return False


def space(vectors,old=None):
    result={} if old is None else old.copy()
    for x in vectors:
        extend(result,x)
    return result


def independent(vectors,colors,counts):
    """Fix the next point only if the remaining contracted quotas are feasible."""
    chosen=[]
    basis={}
    left=list(counts)
    for i in range(4):
        for _ in range(counts[i]):
            left[i]-=1
            for j,x in enumerate(vectors):
                if colors[j]!=i:
                    continue
                test=basis.copy()
                if not extend(test,x):
                    continue
                for mask in range(1,16):
                    need=sum(left[b] for b in range(4) if mask>>b&1)
                    if not need:
                        continue
                    rank=len(space((v for v,c in zip(vectors,colors,strict=True) if mask>>c&1),test))
                    if rank<len(test)+need:
                        break
                else:
                    chosen.append(j)
                    basis=test
                    break
            else:
                raise ValueError("failed to realize the quotas")
    return chosen


def select(bag,w,report,n):
    rows=list(chain.from_iterable(bag))
    colors=[i for i,g in enumerate(bag) for _ in g]
    vectors=labels(rows,w)
    k=report["k"]
    ranks=report["ranks"]
    require(k==len(space(vectors)))
    for subset in range(16):
        require(ranks[subset]==len(space(v for v,c in zip(vectors,colors,strict=True) if subset>>c&1)))
    a,b,lo,hi=max(quotas(k,ranks),key=lambda e:(min(e[:2]),sum(e[:2]),-e[2]))
    reps=independent(vectors,colors,[k-a-b+lo,a-lo,b-lo,lo])
    support=sum(1<<j for j,g in enumerate(bag) if g)
    masks=[m for m in range(16) if m&support==m and
           all((m&s).bit_count()<=ranks[s] for s in range(16))]
    best=max(masks,key=int.bit_count)
    cover=independent(vectors,colors,[(best>>j)&1 for j in range(4)])
    basis=space(vectors[j] for j in cover)
    for i,v in enumerate(vectors):
        if extend(basis,v):
            cover.append(i)
    for i,g in enumerate(bag):
        if g and all(colors[j]!=i for j in cover):
            cover.append(colors.index(i))
    require(len(cover)==k+report["repair"] and len(reps)==k)
    def points(selection):
        return [[str(x) for x in rows[j][1:n+1]] for j in selection]
    return dict(balanced=points(reps),cover=points(cover))


def propose(programs,view,order,split=0,fiber=-1,transform=None):
    transform=transform or []
    bag,w,totals,stats=derive(programs,view,order,split,fiber,transform)
    result=measure(bag,w,totals)
    pts=select(bag,w,result,len(programs[0]["widths"]))
    if transform and transform[0]=="unit":
        _,idx,_=transform
        _,factor=normalize(programs,w,transform)
        inverse=pow(factor,-1,1<<w)
        for suite in pts.values():
            for point in suite:
                point[idx]=str(int(point[idx])*inverse%(1<<w))
    proof=dict(order=order,split=split,fiber=fiber,transform=transform,**pts)
    return dict(programs=programs,view=view,proof=proof),result,stats
