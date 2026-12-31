"""Exact joint rank law when private components decompose into affine cosets.

Each value in a table is a multiplicity of actual assignments. The
first binary coordinate vector is joint, followed by two projections.
The partition must meet the private-dimension test in both projections.
"""
from collections import Counter, defaultdict
from math import gcd
from .reuse_law import require, intersection, remainder, span, insert, extend


def basis_transform(rows):
    """Recover the linear projections in the released coordinate systems."""
    d=len(span(a[0] for a in rows))
    unit={r[0]:tuple(r[1:3]) for r in rows if r[0].bit_count()==1}
    require(len(unit)==d and set(unit)=={1<<j for j in range(d)})

    def apply(v,j):
        x=0
        while v:
            low=v&-v
            x^=unit[low][j]
            v^=low
        return x

    require(all(apply(v,0)==x and apply(v,1)==y for v,x,y,_ in rows))
    return apply


def private_groups(data):
    """Split by the size of a source-label fiber, then by affine offsets."""
    apply=basis_transform(data)
    sizes=Counter(x for _,x,_,_ in data)
    require(set(sizes.values())=={2,4})
    parts=[[t for t in data if sizes[t[1]]==i]for i in (2,4)]
    spaces=[[span(r[j] for r in part) for j in range(3)]for part in parts]
    blocks=[]
    for i,t in enumerate(parts):
        inside,other=spaces[i],spaces[1-i]
        # Keep the overlap in either projection and the two local kernels.
        # One extra direction in the larger block separates its six cosets.
        boundary=span(v for v in extend(inside[0])
                      if any(not remainder(apply(v,j),other[j+1]) for j in (0,1)))
        if i==0:
            boundary=span(boundary+(3,))
        block=defaultdict(list)
        for row in t:
            block[remainder(row[0],boundary)].append(row)
        require(0 not in block)
        blocks.append(list(block.values()))
    return blocks


def cluster(block):
    """Mass by span of differences for a nonempty independent subset."""
    states={():1}
    for v,x,y,n in block:
        for S,mass in list(states.items()):
            child=insert(S,v)
            if child is not None:
                states[child]=states.get(child,0)+n*mass
    ans=Counter()
    for S,k in states.items():
        if S:
            # The nonempty subset spans one private bit plus its differences.
            e=next(v for v in S if v.bit_count()&1)
            D=span((t^e if t.bit_count()&1 else t) for t in S if t!=e)
            require(len(D)+1==len(S))
            ans[D]+=k
    return ans


def merge(u,v,cap):
    # Joint independence of the selected rows is necessary for either basis.
    result=Counter()
    for a,x in u.items():
        for b,y in v.items():
            if len(a)+len(b)>cap:
                continue
            c=a
            for t in b:
                c=insert(c,t)
                if c is None:
                    break
            if c is not None:
                result[c]+=x*y
    return result


def block_law(data, *, verbose=False):
    scale=gcd(*(r[3] for r in data))
    apply=basis_transform(data)
    rows=[(v,x,y,n//scale) for v,x,y,n in data]
    blocks=private_groups(rows)
    groups=sum(blocks,[])
    private=len(groups)
    require(all(v.bit_count()&1 for v,_,_,_ in rows))
    both=[]
    for j in range(3):
        whole=span(t[j] for t in rows)
        space=[span(t[j]^g[0][j] for g in side for t in g) for side in blocks]
        # Every basis uses at least one label of every group. Within-group
        # differences lose exactly one dimension per group, on both sides.
        require(len(span(space[0]+space[1]))+private==len(whole))
        if j:
            both.append((len(whole),space))

    def one(side):
        states={():1}
        bounds=sorted((cluster(g) for g in blocks[side]),key=len,reverse=True)
        total=0
        for table in bounds:
            total+=1
            states=merge(states,table,max(map(lambda t:len(t[1][side]),both)))
            if verbose:
                print(side,total,len(table),len(states),flush=True)
        out=Counter()
        for space,mass in states.items():
            entry=[]
            for j,(_,s) in enumerate(both):
                sub=span(apply(v,j) for v in space)
                entry.extend([len(sub),intersection(sub,s[1-side])])
            out[len(space),*entry]+=mass
        return out

    u,v=one(0),one(1)
    if verbose:print("boundary",len(u),len(v),flush=True)
    result=[Counter(),Counter()]
    (a,_),(b,_)=both
    for (s,x,A,y,B),m in u.items():
        for (t,z,C,h,D),n in v.items():
            count=s+t+private
            if count not in (a,b):
                continue
            rank_x=x+z+private-len(intersection(A,C))
            rank_y=y+h+private-len(intersection(B,D))
            if count==a==rank_x:
                result[0][b-rank_y]+=m*n*scale**count
            if count==b==rank_y:
                result[1][a-rank_x]+=m*n*scale**count
    return result
