"""The price of retaining a source basis for runtime logical shifts.

The example uses two conditionally exchanged counts. Other counts are
fixed. Selection, rank counting, and the two generic trace consumers
can be run independently. No external program or solver is required.
"""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
import json
from math import prod
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]


def require(v):
    if not v:
        raise ValueError("failed shift family check")


def program(w, arg):
    require(2 <= w <= 64 and arg in (0,1))
    ins=[["select",w,["%a2",str(w-1),"1"],[],0],
         ["select",w,["%a2","1",str(w-1)],[],0]]
    for i in range(1,w):
        count = "%t0" if i==1 else "%t1" if i==w-1 else str(i)
        ins.append(["lshr",w,["%a"+str(arg),count],[],0])
    ins.append(["add",w,["%a0","%a1"],[],0])
    return dict(widths=[w,w,1],ops=ins,ret=[w,"%t"+str(len(ins)-1)])


def message(w):
    p,q = program(w,0),program(w,1)
    pts = [(0,0,0),(0,0,1)]
    def axis(a,b):
        start = len(pts)
        pts.extend((a<<i,b<<i,0)for i in range(w))
        return list(range(start,start+w))
    x,y,d = axis(1,0),axis(0,1),axis(1,1)
    proof=dict(mode=[],order=[[2,0]]+[[i,j]for j in range(w)for i in (0,1)],
               split=1,cut=[0,0],points=[list(map(str,t)) for t in pts],
               joint=[0,1]+x+y,source=[0,1]+x+[y[0]],target=[0,1]+y+[x[0]],
               shared=[0,1]+d+[x[0]])
    return dict(left=p,right=q,proof=proof)


def rank_counts(rows,cols):
    # Rank recurrence from adjoining one independent uniform binary row.
    q = [1]+[0]*cols
    for _ in range(rows):
        new = [0]*(cols+1)
        for j,t in enumerate(q):
            new[j] += t*(1<<j)
            if j<cols:
                new[j+1] += t*((1<<cols)-(1<<j))
        q = new
    # Independent product count through a rank factorization.
    for r,t in enumerate(q):
        factors = prod(((1<<rows)-(1<<i))*((1<<cols)-(1<<i)) for i in range(r))
        bases = prod((1<<r)-(1<<i) for i in range(r))
        require(t*bases == factors)
    require(sum(q)==1<<(rows*cols))
    return q


def law(w):
    d=w-1
    counts=rank_counts(d,d)
    total=1<<(d*d)
    mass=lambda n:Fraction(n,total)
    same=mass(counts[-1])
    require(same==prod(1-Fraction(1,2**i)for i in range(1,w)))
    return dict(width=w,one=w+3,shared=w+3,joint=2*w+2,max_extra=d,
                no_extra=float(same),one_extra=float(mass(counts[-2])),
                mean=float(mass(sum((d-i)*n for i,n in enumerate(counts)))),
                worst_log2=-(d*d))


def labels(x,y,c,w):
    # Evaluate the dictionary directly modulo two, with a separate implementation
    # of the count permutation. Selects and the common sum are redundant.
    values = list(range(1,w))
    if c:
        values[0],values[-1] = values[-1],values[0]
    prefix = 1+2*c+4*(x%2)+8*(y%2)
    return tuple(prefix+sum(((t>>n)&1)<<(k+4)for k,n in enumerate(values))for t in (x,y))


def binary(seq):
    span={0}
    for x in seq:
        if x not in span:
            span |= {x^v for v in span}
    return len(span).bit_length()-1


def exact():
    # w=2 has only one count. Enumerate every unordered subset in this
    # degenerate boundary case. Then check a nonconstant count permutation.
    pairs = [labels(x,y,c,2) for x,y,c in product(range(4),range(4),range(2))]
    q = Counter()
    for s in combinations(pairs,5):
        a,b=zip(*s)
        if binary(a)==5:
            q[5-binary(b)]+=1
    require(q[0]==q[1]>0)
    # For every possible source label at width three, the four compatible
    # target labels occur once. For a choice of six source labels exhaust
    # every lift to concrete points and classify independently by binary rank.
    pool = {}
    for x,y,c in product(range(8),range(8),range(2)):
        a,b=labels(x,y,c,3)
        pool.setdefault(a,[]).append(b)
    require(len(pool)==32 and all(sorted(bs)==[a%16+16*i for i in range(4)]for a,bs in pool.items()))
    for shift in (0,6,24,58):
        base = [t^shift for t in (1,3,5,9,17,33)]
        require(binary(base)==6)
        freq = Counter(6-binary(b) for b in product(*(pool[t]for t in base)))
        require([freq[i]for i in range(3)]==[1536,2304,256])
    return {2:dict(q),3:dict(freq)}


def replay(widths):
    cases = [message(w)for w in widths]
    wire = "".join(json.dumps(c,separators=(",",":"))+"\n" for c in cases)
    for code in ([sys.executable,"-O","-B",ROOT/"tools/verify_transfer.py"],
                 ["node",ROOT/"tools/verify_transfer.mjs"]):
        proc=subprocess.run(code,input=wire,text=True,capture_output=True,timeout=600,check=True)
        for w,line in zip(widths,proc.stdout.splitlines(),strict=True):
            if line=='REJECTED':
                raise ValueError(f'width {w}: {code[-1]} rejected the message')
            require(json.loads(line)==dict(w=w,source=w+3,target=w+3,joint=2*w+2,
                    lower=w+3,shared=w+3,add_target=w-1,add_source=w-1,
                    left=w*(w+3),right=w*(w+3),volume=w*(2*w+2)))


if __name__=="__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--width",type=int,default=64)
    ap.add_argument("--certificate",action="store_true")
    ap.add_argument("--check",action="store_true")
    opt = ap.parse_args()
    if opt.certificate:
        print(json.dumps(message(opt.width),separators=(",",":")))
    elif opt.check:
        print("exhaustive",exact(),flush=True)
        widths=[2,3,4,8,16,32,64]
        replay(widths)
        for n in widths:
            print(law(n))
    else:
        require(2<=opt.width<=64)
        print(json.dumps(law(opt.width),sort_keys=True))
