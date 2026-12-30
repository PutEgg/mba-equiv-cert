"""Exact hit probabilities for a rare signedness difference.

There are two independent computations. The first works on the actual
word graph. The second uses a direct integer formula, grouping inputs
by the low byte and by the parity of large positions. It enumerates
all independent choices of classes, without the subspace DP.
"""
from argparse import ArgumentParser
from collections import Counter
import csv
import ctypes
from fractions import Fraction
from hashlib import sha256
from itertools import combinations
import json
from math import comb, gcd, prod
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from tools.verify_trace import substitute
from .basis_count import count, diagram_histogram
from .count_models import schedules
from .extract import fingerprint
from .post_e import read
from .sample_basis import Sampler
from .path_order import orders
from .typed import check


def vector(x,b,s):
    """Integer trace on a valid input, before applying the characters."""
    prefix = x<<24
    rem = 32-b
    right = rem if b else 0
    y = prefix>>right
    z = s if s<32 else 0
    result = (y<<z)&0xffffffff
    return [1,x,b,s,int(b==0),int(b!=0),prefix,rem,32^rem,b^32,(32^rem)&(b^32),
            1,int(b!=0),right,y,int(b!=0),int(s<32),z,result,int(b!=0),1,
            result if b else 0,1,1,0,0]


def direct(c):
    cols = [[(i,x) for i,x in enumerate(q) if x] for q in zip(*c,strict=True)]
    # Changing the input by 256 preserves all columns except the
    # argument itself. On b=0 and s>=32 the sole dependence on s
    # is also the argument. A step of two preserves the characters.
    check(len(c)==26 and all((a*256)%(1<<32)==0 for a in c[1]) and
          all((b*2)%(1<<32)==0 for b in c[3]),"compression assumptions")
    result = Counter()
    for b in range(33):
        for s in range(32 if b else 34):
            cardinality = (1<<24)*(1 if s<32 else ((1<<32)-32)//2)
            for x in range(256):
                row = vector(x,b,s)
                hit = int(x>=128 and b>0 and b+s<32)
                key = 0
                for j,col in enumerate(cols):
                    v = sum(row[i]*a for i,a in col)&0xffffffff
                    check(v in (0,1<<31),"bad label")
                    key |= (v>>31)<<j
                result[int(b==0),key,hit] += cardinality
    return result


def space(seq):
    xs = {0}
    for x in seq:
        xs.update([y^x for y in xs])
    return xs


def independent(table,folder, *, track=None):
    """Meet on the three nonzero common vectors of the two spaces."""
    a,b = [sorted({j for g,j,_ in table if g==side}) for side in (0,1)]
    shared = sorted((space(a)&space(b))-{0})
    check(len(shared)==3 and len(space(a))==256 and len(space(b))==64,"intersection")
    check(all(z==0 for g,_,z in table if g),"zero branch")
    factor = gcd(*(m for (g,j,z),m in table.items() if not g))
    rows = [x for j in a for x in (j,table[0,j,0]//factor,table[0,j,1]//factor)]
    source = Path(__file__).with_name("basis_brute.c")
    path = folder/"subset.so"
    subprocess.run(["clang-18","-std=c11","-Wall","-Wextra","-Werror","-fPIC",
                    "-O3","-nostdlib","-shared",source,"-o",path],check=True)
    dll = ctypes.CDLL(str(path))
    arg = ctypes.c_uint
    output = ctypes.c_ulonglong
    call = dll.enumerate
    call.argtypes = [arg,ctypes.POINTER(arg),ctypes.POINTER(arg),ctypes.POINTER(output)]
    call.restype = ctypes.c_int
    store = (output*(2*9*8*9))()
    check(call(len(a),(arg*len(rows))(*rows),(arg*3)(*shared),store)==0,"enumeration")

    def coefficient(j,mask,k):
        i = 2*(9*(8*j+mask)+k)
        return (store[i]+(store[i+1]<<64))*factor**j

    answer = [0]*13
    parts = {j:[0]*13 for j in (6,7,8)}
    bins = {i:[0]*13 for i in (2,3)}
    for size in range(4,7):
        j = 12-size
        for xs in combinations(b,size):
            v = space(xs)
            if len(v)<1<<size:
                continue
            blocked = sum(1<<i for i,x in enumerate(shared) if x in v)
            weight = prod(table[1,x,0] for x in xs)
            if track is not None:
                hit = sum(x in track for x in xs)
            for mask in range(8):
                if mask&blocked:
                    continue
                for k in range(9):
                    value = weight*coefficient(j,mask,k)
                    parts[j][k] += value
                    answer[k] += value
                    if value and track is not None:
                        bins[hit][k] += value
    if track is not None:
        return bins
    return answer,parts


def select(root):
    records = read(root/"I/ledger.jsonl")
    uid, = [r["id"] for r in records if r["decision"]=="keep" and r["function"]=="doMask256"]
    t, = [t for t in read(root/"I/inputs.jsonl") if t["id"]==uid]
    check(t["pair"]==fingerprint(t["left"],t["right"]) and
          t["right"]==substitute(t["left"],t["site"]),"different input")
    path = root/"I/minima/refinement"/uid/"points.json"
    return t,json.loads(path.read_bytes()),sha256(path.read_bytes()).hexdigest()


def write(path,fields,rows):
    with path.open("x",encoding="ascii",newline="") as f:
        w = csv.writer(f,lineterminator="\n")
        w.writerow(fields.split())
        w.writerows(rows)


def run(args):
    out = args.output
    out.mkdir(parents=True,exist_ok=False)
    t,points,basis = select(args.root)
    k = len(points)
    check(k==12,"case size")
    order,split = next(schedules(t["left"]))
    check(split==0,"split not expected")
    h,nodes,c = diagram_histogram(t,points,order,1)
    check(h==direct(c),"independent histogram")
    values,parts,dims,bounds = count(h,k)
    with TemporaryDirectory() as tmp:
        a,b = independent(h,Path(tmp))
    check((values,parts)==(a,b),"independent polynomial")
    N = sum(h.values())
    M = sum(q for (i,j,z),q in h.items() if z)
    check((N,M)==(((1<<32)+1024)<<32,248<<32),"known counts")
    print("minimum",float(1-Fraction(values[0],sum(values))),
          "unconditional",float(1-Fraction(comb(N-M,k),comb(N,k))),
          "complete",float(Fraction(sum(values),comb(N,k))))
    print("support",len(h),dims,bounds)
    model = Sampler(t["left"],points,next(orders(t["left"])),1)
    try:
        check(model.total==sum(values),"source-only count")
        expected = Counter()
        for (group,label,_),value in h.items():
            expected[group,label] += value
        check(model.tickets.sizes==expected,"source-only weights")
        samples = [model.sample(i*(model.total-1)//20) for i in range(21)]
        encoded = [json.dumps(s,separators=(",",":")).encode() for s in samples]
        check(len(set(encoded))==21,"repeated sample")
        write(out/"sampling.csv","nodes states joins tickets indexed sha256",
              [[len(model.diagram.nodes),len(model.tickets.nodes),len(model.tickets.joins),
                model.total,len(samples),sha256(b"\n".join(encoded)).hexdigest()]])
    finally:
        model.close()
    active = sum(v for (side,_,_),v in h.items() if not side)
    check(active==1024<<32 and not any(i and z for (i,_,z) in h),"active domain")
    prob = lambda j: 1-Fraction(comb(active-M,j),comb(active,j))
    like = sum(prob(j)*sum(vec) for j,vec in parts.items())/sum(values)
    print("stratified",float(like),"all active",float(prob(k)))
    print("by stratum",[(j,float(Fraction(sum(vec),sum(values))),
                         float(1-Fraction(vec[0],sum(vec))),float(prob(j))) for j,vec in parts.items()])
    write(out/"weights.csv","zero label failed weight",([*key,v] for key,v in sorted(h.items())))
    write(out/"distribution.csv","hits total with6 with7 with8",
          ([i,v,parts[6][i],parts[7][i],parts[8][i]] for i,v in enumerate(values)))
    write(out/"summary.csv","id pair basis k nodes live changed active inactive left right",
          [[t["id"],t["pair"],basis,k,nodes,N,M,*dims,*bounds]])


if __name__=="__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("root",type=Path)
    ap.add_argument("output",type=Path)
    run(ap.parse_args())
