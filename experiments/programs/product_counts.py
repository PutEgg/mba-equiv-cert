"""Supplementary integer model counts for two product-then-shift patterns.

Identify the typed term and every hazard before applying a counting
formula. This is separate from the time-limited diagram comparison.
"""
from argparse import ArgumentParser
from collections import Counter
import csv
import ctypes
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from tools.verify_barrel import SHIFT, check_inputs, constant, execute, Diagram
from tools.verify_trace import substitute
from .extract import fingerprint
from .paired import table
from .post_e import read
from .typed import check

FIELDS = "id pair wave kind width shift rows square live target lost gain different".split()


def load(folder):
    source = Path(__file__).with_name("high_product.c")
    path = folder/"high_product.so"
    subprocess.run(["clang-18","-std=c11","-O3","-Wall","-Wextra","-Werror","-fPIC",
                    "-shared","-nostdlib",source,"-o",path],check=True)
    dll = ctypes.CDLL(str(path))
    for proc in (dll.by_rows,dll.by_square):
        proc.argtypes = [ctypes.c_uint]
        proc.restype = ctypes.c_ulonglong
    return dll


def shape(p,j):
    ns = check_inputs(p,p)
    ops = p["ops"]
    # Require exact names and arities, including operations outside the
    # returned expression. No hidden validity test may be discarded.
    d = Diagram([])
    try:
        execute(d,p,[constant(w,0) for w in ns])
    finally:
        d.ite.cache_clear()
        del d.ite
    for k,(op,n,xs,flags,dst) in enumerate(ops):
        check(not flags,"additional condition")
        if op in SHIFT and k not in (j,len(ops)-1):
            check(xs[1].isdecimal() and int(xs[1])<n,"another shift domain")

    def definition(t,kind,n):
        check(t.startswith("%t"),"expected calculated operand")
        op,w,xs,_,out = ops[int(t[2:])]
        check(op==kind and w==n,"unexpected data operation")
        return xs

    op,n,(x,count),_,_ = ops[j]
    check(op=="lshr" and p["ret"]==[n,"%t"+str(j)] and j<len(ops)-1,"changed return")
    flag,raw,zero = definition(count,"select",n)
    check(zero=="0" and definition(flag,"cmp_ult",n)==[raw,str(n)],"different selection")
    k,m,(value,bad),_,_ = ops[-1]
    check(k=="lshr" and m==1 and value=="0" and definition(bad,"xor",1)==[flag,"1"],"different domain")

    if len(ns)==3:
        check(ns==[n,n,n] and n<=32 and raw=="%a2","input sizes")
        product,high = definition(definition(x,"trunc",2*n)[0],"lshr",2*n)
        check(high==str(n),"high half")
        u,v = definition(product,"mul",2*n)
        check({tuple(definition(z,"zext",n)) for z in (u,v)}=={("%a0",),("%a1",)},"product operands")
        return "high",n,0
    check(ns==[n,32] and n in (32,64),"count type")
    if n==64:
        raw, = definition(raw,"zext",32)
    check(definition(raw,"sub",32)==[str(n),"%a1"],"complement count")
    shift = 0
    check(x.startswith("%t"),"expected product")
    if ops[int(x[2:])][0]=="shl":
        x,r = definition(x,"shl",n)
        shift = int(r)
    a,b = definition(x,"mul",n)
    check(a=="%a0" and int(b)%2==1 and 0<=shift<n,"scale")
    return "scale",n,shift


def brute(dll):
    for n in range(1,11):
        pairs = sum(x*y>=1<<(2*n-1) for x in range(1<<n) for y in range(1<<n))
        check(pairs==dll.by_rows(n)==dll.by_square(n),"small high product")
    # For every small odd scale, all constant shifts leave exactly
    # half of the words with a set sign bit.
    for n in range(1,9):
        for a in range(1,1<<n,2):
            for r in range(n):
                check(sum(((x*a<<r)>>(n-1))&1 for x in range(1<<n))==1<<(n-1),"scaled sign")


def tally(t,dll):
    a,b,j = t["left"],t["right"],t["site"]
    check(substitute(a,j)==b and fingerprint(a,b)==t["pair"],"wrong comparison")
    kind,n,shift = shape(a,j)
    if kind=="high":
        rows,square = dll.by_rows(n),dll.by_square(n)
        check(rows==square,"count mismatch")
        live = n<<(2*n)
    else:
        rows = square = 1<<(n-1)
        live = n<<n
    return dict(id=t["id"],pair=t["pair"],wave=t["wave"],kind=kind,width=n,shift=shift,
                rows=rows,square=square,live=live,target=live,lost=0,gain=0,different=rows*(n-1))


def run(args):
    folder = args.selection
    initial = {r["id"]:r for r in table(folder/"models/models.csv")}
    inputs = read(folder/"inputs.jsonl")
    check(set(initial)=={t["id"] for t in inputs},"missing initial row")
    with TemporaryDirectory() as tmp:
        dll = load(Path(tmp))
        brute(dll)
        results = [tally(t,dll) for t in inputs if initial[t["id"]]["status"]!="counted"]
    with args.output.open("x",encoding="ascii",newline="") as f:
        log = csv.DictWriter(f,fieldnames=FIELDS,lineterminator="\n")
        log.writeheader()
        log.writerows(results)
    print(Counter((r["kind"],r["width"],r["different"],r["live"]) for r in results))


if __name__=="__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("selection",type=Path)
    ap.add_argument("output",type=Path)
    run(ap.parse_args())
