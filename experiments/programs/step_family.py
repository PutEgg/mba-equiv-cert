"""Count ALL minimum sets, including the two cases with an affine failure bit.

The formula test works without an external corpus. With --selection we
evaluate actual saved word computations on all 64 live inputs, check
the domain by a separate diagram and repeat the quotient count on the
original traces including marker and control-flow columns.
"""
from argparse import ArgumentParser
from collections import Counter
from itertools import combinations
from math import comb, prod
import csv
from pathlib import Path

from tools.verify_barrel import Diagram, execute
from tools.verify_diagram_set import generators
from tools.verify_trace import substitute, concrete
from .count_models import total
from .extract import fingerprint
from .paired import table
from .post_e import read
from .typed import check

FIELDS = "id pair m k log_card classes first second two three total sets".split()


def formula(m):
    return (m*m//4)*(m-2), ((m-2)**2//4)*m


def ideal(m):
    """Relabel by r surviving ones, with c=2m-r."""
    return [[1,c,(1<<(2*m-c))-1,(1<<min(m,2*m-c))-1,int(c<=m)] for c in range(2*m)]


def census(rows,m):
    w = 2*m
    check(m>=4 and len(rows)==w,"width")
    keep,size = generators(rows,w)
    check(len(keep)==5 and size==9*m-1,"wrong invariant factors")
    # Group rows using the original module, without the special formula
    # or an assumed five-coordinate representation. In M/2M equal rows
    # can be substituted freely. Reduce each multiplicity to a weight.
    twice = [[2*x for x in rows[j]] for j in keep]
    index = generators(twice,w)[1]
    check(size-index==5,"quotient")
    groups = {}
    for i,r in enumerate(rows):
        for j,xs in groups.items():
            diff = [x-y for x,y in zip(r,rows[j],strict=True)]
            if generators(twice+[diff],w)[1]==index:
                check((j>m)==(i>m),"inconsistent colors")
                xs.append(i)
                break
        else:
            groups[i] = [i]
    check(len(groups)==6,"quotient classes")
    histogram = Counter()
    include = Counter()
    for basis in combinations(groups,5):
        if generators([rows[i] for i in basis],w)[1]!=size:
            continue
        count = prod(len(groups[i]) for i in basis)
        histogram[sum(i>m for i in basis)] += count
        for i in basis:
            for j in groups[i]:
                include[j] += count//len(groups[i])
    first,second = [i for i in range(w) if include[i]==sum(histogram.values())]
    check((first,second)==(m,w-1) and histogram==dict(zip((2,3),formula(m))),"spectrum")
    check(sum(include.values())==5*sum(histogram.values()),"incidence")
    return dict(m=m,k=len(keep),log_card=size,classes=len(groups),first=first,second=second,
                two=histogram[2],three=histogram[3],total=sum(histogram.values()),sets=comb(w,5))


def original(t):
    p,q,j = t["left"],t["right"],t["site"]
    check(fingerprint(p,q)==t["pair"] and q==substitute(p,j),"comparison")
    check(p["widths"]==[32] and p["ops"][j][1]==64,"not a 64-bit shift")
    d = Diagram([[0,i] for i in range(32)])
    try:
        x = [tuple(d.intern(i,0,1) for i in range(32))]
        for prog in (p,q):
            _,u,v = execute(d,prog,x)
            check(total(d,d.both(u,v))==64,"wrong domain size")
    finally:
        d.ite.cache_clear()
        del d.ite
    rows = []
    expected = ideal(32)
    for c in range(64):
        fields,flag = concrete(p,q,j,[str(c)])
        row = fields[:-1]
        check(fields[-1]==(1<<64)-1 and flag==(c>32),"changed sign or bit")
        check(row[2+j]==expected[c][2],"original shift")
        rows.append(row)
    # Coordinate lists must be identical after removing duplicate
    # values and zero columns (the constant one is a real column).
    a,b = (set(zip(*x,strict=True))-{(0,)*64} for x in (rows,expected))
    check(a==b,"different dictionary")
    return dict(id=t["id"],pair=t["pair"],**census(rows,32))


def run(args):
    spectra = [census(ideal(m),m) for m in range(4,33)]
    print(len(spectra),spectra[-1])
    if args.selection:
        check(args.output is not None,"missing destination")
        todo = {r["id"] for r in table(args.selection/"proofs/results.csv") if r["stage"]=="flag"}
        reports = [original(t) for t in read(args.selection/"inputs.jsonl") if t["id"] in todo]
        check(len(reports)==len(todo),"missing input")
        with args.output.open("x",encoding="ascii",newline="") as f:
            writer = csv.DictWriter(f,fieldnames=FIELDS,lineterminator="\n")
            writer.writeheader()
            writer.writerows(reports)
        print("verified",len(reports))


if __name__=="__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--selection",type=Path)
    ap.add_argument("--output",type=Path)
    run(ap.parse_args())
