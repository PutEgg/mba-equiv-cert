"""Check the raw shift probabilities via weighted independent tuples."""
from fractions import Fraction
from itertools import combinations, permutations
from math import prod, comb
from runpy import run_path

from cohorts import table
from holdout import EXP, check

# A basis of rows (1,p,q,b) is an affine frame of the cube. Distinct
# four-subsets fail exactly on a two-dimensional affine subspace.
def independent(points):
    basis={}
    for x in points:
        z=8+x
        while z:
            k=z.bit_length()
            if k not in basis:
                basis[k]=z
                break
            z^=basis[k]
    return len(basis)==4


FRAMES=[b for b in combinations(range(8),4) if independent(b)]


def compare(a,r):
    def total(colors):
        entries=[sum(a[i][t]for i in colors) for t in range(8)]
        return sum(prod(entries[t] for t in b) for b in FRAMES)
    n=total(range(4))
    both=n-total((0,1))-total((0,2))+total((0,))
    cover=sum(prod(a[i][t] for i,t in enumerate(v)) for b in FRAMES for v in permutations(b))
    counts=[g.total() for g in a]
    all_sets=comb(sum(counts),4)
    check((n,both,cover)==(r["bases"],r["cover"],r["all"]),"raw bases")
    check(Fraction(r["flags"])==Fraction(both,n) and
          Fraction(r["classes"])==Fraction(cover,n) and
          Fraction(r["random_classes"])==Fraction(prod(counts),all_sets) and
          Fraction(r["random_flags"])==1-Fraction(
              comb(counts[0]+counts[1],4)+comb(counts[0]+counts[2],4)-comb(counts[0],4),all_sets),
          "two-hit probability")


def compute():
    source=run_path(str(EXP/"dual_counts.py"))
    check(len(FRAMES)==56 and source["leading"]()==
          (Fraction(92,21),Fraction(9,2),Fraction(15,16)),"limiting probabilities")
    result=[]
    for w in (3,4,8,16,32,64):
        a=source["weights"](w)
        hist=source["census"](a)
        check(len(hist)==34 and (0,4,0,0) not in hist and
              len({(b+d,c+d) for _,b,c,d in hist})==24,"raw profiles")
        y=source["report"](w)
        compare(a,y)
        result.append(y)
    return result


def tables(data):
    keys=("flags","random_flags","classes","random_classes")
    rows=[[r["w"]]+[f"{100*float(Fraction(r[k])):.5f}" for k in keys] for r in data]
    return {"tables/twoflags.tex":table(
        r"$w$ & Both, min. & Both, random & Four, min. & Four, random",rows)}
