"""Vary the number of allowed large shift positions on the inactive path.

Every pair of large positions contributes four copies of a fixed
weighted population. Recount by a diagram, by direct class enumeration
and by the subspace recurrence on the actual 12-dimensional quotient.
"""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as F
from pathlib import Path
from tempfile import TemporaryDirectory

from .basis_count import count,diagram_histogram,span
from .count_models import schedules
from .field_weights import select,independent,vector,direct,write
from .typed import check

Q=(1<<31)-16


def run(args):
    t,pts,_=select(args.root)
    order,_=next(schedules(t["left"]))
    joint,_,c=diagram_histogram(t,pts,order,1,high=(2,5))
    large=Counter({v:n for (g,v,z),n in joint.items() if g and not z})
    check(len(large)==4 and set(large.values())=={Q<<31} and
          not any(g and z for g,_,z in joint),"large path")
    pair=Counter()
    parities={}
    for s in (32,33):
        for x in range(256):
            digits=[sum(a*b for a,b in zip(vector(x,0,s),col,strict=True))%(1<<32)
                    for col in zip(*c,strict=True)]
            check(set(digits)<={0,1<<31},"character")
            v=sum((a>>31)<<i for i,a in enumerate(digits))
            check(parities.setdefault((x%2,s%2),v)==v,"label changes within a parity class")
            pair[v]+=1<<24
    check(len(set(parities.values()))==4,"coincident labels")
    check({k:v*Q for k,v in pair.items()}==large,"copies by parity")
    hist=direct(c)
    check(len(span(large))==3 and len(span(v for g,v,z in joint if not g))==10 and
          all(large[v]==hist[1,v,0] for v in large) and
          not any(v in large for g,v,z in joint if not g),"separated classes")
    def scaled(q):
        return Counter({(g,v,z):(pair[v]*q if v in pair else n) for (g,v,z),n in hist.items()})
    check(scaled(Q)==hist,"full population")
    with TemporaryDirectory() as tmp:
        pieces=independent(scaled(1),Path(tmp),track=large)
    for q in (1,2,Q):
        answer=count(scaled(q),12)[0]
        check(answer==[x*q*q+y*q**3 for x,y in zip(pieces[2],pieces[3],strict=True)],
              "direct and subspace counts disagree")
    print("labels",len(large),"ranks",3,10)
    for j,values in pieces.items():
        p=1-F(values[0],sum(values))
        print("large",j,"hit",p,float(p))
    num,den=sum(pieces[2]),sum(pieces[3])
    print("quadratic:cubic",F(num,den),"mass of cubic",float(F(Q*den,num+Q*den)))
    write(args.out,"hits two three",[[i,a,b] for i,(a,b) in enumerate(zip(pieces[2],pieces[3],strict=True))])


if __name__=="__main__":
    ap=ArgumentParser(description=__doc__)
    ap.add_argument("root",type=Path)
    ap.add_argument("out",type=Path)
    run(ap.parse_args())
