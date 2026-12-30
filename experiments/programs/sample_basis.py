"""Direct uniform sampling from minimum source sets with no target input.

The supplied points are rechecked for sufficiency and minimality. The
source trace may be arbitrary within the word format and resource limits.
A ticket is a number between zero and the total number of bases minus 1.
The same ticket and bit order give the same unordered collection.
"""
from argparse import ArgumentParser
from functools import lru_cache
import json
from pathlib import Path
from secrets import randbelow
import sys

from experiments.check_sets import separators
from tools.verify_barrel import Diagram, check_inputs, execute
from tools.verify_diagram_set import generators
from tools.verify_trace import equations, volume
from .basis_count import coordinates, histogram, insert, span
from .path_order import orders
from .trace_proof import at, columns, widths
from .typed import check


class Tickets:
    """Record the distinct choices that lead to the same binary subspace."""
    def __init__(self,sizes,k,budget=2000000):
        self.sizes = sizes
        # total, omit, predecessor on inclusion, class
        self.nodes = [(1,None,None,None)]
        def half(side):
            tags = sorted(v for g,v in sizes if g==side)
            d = len(span(tags))
            tables = [{} for _ in range(d+1)]
            tables[0][()] = 0
            for v in tags:
                label = side,v
                weight = sizes[label]
                check(weight>0,"empty class")
                for i in range(d-1,-1,-1):
                    dest = tables[i+1]
                    for old,take in tables[i].items():
                        new = insert(old,v)
                        if new is None:
                            continue
                        omit = dest.get(new)
                        n = self.nodes[take][0]*weight
                        if omit is not None:
                            n += self.nodes[omit][0]
                        check(len(self.nodes)<budget,"table budget")
                        dest[new] = len(self.nodes)
                        self.nodes.append((n,omit,take,label))
            return tables
        left,right = half(0),half(1)
        self.total = 0
        self.joins = []
        for j,group in enumerate(left):
            if not 0<=k-j<len(right):
                continue
            for u,l in group.items():
                for v,r in right[k-j].items():
                    if len(span(u+v))==k:
                        self.total += self.nodes[l][0]*self.nodes[r][0]
                        self.joins.append((self.total,l,r))
        check(self.total>0,"empty collection")

    def part(self,pos,index):
        while index:
            _,omit,take,label = self.nodes[index]
            n = self.nodes[omit][0] if omit is not None else 0
            if pos<n:
                index = omit
                continue
            pos,s = divmod(pos-n,self.sizes[label])
            yield label,s
            index = take
        check(pos==0,"invalid path")

    def choose(self,number):
        check(type(number) is int and 0<=number<self.total,"ticket out of range")
        first = 0
        for end,l,r in self.joins:
            if number<end:
                a,b = divmod(number-first,self.nodes[r][0])
                return list(self.part(a,l))+list(self.part(b,r))
            first = end
        raise ValueError("invalid ticket")


class Sampler:
    def __init__(self,p,pts,order,split_index=0):
        check_inputs(p,p)
        ns,w = widths(p)
        check(sorted(order)==[[i,b] for i,n in enumerate(ns) for b in range(n)],"bit order")
        check(type(split_index) is int and 0<=split_index<len(ns),"split index")
        ref = [at(p,x) for x in pts]
        self.p,self.w,self.k = p,w,len(pts)
        self.log = volume(ref,w)
        self.order = order
        d = self.diagram = Diagram(order)
        table = {tuple(bit):d.intern(k,0,1) for k,bit in enumerate(order)}
        xs = [tuple(table[i,b] for b in range(n)) for i,n in enumerate(ns)]
        history = xs.copy()
        _,u,v = execute(d,p,xs,history)
        live = d.both(u,v)
        trace = [(1,),*history]
        eq = [[(v<<(w-s))%(1<<w) for v in q] for s,q in columns(ref,w,p)]
        check(self.log+generators(eq,w)[1]==len(trace)*w,"missing constraint")
        prove,_,clear = equations(d,w)
        try:
            prove(live,trace,eq)
        finally:
            clear()
        labels = coordinates(d,live,trace,separators(ref,w),w)
        zero = d.every(d.inv(bit) for bit in xs[split_index])
        counts = histogram(d,[live,zero,*labels])
        sizes = {(g,sum(v<<j for j,v in enumerate(bits))):n for (g,*bits),n in counts.items()}
        self.tickets = Tickets(sizes,len(pts))
        self.roots = {}
        self.total = self.tickets.total
        for g,tag in sizes:
            cond = [live,zero if g else d.inv(zero)]
            cond.extend(r if (tag>>j)&1 else d.inv(r) for j,r in enumerate(labels))
            self.roots[g,tag] = d.every(cond)

        @lru_cache(None)
        def size(root):
            if root<=1:
                return root
            i,a,b = d.nodes[root]
            return sum(size(c)<<(d.nodes[c][0]-i-1) for c in (a,b))
        self.size = size
        for label,value in self.roots.items():
            check(self.below(value,0)==sizes[label],"wrong class cardinality")

    def below(self,r,i):
        return self.size(r)<<(self.diagram.nodes[r][0]-i)

    def assignment(self,label,number):
        r = self.roots[label]
        xs = [0]*len(self.p["widths"])
        for i,(j,b) in enumerate(self.order):
            k,l,h = self.diagram.nodes[r]
            if k>i:
                l = h = r
            n = self.below(l,i+1)
            if number<n:
                r = l
            else:
                number -= n
                xs[j] |= 1<<b
                r = h
        check(r==1 and number==0,"bad point index")
        return list(map(str,xs))

    def sample(self,number=None):
        if number is None:
            number = randbelow(self.total)
        out = sorted(self.assignment(k,i) for k,i in self.tickets.choose(number))
        check(len(out)==self.k and volume([at(self.p,x) for x in out],self.w)==self.log,
              "incomplete output")
        return out

    def close(self):
        self.diagram.ite.cache_clear()
        self.size.cache_clear()


if __name__=="__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("program",type=Path,help="one source word DAG or a trace message")
    ap.add_argument("--points",type=Path,help="source minimum, if not in the message")
    ap.add_argument("--split-index",type=int,default=0)
    ap.add_argument("--order",type=int,choices=range(4),default=0)
    ap.add_argument("--ticket",type=int,action="append")
    ap.add_argument("--samples",type=int,default=1)
    args = ap.parse_args()
    sys.setrecursionlimit(10000)
    msg = json.loads(args.program.read_bytes())
    src = msg["program"] if "program" in msg else msg
    initial = json.loads(args.points.read_bytes()) if args.points else msg["certificate"]["points"]
    # Ignore the site, extra readings and all target-dependent fields.
    model = Sampler(src,initial,list(orders(src))[args.order],args.split_index)
    try:
        print(json.dumps(dict(total=str(model.total),k=model.k)))
        for ticket in args.ticket if args.ticket else [None]*args.samples:
            print(json.dumps(model.sample(ticket)))
    finally:
        model.close()
