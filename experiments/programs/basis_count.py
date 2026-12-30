"""Exact numbers of minimum sets with each possible number of hits.

Compute binary coordinates in M/2M, count each label via shared diagram
cofactors, then specialize the basis generating polynomial. Equal labels
can have both colors. Counts refer to unordered sets of distinct inputs.
"""
from collections import Counter
from functools import lru_cache

from experiments.check_sets import separators
from tools.verify_barrel import Diagram
from tools.verify_trace import evaluate
from .trace_proof import at, widths
from .typed import check
from .basis_polynomial import count, insert, span  # re-export for existing clients


def coordinates(d,live,trace,c,w):
    """At a live input, the dot product is zero or 2^(w-1)."""
    mask,half = (1<<w)-1,1<<(w-1)

    def collect(items):
        combined = {}
        for v,t in items:
            if v:
                combined[v] = (combined.get(v,0)+t)&mask
        return tuple(sorted((v,t) for v,t in combined.items() if t))

    @lru_cache(400000)
    def solve(g,terms):
        if not g or not terms:
            return 0
        if terms[-1][0]==1:
            check(terms[0][1]==half,"not a binary character")
            return g
        i,lo,hi = d.nodes[g]
        var = min(i,*(d.nodes[v][0] for v,t in terms))
        children = []
        for b,child in [(1,lo),(2,hi)]:
            reduced = collect((d.nodes[v][b] if d.nodes[v][0]==var else v,t) for v,t in terms)
            children.append(solve(child if i==var else g,reduced))
        return d.intern(var,*children)

    roots = []
    for col in zip(*c,strict=True):
        terms = collect((v,t<<j) for bits,t in zip(trace,col,strict=True)
                        if t for j,v in enumerate(bits) if v)
        roots.append(solve(live,terms))
    solve.cache_clear()
    return roots


def histogram(d,roots):
    """Count all joint terminal labels; honor gaps between BDD levels."""
    def down(nodes,parent):
        if not nodes[0]:
            return {}
        level = min(d.nodes[v][0] for v in nodes)
        check(parent<=level,"diagram order")
        step = visit(nodes,level)
        return {tag:weight<<(level-parent) for tag,weight in step.items()}

    @lru_cache(120000)
    def visit(nodes,i):
        if i==len(d.order):
            return {nodes[1:]:1}
        out = Counter()
        for arm in (1,2):
            child = tuple(d.nodes[v][arm] if d.nodes[v][0]==i else v for v in nodes)
            out.update(down(child,i+1))
        return out

    out = down(tuple(roots),0)
    visit.cache_clear()
    return out


def diagram_histogram(t,pts,order,split_index, *, high=None):
    p,q,j = t["left"],t["right"],t["site"]
    ns,w = widths(p)
    old = [at(p,x) for x in pts]
    c = separators(old,w)
    check(sorted(order)==[[i,b] for i,n in enumerate(ns) for b in range(n)],"missing input bit")
    d = Diagram(order)
    try:
        table = {tuple(bit):d.intern(k,0,1) for k,bit in enumerate(order)}
        xs = [tuple(table[i,b] for b in range(n)) for i,n in enumerate(ns)]
        live,bad,trace = evaluate(p,q,j,d,xs)
        zero = d.every(d.inv(bit) for bit in xs[split_index])
        if high is not None:
            arg,lo = high
            check(0<=lo<ns[arg],"empty high range")
            zero = d.inv(d.every(d.inv(bit) for bit in xs[arg][lo:]))
        labels = coordinates(d,live,trace[:-1],c,w)
        out = Counter()
        for (side,fail,*bits),cnt in histogram(d,[live,zero,bad,*labels]).items():
            tag = sum(v<<k for k,v in enumerate(bits))
            out[side,tag,fail] += cnt
        return out,len(d.nodes),c
    finally:
        d.ite.cache_clear()
        del d.ite
