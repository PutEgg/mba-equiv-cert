#!/usr/bin/env python3
"""Solver-free replay of trace minima, signedness and attainable hit counts.

The checker derives the intervention and every input bit from the supplied
program. No solver, compiler, producer or proof assistant is imported.
"""
from functools import lru_cache
import json
import sys

if __package__:
    from .verify_barrel import Diagram, execute, bits, check_inputs, constant, numeral, require
    from .verify_diagram_set import generators
else:
    from verify_barrel import Diagram, execute, bits, check_inputs, constant, numeral, require
    from verify_diagram_set import generators


def substitute(p, j):
    check_inputs(p,p)
    ops = p["ops"]
    require(type(ops) is list and type(j) is int and 0 <= j < len(ops) <= 256)
    op, *fields = ops[j]
    require(op == "lshr")
    return dict(p,ops=ops[:j]+[["ashr",*fields]]+ops[j+1:])


def evaluate(p, q, j, d, xs):
    left, right = list(xs), []
    f,v,g = execute(d,p,xs,left)
    t,u,h = execute(d,q,xs,right)
    live = d.both(v,g)
    shared = d.every((live,u,h))
    failure = d.both(live,d.inv(shared))
    for a,b in zip(f,t,strict=True):
        failure = d.ite(d.xor(d.both(shared,a),d.both(shared,b)),1,failure)
    return live, failure, [(1,),*left,right[j]]


def concrete(p, q, j, point):
    ns = p["widths"]
    require(type(point) is list and len(point)==len(ns))
    xs = [constant(n,numeral(x,n)) for x,n in zip(point,ns,strict=True)]
    d = Diagram([])
    try:
        live, bad, words = evaluate(p,q,j,d,xs)
        require(live==1 and bad in (0,1))
        return [sum(x<<k for k,x in enumerate(word)) for word in words],bad
    finally:
        d.ite.cache_clear()
        del d.ite


def volume(rows,w):
    """Return log size only if the supplied list has minimum length."""
    selected,size = generators(rows,w)
    require(len(selected)==len(rows))
    return size


def decode(items, width, dim):
    """Sparse columns. Canonical residues are decimal strings."""
    require(type(items) is list and len(items)<=dim)
    result = []
    for col in items:
        require(type(col) is list and 0 < len(col)<=dim)
        q = [0]*dim
        prior = -1
        for item in col:
            require(type(item) is list and len(item)==2)
            i,x = item
            require(type(i) is int and prior<i<dim)
            q[i] = numeral(x,width)
            require(q[i]>0)
            prior = i
        result.append(q)
    return result


def colored(cases, base, v, w, sample):
    # Return the normal columns and the exact dimension of the color.
    require(type(cases) is dict and set(cases)=={"points","normal"})
    points = cases["points"]
    k = len(base)
    require(type(points) is list and len(points)<=k)
    actual = []
    for pt in points:
        row,fail = sample(pt)
        require(fail==v)
        actual.append(row[:-1])
    doubled = [[2*x for x in r] for r in base]
    require(generators(doubled+actual,w)[1]==generators(doubled,w)[1]+len(points))
    normals = decode(cases["normal"],w,len(base[0]))
    require(len(points)+len(normals)==k)
    vectors = [[sum(a*b for a,b in zip(r,q,strict=True)) % (1<<w) for r in base] for q in normals]
    half = 1<<(w-1)
    require(all(x in (0,half) for col in vectors for x in col))
    require(generators(vectors,w)[1]==len(normals))
    return normals,len(points)


def equations(d,w):
    """Check guarded modular sums by Shannon expansion of the first variable."""
    mask = (1<<w)-1
    work = [0,0]
    def pack(pairs):
        coeff = {}
        for root,a in pairs:
            if root:
                coeff[root] = (coeff.get(root,0)+a)&mask
        return tuple(sorted((root,a) for root,a in coeff.items() if a))

    @lru_cache(maxsize=50000)
    def zero(g,items):
        if not g or not items:
            return
        work[0] += 1
        work[1] += len(items)
        require(work[0]<=2000000 and work[1]<=30000000)
        # A nonzero constant is false somewhere on every nonempty guard.
        require(items[-1][0]!=1)
        gi,gl,gh = d.nodes[g]
        top = min(d.nodes[r][0] for r,_ in items)
        if gi<top:
            zero(gl,items)
            zero(gh,items)
            return
        lo,hi = [],[]
        for r,a in items:
            i,l,h = d.nodes[r]
            if i==top:
                lo.append((l,a))
                hi.append((h,a))
                if top<gi:
                    hi.append((l,-a))
            else:
                lo.append((r,a))
                if top==gi:
                    hi.append((r,a))
        # When both branches have the same guard, the low cofactor and
        # the difference of the two cofactors suffice.
        zero(gl if gi==top else g,pack(lo))
        zero(gh if gi==top else g,pack(hi))

    def prove(guard, words, columns):
        for q in columns:
            zero(guard,pack((r,a<<i) for a,word in zip(q,words,strict=True)
                            if a for i,r in enumerate(word) if r))
    return prove,work,zero.cache_clear


def live_bits(p):
    """All legal source traces fix the deleted argument bits to zero."""
    width = list(p["widths"])
    param = {"%a"+str(i):i for i in range(len(width))}
    for i,(op,n,args,_,_) in enumerate(p["ops"]):
        if op=="zext" and args[0] in param:
            param["%t"+str(i)] = param[args[0]]
        if op in ("lshr","ashr","shl") and args[1] in param:
            j = param[args[1]]
            width[j] = min(width[j],(n-1).bit_length())
    return width


def terms(p,q,j,c,order,split,fixed,w,trim):
    d = Diagram(order)
    ns = p["widths"]
    table = {(i,b): ((fixed>>k)&1 if k<split else d.intern(k,0,1)) for k,(i,b) in enumerate(order)}
    limit = live_bits(p) if trim else ns
    xs = [tuple(table[i,b] if b<limit[i] else 0 for b in range(n)) for i,n in enumerate(ns)]
    prove,work,clear = equations(d,w)
    try:
        live,bad,words = evaluate(p,q,j,d,xs)
        if c["pass"] is None:
            require(not bad)
        prove(live,words[:-1],c["base"])
        prove(live,words,c["extension"])
        if c["pass"] is not None:
            prove(d.both(live,d.inv(bad)),words[:-1],c["pass"])
            prove(bad,words[:-1],c["fail"])
        return [len(d.nodes),*work]
    finally:
        clear()
        d.ite.cache_clear()
        del d.ite


def audit(program,site,certificate):
    p,j,c = program,site,certificate
    q = substitute(p,j)
    ns = p["widths"]
    require(type(c) is dict)
    fields = {"points","extra","flag","colors","base","extension","order","split"}
    trim = set(c)==fields|{"trim"} and c["trim"] is True
    cuts = set(c)==(fields-{"order","split"})|{"cuts"}
    require(set(c)==fields or trim or cuts)
    if not cuts:
        order,split = c["order"],c["split"]
        require(type(order) is list and len(order)==sum(ns))
        require(all(type(x) is list and len(x)==2 and all(type(i) is int for i in x) for x in order))
        require(sorted(order)==[[i,b] for i,n in enumerate(ns) for b in range(n)])
        require(type(split) is int and 0<=split<=min(6,len(order)))
    dim = 1+len(ns)+len(p["ops"])
    pts,extra,flag = c["points"],c["extra"],c["flag"]
    require(type(pts) is list and 0<len(pts)<=dim)
    require(type(extra) is list and len(extra)<=1 and type(flag) is list and len(flag)<=1)
    def sample(pt):
        return concrete(p,q,j,pt)
    vals = [sample(t) for t in pts]
    w = bits(max([*ns, *(max(t[1],t[4]) for t in p["ops"])]))
    old = [r[:-1] for r,_ in vals]
    actual = [r for r,_ in vals]+[sample(pt)[0] for pt in extra]
    size = volume(old,w)
    larger = volume(actual,w)
    base = decode(c["base"],w,dim)
    extra_cols = decode(c["extension"],w,dim+1)
    require(len(extra_cols)<=1)
    require(size+generators(base,w)[1]==w*dim)
    require(larger+generators([r+[0] for r in base]+extra_cols,w)[1]==w*(dim+1))
    cols = {"base":base,"extension":extra_cols,"pass":None,"fail":None}
    if c["colors"] is None:
        require(not flag)
        lo,hi = 0,0
    else:
        colors = c["colors"]
        require(type(colors) is list and len(colors)==2 and len(flag)==1)
        marked = [r[:-1]+[b] for r,b in vals+[sample(flag[0])]]
        require(volume(marked,w)==size+w)
        cols["pass"],rank = colored(colors[0],old,0,w,sample)
        cols["fail"],hi = colored(colors[1],old,1,w,sample)
        lo = len(old)-rank
    hits = sum(f for _,f in vals)
    require(0<=lo<=hits<=hi<=len(old))
    if cuts:
        if __package__:
            from .trace_cut import local
        else:
            from trace_cut import local
        stats = local(p,q,j,w,cols,c["cuts"],equations)
    else:
        stats = [terms(p,q,j,cols,order,split,t,w,trim) for t in range(1<<split)]
    return dict(k=len(pts),log_card=size,word=len(actual),flag=len(pts)+len(flag),
                low=lo,hits=hits,high=hi,nodes=max(s[0] for s in stats),
                calls=sum(s[1] for s in stats),terms=sum(s[2] for s in stats))


def verify(program,site,certificate):
    try:
        return audit(program,site,certificate)
    except Exception:
        return None


if __name__ == "__main__":
    sys.setrecursionlimit(10000)
    for line in sys.stdin:
        try:
            msg = json.loads(line)
            require(type(msg) is dict and set(msg)=={"program","site","certificate"})
            ans = verify(**msg)
        except Exception:
            ans = None
        print(json.dumps(ans,sort_keys=True) if ans else "REJECTED",flush=True)
