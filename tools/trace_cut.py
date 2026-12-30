"""Local obligations for verify_trace. The full programs have already
been type checked on at least one concrete input in the main checker.
"""
if __package__:
    from .verify_barrel import Narrow, execute, require
else:
    from verify_barrel import Narrow, execute, require


def goals(c):
    for name in ("base","extension","pass","fail"):
        if c[name] is not None:
            yield from ((name,v) for v in c[name])
    if c["pass"] is None:
        yield "safe",None


def upper(p):
    """Conservative unsigned bounds on every live source trace."""
    out = {"%a"+str(i):(1<<n)-1 for i,n in enumerate(p["widths"])}
    caps = {}
    for op,n,args,_,_ in p["ops"]:
        if op not in ("shl","lshr","ashr"):
            continue
        x = args[1]
        while x.startswith("%"):
            caps[x] = min(n-1,caps.get(x,n-1))
            if x.startswith("%a"):
                break
            k,_,xs,_,_ = p["ops"][int(x[2:])]
            if k!="zext":
                break
            x = xs[0]
    def get(x):
        return out[x] if x.startswith("%") else int(x)
    for key,c in caps.items():
        if key in out:
            out[key] = min(out[key],c)
    for i,(op,n,args,_,dest) in enumerate(p["ops"]):
        name = "%t"+str(i)
        u = (1<<(dest or n))-1
        a = get(args[0])
        if op in ("trunc","zext"):
            u = min(u,a)
        elif op=="and":
            u = min(a,get(args[1]))
        elif op=="add":
            u = min(u,a+get(args[1]))
        elif op=="mul":
            u = min(u,a*get(args[1]))
        elif op=="lshr":
            u = a if args[1].startswith("%") else a>>int(args[1])
        elif op=="smax" and min(a,get(args[1]))<(1<<(n-1)):
            u = (1<<(n-1))-1
        elif op=="select":
            u = max(get(args[1]),get(args[2]))
        out[name] = min(u,caps.get(name,u))
    return get


def linear(p,w,coeff):
    """Substitute a triangular system of valid modular relations."""
    mask = (1<<w)-1
    ns = len(p["widths"])
    bound = upper(p)
    def add(v,a):
        if v.startswith("%"):
            pos = 1+int(v[2:])+(0 if v[1]=="a" else ns)
            t[pos] = (t[pos]+a)&mask
        else:
            t[0] = (t[0]+int(v)*a)&mask
    t = list(coeff)
    for i in range(len(p["ops"])-1,-1,-1):
        a = t.pop()
        if not a:
            continue
        op,n,args,fs,dest = p["ops"][i]
        fits = not ((a<<(dest or n))&mask)
        x = args[0]
        if op=="zext" or (op=="trunc" and (fits or bound(x)<1<<dest)):
            add(x,a)
            continue
        y = args[1] if len(args)>1 else ""
        exact = fits or "nuw" in fs or (op=="add" and bound(x)+bound(y)<1<<n)
        if (op in ("add","sub") and exact) or (op=="or" and "disjoint" in fs):
            add(x,a)
            add(y,-a if op=="sub" else a)
        elif op=="xor" and y==str((1<<n)-1):
            add(y,a)
            add(x,-a)
        elif op=="mul" and x==y and not ((a<<1)&mask):
            add(x,a)
        elif op in ("mul","shl") and (fits or "nuw" in fs) and y.isdecimal():
            require(op!="shl" or int(y)<n)
            add(x,a*(int(y) if op=="mul" else 1<<int(y)))
        elif op=="and" and y.isdecimal() and not ((a*(int(y)+1))&mask):
            add(x,a)
        else:
            return False
    return not any(t)


def discharge(p,j,w,kind,col):
    if kind=="base":
        return linear(p,w,col)
    if kind not in ("extension","safe"):
        return False
    _,n,(x,count),_,_ = p["ops"][j]
    bound = upper(p)
    hi = min(n-1,bound(count))
    identical = hi==0 or bound(x)<(1<<(n-1))
    if kind=="safe":
        return identical
    # Only the top hi bits can change. After scaling, they can disappear.
    a = col[-1]
    if not identical and (a<<(n-hi))%(1<<w):
        return False
    old = col[:-1]
    k = 1+len(p["widths"])+j
    old[k] = (old[k]+a)%(1<<w)
    return linear(p,w,old)


def layout(p,kept,mode,align=None,offset=0):
    # All other definitions become fresh words. Order by significance,
    # giving inputs of selected shift counts priority in modes 1 and 2.
    ops = p["ops"]
    names = ["%a"+str(i) for i in range(len(p["widths"]))]
    widths = dict(zip(names,p["widths"],strict=True))
    for i,(_,n,_,_,m) in enumerate(ops):
        if i not in kept:
            widths["%t"+str(i)] = m or n
    front = set()
    if mode in (1,2):
        for i in reversed(sorted(kept)):
            op,n,args,fs,dest = ops[i]
            if op in ("lshr","ashr","shl"):
                front.add(args[1])
            if "%t"+str(i) in front:
                front.update(args)
    pos = {v:i for i,v in enumerate(widths)}
    direction = -1 if mode>=2 else 1
    def rank(x):
        v,b = x
        if v==align and v not in front:
            b = (b-offset)%widths[v]
        return (v not in front,direction*b,pos[v])
    order = sorted(((v,b) for v,n in widths.items() for b in range(n)),
                   key=rank)
    return order,widths


def one(d,env,step):
    op,n,args,fs,dest = step
    names,inputs = [],[]
    for x in args:
        if x in env:
            names.append("%a"+str(len(inputs)))
            inputs.append(env[x])
        else:
            names.append(x)
    body = dict(widths=list(map(len,inputs)),ops=[[op,n,names,fs,dest]],ret=[dest or n,"%t0"])
    value,dom,guard = execute(d,body,inputs)
    return value,d.both(dom,guard)


def verify_cut(p,t,j,w,goal,plan,equations):
    kind,col = goal
    require(type(plan) is list and len(plan)==2)
    mode,steps = plan
    require(type(mode) is int and 0<=mode<=8 and type(steps) is list)
    if mode==4:
        require(not steps and discharge(p,j,w,kind,col))
        return (0,0,0)
    require(all(type(i) is int and 0<=i<len(p["ops"]) for i in steps))
    require(steps==sorted(set(steps)) and (kind=="base" or j in steps))
    kept = set(steps)
    if mode<4:
        return part(p,t,j,w,kind,col,mode,kept,None,equations)
    require(j in kept and p["ops"][j][2][1].startswith("%"))
    stats = [part(p,t,j,w,kind,col,mode-5,kept,u,equations) for u in range(p["ops"][j][1])]
    return (max(z[0] for z in stats),sum(z[1] for z in stats),sum(z[2] for z in stats))


def part(p,t,j,w,kind,col,mode,kept,u,equations):
    # At the changed operator only, the two count expressions coincide.
    # Partition on the actual intermediate count, retaining its equality
    # as a guard even when substituting a constant in the instruction.
    if u is not None:
        data,count = p["ops"][j][2]
        order,widths = layout(p,kept,mode,data,u)
    else:
        order,widths = layout(p,kept,mode)
    d = Narrow(order)
    prove,work,clear = equations(d,w)
    try:
        free = {v:[None]*n for v,n in widths.items()}
        for i,(v,b) in enumerate(order):
            free[v][b] = d.intern(i,0,1)
        if u is not None:
            origin = count
            while origin not in free:
                k,_,src,_,_ = p["ops"][int(origin[2:])]
                if k!="zext" or not src[0].startswith("%"):
                    break
                origin = src[0]
            if origin in free:
                n = len(free[origin])
                free[origin] = [(u>>z)&1 for z in range(n)]
        a = {v:tuple(vs) for v,vs in free.items()}
        b = a.copy()
        live = valid = agree = 1
        compare = kind in ("pass","fail","safe")
        for i,step in enumerate(p["ops"]):
            name = "%t"+str(i)
            if i in kept:
                other = t["ops"][i]
                if i==j and u is not None:
                    value = tuple((u>>z)&1 for z in range(step[1]))
                    live = d.both(live,d.equal(a[count],value))
                    if not live:
                        return (len(d.nodes),0,0)
                    step = step[:2]+[[data,str(u)]]+step[3:]
                    other = [other[0],*step[1:]]
                a[name],good = one(d,a,step)
                live = d.both(live,good)
                if i<j:
                    b[name] = a[name]
                elif compare or (kind=="extension" and i==j):
                    b[name],ok = one(d,b,other)
                    valid = d.both(valid,ok)
            elif compare:
                # Outside this agreement condition either color is allowed.
                for x in step[2]:
                    if x in a and a[x]!=b[x]:
                        agree = d.both(agree,d.equal(a[x],b[x]))
        guard = live
        if compare:
            ret = p["ret"][1]
            if ret in a:
                valid = d.both(valid,d.equal(a[ret],b[ret]))
            if kind in ("safe","fail"):
                valid = d.inv(valid)
            guard = d.both(live,d.ite(agree,valid,1))
        if kind=="safe":
            require(guard==0)
        else:
            words = [(1,)]+[a["%a"+str(i)] for i in range(len(p["widths"]))]
            words.extend(a["%t"+str(i)] for i in range(len(p["ops"])))
            if kind=="extension":
                words.append(b["%t"+str(j)])
            prove(guard,words,[col])
        return (len(d.nodes),*work)
    finally:
        clear()
        d.ite.cache_clear()
        del d.ite


def local(p,t,j,w,cols,plans,equations):
    require(type(plans) is list)
    return [verify_cut(p,t,j,w,g,c,equations) for g,c in zip(goals(cols),plans,strict=True)] or [(0,0,0)]
