"""Product fibers for source-trace profiles. Every retained row must
come from a concrete tuple. Extra directions have to lie in its span."""
from copy import deepcopy

if __package__:
    from .verify_barrel import Diagram, constant, require, numeral
    from .verify_diagram_set import generators
else:
    from verify_barrel import Diagram, constant, require, numeral
    from verify_diagram_set import generators


def prepare(ps,view,w,transform):
    require(transform==["product"] and w>=4)
    ns=ps[0]["widths"]
    plain=len(ns)==3
    n=ns[0]
    require(n>=4 and (ns[:2]==[w,w] if plain else len(ns)==2 and n<w))
    amended=deepcopy(ps)
    unit=0
    for p in amended:
        ops=p["ops"]
        if plain:
            op,width,args,flags,j=ops[0]
            require((op,width,sorted(args),flags,j)==("mul",w,["%a0","%a1"],[],0))
            ops[0]=["add",w,["%a0","0"],[],0]
            forbidden={"%a0","%a1"}
            start=1
        else:
            require(ops[0]==["zext",n,["%a0"],[],w] and ops[2]==["trunc",w,["%t1"],[],n])
            op,width,args,flags,j=ops[1]
            require((op,width,flags,j)==("mul",w,[],0) and len(args)==2 and args.count("%t0")==1)
            c=numeral(args[1-args.index("%t0")],w)
            require(c&1 and (not unit or c==unit))
            unit=c
            ops[1]=["or",w,["%t0","0"],[],0]
            forbidden={"%a0","%t0","%t1"}
            start=3
        require(not any(forbidden.intersection(row[2]) for row in ops[start:]) and p["ret"][1] not in forbidden)
    delta={1:1}
    size=len(ns)
    if view=="all":
        if unit:
            delta.update({size+1:1,size+2:unit})
    else:
        for j,(guard,width,key,valid) in enumerate(view):
            require(guard not in forbidden and valid not in forbidden)
            if key in forbidden:
                require(unit and guard==valid=="1")
                delta[size+3+2*j]=unit if key=="%t1" else 1
    return amended,unit,delta


def mass(d,g,xs,skip,census):
    # Ignore the unused y coordinate by dividing by 2^w after weighting.
    # y is not allowed among the fixed prefix variables here.
    n=len(xs[0])
    r=g
    total=0
    for bit in xs[0]:
        total+=census(d,r,skip)
        r=d.both(r,d.inv(bit))
    require(total%2==0 and n>=4)
    return total//2+census(d,r,skip)


def lift(ps,view,bag,w,unit,delta,masks):
    ns=ps[0]["widths"]
    n=ns[0]
    modulus=1<<w
    inverse=pow(unit,-1,1<<n) if unit else 0
    d=Diagram([])
    try:
        def concrete(point):
            xs=[constant(k,v) for k,v in zip(ns,point,strict=True)]
            parts,_,cols=masks(d,ps,xs,view)
            if sum(parts)!=1:
                return
            row=[1,*point,*(sum(x<<i for i,x in enumerate(t)) for t in cols)]
            return parts.index(1),row

        groups=[[] for _ in bag]
        for j,g in enumerate(bag):
            for row in g:
                z=row[1]
                point=[inverse*z%(1<<n),row[2]] if unit else [1,z,row[3]]
                pair=concrete(point)
                require(pair is not None and pair[0]==j)
                expected=row.copy()
                if unit:
                    for i,c in delta.items():
                        require(row[i]==z)
                        expected[i]=point[0]*c%modulus
                else:
                    expected[1:3]=[1,z]
                require(expected==pair[1])
                groups[j].append(expected)

        # Search for actual rows resolving the free directions. Correctness
        # uses only the membership tests below, independently of this grid.
        for j,g in enumerate(groups):
            if not g:
                continue
            origin=g[0]
            def complete():
                dim=generators(g,w)[1]
                for change in ([{i:c*(1<<n) for i,c in delta.items()}] if unit else [{1:1},{2:1}]):
                    row=[(x+change.get(i,0))%modulus for i,x in enumerate(origin)]
                    if generators(g+[row],w)[1]!=dim:
                        return False
                return True
            for value in (1,n,n-1,2,3,n//2,0):
                if complete():
                    break
                if value>=1<<ns[-1]:
                    continue
                for z in (0,1,2,3,4,6,8,12,(1<<(n-1))-2,1<<(n-1),(1<<(n-1))+4,(1<<n)-1):
                    points=([[z,value],[inverse*z%(1<<n),value]] if unit else
                            [[z,1,value],[1,z,value],[2,z//2,value]])
                    for p in points:
                        t=concrete(p)
                        if t and t[0]==j:
                            g.append(t[1])
                take,_=generators(g,w)
                g[:]=[g[i] for i in take]
            require(complete())
        return groups
    finally:
        d.ite.cache_clear()
        del d.ite
