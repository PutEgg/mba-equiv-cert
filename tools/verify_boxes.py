"""A sufficient certificate for four-input shift-and-product programs.

The proposal chooses three coordinate indices. The checker, not the
producer, constructs a partition of the entire input cube and proves
closure instruction by instruction. No enumeration of 32-bit words.
"""
from itertools import product
from math import prod

if __package__:
    from .verify_barrel import bits, numeral, require
    from .verify_diagram_set import generators
else:
    from verify_barrel import bits, numeral, require
    from verify_diagram_set import generators


def intervals(end,*cuts):
    a=sorted({0,end,*(t for t in cuts if 0<t<end)})
    return list(zip(a,a[1:]))


def partition(n,bias,site,partner):
    """Half-open boxes. Word i is q_i 2^c+r_i minus an optional bias,
    taken modulo 2^n. The last block covers all out-of-range counts.
    """
    size=1<<n
    for c in range(n):
        d=1<<c
        blocks=[]
        for i in range(3):
            parts=[]
            for lo,hi in intervals(size//d,int(i in (partner,bias)),
                                   (size//d)//2 if i==site else 0):
                for a,b in intervals(d,int(i==site),d-1 if i==bias and lo==0 else 0):
                    parts.append(((lo,hi),(a,b)))
            blocks.append(parts)
        for pq in product(*blocks):
            yield c,[interval for pair in pq for interval in pair]
    yield None,[(0,size)]*3+[(n,size)]


def scalar(v):
    return {0:v} if v else {}


def fixed(x):
    require(len(x)==int(0 in x))
    return x.get(0,0)


def add(x,y,factor=1):
    r=x.copy()
    for s,v in y.items():
        r[s]=r.get(s,0)+factor*v
        if not r[s]:
            del r[s]
    return r


def mul(x,y):
    r={}
    for i,a in x.items():
        for j,b in y.items():
            require(not (i&j))
            r[i|j]=r.get(i|j,0)+a*b
    return {i:v for i,v in r.items() if v}


class Cell:
    # Sparse integer polynomials on offsets from lower endpoints. Bit i in
    # a monomial means *one* occurrence of the corresponding offset.
    def __init__(self,n,box,c,bias):
        lengths=[b-a for a,b in box]
        self.mass=prod(lengths)
        self.maxima=[1]
        coords=[]
        for i,(a,b) in enumerate(box):
            self.maxima.extend([v*(b-a-1) for v in self.maxima])
            coords.append(add(scalar(a),{1<<i:1} if b>a+1 else {}))
        if c is None:
            self.args=coords
        else:
            d=1<<c
            self.args=[]
            for i in range(3):
                x=add(coords[2*i+1],coords[2*i],d)
                if i==bias:
                    x=self.wrap(add(x,scalar(1-d)),n)
                self.args.append(x)
            self.args.append(scalar(c))

    def bounds(self,x):
        lo=hi=x.get(0,0)
        for s,a in x.items():
            if s:
                v=a*self.maxima[s]
                lo+=min(v,0)
                hi+=max(v,0)
        return lo,hi

    def wrap(self,x,n):
        # A single multiple of 2^n must work over the whole box.
        result=add(x,scalar(-(x.get(0,0)>>n)<<n))
        lo,hi=self.bounds(result)
        require(0<=lo<=hi<1<<n)
        return result

    def equal(self,x,y):
        diff=add(x,y,-1)
        if not diff:
            return True
        lo,hi=self.bounds(diff)
        require(hi<0 or lo>0)
        return False

    def less(self,x,y):
        lo,hi=self.bounds(add(x,y,-1))
        require(hi<0 or lo>=0)
        return hi<0

    def right(self,x,c,n,signed):
        if not c:
            return x
        d=1<<c
        q={j:v//d for j,v in x.items() if v//d}
        lo,hi=self.bounds(add(x,q,-d))
        require(0<=lo<=hi<d)
        if signed and not self.less(x,scalar(1<<(n-1))):
            q=add(q,scalar((1<<n)-(1<<(n-c))))
        return q

    def run(self,p,view):
        env={"%a"+str(i):(n,v) for i,(n,v) in enumerate(zip(p["widths"],self.args,strict=True))}
        values=[]
        live=True

        def get(t,n):
            require(type(t) is str)
            bits(n)
            if t in env:
                require(env[t][0]==n)
                return env[t][1]
            return scalar(numeral(t,n))

        for j,item in enumerate(p["ops"]):
            require(type(item) is list and len(item)==5)
            op,n,terms,f,dest=item
            require(type(terms) is list and type(dest) is int and f==[])
            arity=3 if op=="select" else 1 if op=="zext" else 2
            require(len(terms)==arity)
            x=get(terms[0],1 if op=="select" else n)
            if arity>1:
                y=get(terms[1],n)
            if op=="zext":
                require(n<bits(dest))
                v=x
            elif op in ("cmp_eq","cmp_ne","cmp_ult"):
                require(dest==1)
                cond=self.less(x,y) if op=="cmp_ult" else self.equal(x,y)^(op=="cmp_ne")
                v=scalar(int(cond))
            else:
                require(dest==0)
                if op=="select":
                    z=get(terms[2],n)
                    v=y if fixed(x) else z
                elif op in ("add","sub","mul"):
                    z=mul(x,y) if op=="mul" else add(x,y,1 if op=="add" else -1)
                    v=self.wrap(z,n)
                elif op in ("and","or","xor") and n==1:
                    a,b=fixed(x),fixed(y)
                    v=scalar({"and":a&b,"or":a|b,"xor":a^b}[op])
                elif op in ("lshr","ashr","shl"):
                    c=fixed(y)
                    if c>=n:
                        live=False
                        v={}
                    elif op=="shl":
                        v=self.wrap(mul(x,scalar(1<<c)),n)
                    else:
                        v=self.right(x,c,n,op=="ashr")
                else:
                    raise ValueError("unsupported operation on boxes")
            values.append(v)
            env["%t"+str(j)]=(dest or n,v)
        require(type(p["ret"]) is list and len(p["ret"])==2)
        n,t=p["ret"]
        ret=get(t,n)
        if view=="all":
            return live,ret,values
        require(type(view) is list and len(view)<=256)
        obs=[ret]
        for ent in view:
            require(type(ent) is list and len(ent)==4)
            here,n,t,valid=ent
            active=fixed(get(here,1))&fixed(get(valid,1))
            data=get(t,n)
            obs.extend((scalar(active),data if active else {}))
        return live,ret,obs

    def inspect(self,ps,view):
        live,y,cols=self.run(ps[0],view)
        (s,a,_),(e,b,_),(j,d,_)=[self.run(p,"all") for p in ps[1:]]
        if not live:
            return None
        require(not e or self.equal(y,b))
        require(j==(s and e) and (not j or self.equal(d,a)))
        sign=not s or not self.equal(a,y)
        return int(sign)+2*int(not e),not s,[scalar(1),*self.args,*cols]

    @staticmethod
    def sample(cols):
        # Each coefficient is an integral combination of these evaluations
        # by Boolean inversion. Far vertices alone could lose even factors.
        masks={0}
        for joint in set().union(*cols):
            s=joint
            while s:
                masks.add(s)
                s=(s-1)&joint
        for m in sorted(masks):
            yield [sum(v for s,v in x.items() if not s&~m) for x in cols]


def summarize(ps,view,change,w):
    _,bias,site,partner=change
    n=ps[0]["widths"][0]
    require(n>=2 and all(type(i) is int and -1<=i<=2 for i in change[1:]) and site!=-1)
    require(len(ps)==4 and all(type(p) is dict and set(p)=={"widths","ops","ret"}
            and p["widths"]==[n]*4 and p["ret"][0]==ps[0]["ret"][0] for p in ps))
    bag=[[] for _ in range(4)]
    counts=[0]*5
    volume=cells=probes=0

    def thin(k):
        take,_=generators(bag[k],w)
        bag[k]=[bag[k][j] for j in take]

    for c,box in partition(n,bias,site,partner):
        cell=Cell(n,box,c,bias)
        volume+=cell.mass
        cells+=1
        value=cell.inspect(ps,view)
        if value is None:
            continue
        k,lost,cols=value
        counts[k]+=cell.mass
        if lost:
            counts[4]+=cell.mass
        for row in cell.sample(cols):
            bag[k].append(row)
            probes+=1
        if len(bag[k])>=400:
            thin(k)
    require(volume==1<<(4*n) and any(bag))
    for k in range(4):
        thin(k)
    return bag,w,counts,dict(nodes=0,cells=cells,probes=probes)
