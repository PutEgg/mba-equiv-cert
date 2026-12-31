"""Post-study localization of the only surviving driver comparison in L.

Read the pass diagnostics a second time with all passes enabled. Check
the complete arithmetic trajectory and the active, defined SSA values
of the last change. The diagnostic trace itself stays local.
"""
from argparse import ArgumentParser
from collections import Counter
import os
from pathlib import Path
import re
import subprocess
import tempfile

from tools.verify_barrel import Diagram, constant, execute
from .basis_count import histogram
from .cfg import parse
from .defined_cfg import lower
from .extract import command, fingerprint
from .ir import functions
from .path_order import orders
from .publish import read, require, write
from .stages import FLAGS, LLVM, checked, digest, manifest
from .wide import Product

HEAD=re.compile(rb"^; \*\*\* IR Dump (Before|After) ([^\n]+?) on ([^\n]+) \*\*\*\n",re.M)
STEPS="id number pass_name occurrence lhs rhs".split()
FIELDS=("id bitcode report invocations observed changes live events bits modified "
        "count_a count_b count_other reached_a reached_b reached_other active returned nodes").split()


def trajectory(raw,fn,root):
    lines=list(HEAD.finditer(raw))
    require(len(lines)==raw.count(b"*** IR Dump ") and len(lines)%2==0,"incomplete reports")
    found=False
    occurrences=Counter()
    total=0
    last=None
    chain=[]
    changes=[]
    api=LLVM()
    for i in range(0,len(lines),2):
        a,b=lines[i:i+2]
        require(a[1]==b"Before" and b[1]==b"After" and a.groups()[1:]==b.groups()[1:],"pass boundaries")
        end=lines[i+2].start() if i+2<len(lines) else len(raw)
        name=a[2].decode()
        occurrences[name]+=1
        if not found:
            if name!="SROAPass":
                continue
            found=True
        fragments=[raw[a.end():b.start()],raw[b.end():end]]
        if last is None:
            fragments=fragments[1:]
        total+=1
        for nr,fragment in enumerate(fragments):
            body=functions(fragment.decode())[fn]
            graph=parse(body)
            if last is None or last!=graph.key():
                require(last is None or nr==1,"unobserved transition")
                item=checked(body,api,root)
                if last is not None:
                    changes.append((i//2+1,name,occurrences[name]))
                chain.append(item)
                last=graph.key()
    return len(lines)//2,total,chain,changes


def observe(flow,d,xs):
    events=[]
    p=lower(flow,builder=Product,observe=lambda *args:events.append(args))
    row=list(xs)
    value,defined,ok=execute(d,p,xs,row)
    require((defined,ok)==(1,1),"partial input domain")

    def get(s,w):
        if s.startswith("%a"):
            return xs[int(s[2:])]
        if s.startswith("%t"):
            return row[len(xs)+int(s[2:])]
        return constant(w,int(s))

    observed=[]
    for here,w,v,good in events:
        reach=get(here,1)[0]
        active=d.both(reach,get(good,1)[0])
        observed.append((reach,active,get(v,w)))
    return value,observed


def compare(chain):
    before,after=[f[0] for f in chain[-2:]]
    require([b.name for b in before.order]==[b.name for b in after.order],"different block order")
    positions=[]
    for b,c in zip(before.order,after.order,strict=True):
        require(b.term==c.term and b.phi==c.phi,"branch or phi change")
        for (x,z),(y,t) in zip(b.ops,c.ops,strict=True):
            require(x==y,"instruction correspondence")
            if z!=t:
                require(z.op.startswith("cmp_s") and t.op=="cmp_u"+z.op[5:] and
                        (z.args,z.w,z.flags,z.dest)==(t.args,t.w,t.flags,t.dest),"other mutation")
                positions.append((b.name,x))
    require(len(positions)==2,"expected two predicate changes")
    order=next(orders(chain[0][1]))
    d=Diagram(order)
    try:
        arg={tuple(bit):d.intern(i,0,1)for i,bit in enumerate(order)}
        ns=chain[0][1]["widths"]
        xs=[tuple(arg[i,b]for b in range(n)) for i,n in enumerate(ns)]
        values=[observe(f[0],d,xs) for f in chain]
        require(all(v[0]==values[0][0] for v in values),"return mismatch")
        changed={}
        mismatch=0
        names=[]
        for block in before.order:
            names.append((block.name,None))
            names.extend((block.name,row[0]) for row in block.phi+block.ops)
        for name,(a,on,x),(b,other,y) in zip(names,values[-2][1],values[-1][1],strict=True):
            require((a,on)==(b,other),"reachability or availability changed")
            if x!=y:
                flip=d.inv(d.equal(x,y))
                require(d.both(flip,a)==0,"difference in a reached block")
                h=histogram(d,[1,flip,a])
                changed[name]=(sum(n for (f,v),n in h.items() if f),sum(n for (f,v),n in h.items() if v))
                mismatch+=d.both(flip,on)
        require(len(changed)==3 and set(positions)<=changed.keys(),"changes must be localized")
        report=[changed[t] for t in positions]
        report.extend(changed[t] for t in changed if t not in positions)
        return dict(live=1<<sum(ns),events=len(values[-1][1]),bits=sum(ns),
                    modified=len(changed),count_a=report[0][0],count_b=report[1][0],count_other=report[2][0],
                    reached_a=report[0][1],reached_b=report[1][1],reached_other=report[2][1],active=mismatch,returned=0,
                    nodes=len(d.nodes))
    finally:
        d.ite.cache_clear()
        del d.ite


def run(folder,out):
    out.mkdir(exist_ok=False,parents=True)
    stages=folder/"stages"
    cases=read(stages/"inputs.jsonl")
    r,=(t for t in cases if t["kind"]=="driver")
    item=next(t for t in manifest() if t["id"]==r["project"])
    unit=next(t for t in read(stages/"units.jsonl") if
              (t["unit"],t["project"])==(r["unit"],r["project"]))
    name=r["symbol"]
    root=folder/"sourcesL"/item["id"]
    require(digest((root/r["unit"]).read_bytes())==unit["sha256"],"changed unit")
    env=["--sysroot="+os.environ["SYSROOT"]] if os.getenv("SYSROOT") else []
    args=["clang-18",*env,*["-c" if a=="-S" else a for a in FLAGS],*item["args"],r["unit"],"-o","-"]
    plain=command(args,None,root)
    more=["-print-before-all","-print-after-all","-filter-print-funcs="+name]
    with tempfile.TemporaryFile() as fp:
        t=subprocess.run([*args,*(v for a in more for v in ("-mllvm",a))],stdout=subprocess.PIPE,
                         stderr=fp,cwd=root,check=True,timeout=180)
        require(t.stdout==plain and digest(plain)==unit["bc"] and fp.tell()<=128<<20,"module mismatch")
        fp.seek(0)
        raw=fp.read()
    count,n,chain,steps=trajectory(raw,name,root)
    require(chain[0][1]==r["left"] and chain[-1][1]==r["right"],"different endpoints")
    links=[]
    for i,(call,tag,occ) in enumerate(steps):
        links.append(dict(id=r["id"],number=call,pass_name=tag,occurrence=occ,
                          lhs=fingerprint(chain[i][1]),rhs=fingerprint(chain[i+1][1])))
    require([(e["pass_name"],e["lhs"],e["rhs"]) for e in links[:-1]]==
            [(t["pass_name"],t["lhs"],t["rhs"]) for t in cases if t["kind"]=="pass"
             and t["project"]==r["project"] and t["unit"]==r["unit"] and t["symbol"]==name],
            "different links in frozen sample")
    detail=dict(id=r["id"],bitcode=digest(plain),report=digest(raw),
                invocations=count,observed=n,changes=len(links),**compare(chain))
    write(out,"trajectory",STEPS,links)
    write(out,"activation",FIELDS,[detail])
    print([(t["number"],t["pass_name"],t["occurrence"]) for t in links])
    print({k:v for k,v in detail.items() if type(v) is int})


if __name__=="__main__":
    ap=ArgumentParser(description=__doc__)
    ap.add_argument("sample",type=Path)
    ap.add_argument("output",type=Path)
    a=ap.parse_args()
    run(a.sample,a.output)
