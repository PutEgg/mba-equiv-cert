"""Supplement the original unrestricted flipped-return trials at one common input.

A single legal counterexample suffices to refute each direction. Never
replace timeouts, or infer anything from infeasible input assumptions.
"""
from argparse import ArgumentParser
import re
from pathlib import Path

from .alive import validate
from .extract import fingerprint
from .publish import read, require, write, digest
from .roundtrip import NAME


def specialize(blob):
    first=blob.split(b"\n")[0]
    label=re.search(rb"i32 noundef (%[-a-zA-Z0-9_.$]+)\)",first)
    require(label and b"%singleton" not in blob and blob.count(b"\nentry:\n")==1,"interface")
    assume=(b"%singleton = icmp eq i32 "+label[1]+b", 0\n"
            b"call void @llvm.assume(i1 %singleton)\n")
    code=blob.replace(b"\nentry:\n",b"\nentry:\n"+assume)
    if b"declare void @llvm.assume" not in code:
        code+=b"declare void @llvm.assume(i1)\n"
    return code


def literal(blob):
    # Constant specialization gives the same singleton without an assume
    # or a remaining symbolic dataflow dependency on the formal word.
    header,body=blob.split(b"\n",1)
    arg=re.search(rb"i32 noundef (%[-a-zA-Z0-9_.$]+)\)",header)
    require(arg,"input")
    out,n=re.subn(re.escape(arg[1])+rb"(?![-a-zA-Z0-9_.$])",b"0",body)
    require(n>0 and not re.search(re.escape(arg[1])+rb"(?![-a-zA-Z0-9_.$])",out),"use")
    return header+b"\n"+out


def run(bridge,stack,folder,tv,lib,fixed):
    folder.mkdir(parents=True,exist_ok=False)
    rows=[]
    for t in read(bridge/"inputs.jsonl"):
        if t["project"]!="m061" or t["kind"]!="pipeline":
            continue
        key=t["id"]
        paths={}
        for k in ("stack","flipped","final"):
            src=stack/(key+"-"+k+".ll")
            paths[k]=folder/(k+".ll")
            paths[k].write_bytes((literal if fixed else specialize)(src.read_bytes()))
        for other in ("flipped","final"):
            for a,b in (("stack",other),(other,"stack")):
                x,y=paths[a],paths[b]
                task=(fingerprint(key,a,b,"point"),NAME,x,y,digest(x),digest(y))
                result=validate((task,tv.resolve(),folder,lib,180))
                print(a,b,result["status"],flush=True)
                rows.append(dict(result,parent=key,first=a,second=b))
    require(len(rows)==4,"counterexample population")
    write(folder,"point",list(rows[0]),rows)


if __name__=="__main__":
    ap=ArgumentParser(description=__doc__)
    for k in ("bridge","stack","out","alive"):
        ap.add_argument(k,type=Path)
    ap.add_argument("--library",type=Path)
    ap.add_argument("--literal",action="store_true")
    a=ap.parse_args()
    run(a.bridge.resolve(),a.stack.resolve(),a.out.resolve(),a.alive,a.library,a.literal)
