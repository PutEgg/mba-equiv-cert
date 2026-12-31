"""Check a restricted C membership switch against its first SROA form.

Accept exactly a single integer switch with stacked case labels returning
one and a default returning zero. The two readers meet only at a set of
integer values. An unchanged switch module is also checked with Alive2.
"""
import json
import os
import re
import subprocess

from .defined_cfg import Builder
from .extract import opt, fingerprint
from .ir import ID, functions
from .path_study import NAME
from .publish import require
from .roundtrip import NAME as SYMBOL, interface, module
from .stages import FLAGS


def source(root,project,entry):
    flags=[v for v in FLAGS if v not in ("-S","-emit-llvm")]
    env=["--sysroot="+os.environ["SYSROOT"]] if os.getenv("SYSROOT") else []
    args=["clang-18",*env,*flags,*project["args"],"-fsyntax-only","-Xclang","-ast-dump=json",entry["unit"]]
    raw=subprocess.run(args,capture_output=True,check=True,cwd=root,timeout=180)
    return from_ast(json.loads(raw.stdout),entry["symbol"],entry["line"])


def from_ast(tree,name,line):
    def kids(t,*kinds):
        body=[q for q in t.get("inner",[]) if not q["kind"].endswith("Attr")]
        require(tuple(q["kind"] for q in body)==kinds, "AST shape")
        return body

    require(tree["kind"]=="TranslationUnitDecl","translation unit")
    f,=[r for r in tree["inner"] if r["kind"]=="FunctionDecl" and r.get("name")==name
        and r["loc"].get("line")==line and any(t["kind"]=="CompoundStmt" for t in r.get("inner",[]))]
    param,compound=kids(f,"ParmVarDecl","CompoundStmt")
    require(param["type"]["qualType"]=="int" and f["type"]["qualType"] in
            ("bool (int)","_Bool (int)"),"bool function of int")
    switch,=kids(compound,"SwitchStmt")
    expr,body=kids(switch,"ImplicitCastExpr","CompoundStmt")
    ref,=kids(expr,"DeclRefExpr")
    require(expr["castKind"]=="LValueToRValue" and ref["referencedDecl"]["id"]==param["id"],
            "not a switch on the argument")
    arm,default=kids(body,"CaseStmt","DefaultStmt")
    tags=[]
    while arm["kind"]=="CaseStmt":
        expr,arm=kids(arm,"ConstantExpr",arm["inner"][-1]["kind"])
        ref,=kids(expr,"DeclRefExpr")
        require(expr["type"]["qualType"]=="int" and
                ref["referencedDecl"]["kind"]=="EnumConstantDecl","integer case")
        tags.append(ref["referencedDecl"]["id"])

    def result(arm):
        require(arm["kind"]=="ReturnStmt","direct return")
        cast,=kids(arm,"ImplicitCastExpr")
        lit,=kids(cast,"IntegerLiteral")
        require(cast["castKind"]=="IntegralToBoolean","boolean conversion")
        return int(lit["value"])

    require(result(arm)==1 and result(kids(default,"ReturnStmt")[0])==0,"return polarity")
    enum,=[e for e in tree["inner"] if e["kind"]=="EnumDecl" and
           set(tags)<={t["id"] for t in e.get("inner",[])}]
    values={}
    current=-1
    for t in enum["inner"]:
        if t["kind"].endswith("Attr"):
            continue
        require(t["kind"]=="EnumConstantDecl","enumerator")
        if t.get("inner"):
            z,=kids(t,"ConstantExpr")
            current=int(z["value"])
        else:
            current+=1
        require(-(1<<31)<=current<1<<31,"int enumeration")
        values[t["id"]]=current
        if set(tags)<=values.keys():
            break
    data=tuple(sorted(values[v] for v in tags))
    require(len(data)==len(set(data)) and data,"distinct labels")
    return data


def membership(body):
    _,header,lines=body
    signature=re.search(rf" i1 @[-A-Za-z_.$0-9]+\(i32 noundef ({ID})\)",header)
    require(signature and lines[0].endswith(":") and len(lines)>=11,"membership signature")
    x=signature[1]
    match=re.fullmatch(rf"switch i32 {re.escape(x)}, label ({ID}) \[",lines[1])
    require(match,"membership selector")
    default=match[1]
    end=lines.index("]")
    labels=[]
    for line in lines[2:end]:
        m=re.fullmatch(rf"i32 (-?[0-9]+), label ({ID})",line)
        require(m,"case syntax")
        labels.append((int(m[1]),m[2]))
    yes,={z for _,z in labels}
    keys=tuple(sorted(n for n,_ in labels))
    require(len(keys)==len(set(keys)) and keys and yes!=default,"distinct cases")
    one,a,two,b,finish,phi,ret=lines[end+1:]
    require({one,two}=={yes[1:]+":",default[1:]+":"} and finish.endswith(":")
            and a==b=="br label %"+finish[:-1], "unconditional joins")
    name,formula=phi.split(" = ")
    require(re.fullmatch(ID,name) and ret=="ret i1 "+name,"phi return")
    want=[f"[ true, {yes} ]",f"[ false, {default} ]"]
    require(formula in {"phi i1 "+", ".join(x) for x in (want,want[::-1])},"membership phi")
    return x,keys


def lower(body,root,source_keys):
    name,keys=membership(body)
    require(source_keys==keys,"different C and LLVM membership tests")
    isolated=module([interface([(name,32)],1),*body[2]]).encode("ascii")
    reread=functions(opt(isolated,root,NAME).decode())[SYMBOL]
    require(membership(reread)[1]==keys,"switch round trip")
    b=Builder()
    test=b.either(*(b.eq(32,"%a0",str(k%(1<<32))) for k in keys))
    zero=b.emit("xor",1,"1","1")
    b.emit("lshr",1,"0",zero)
    # On this switch all nonconstant SSA observations and block guards
    # are affine in the return. One copy of the return suffices.
    view=[["1",1,test,"1"]]
    return dict(widths=[32],ops=b.ops,ret=[1,test]),isolated,view,fingerprint(keys)
