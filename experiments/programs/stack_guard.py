"""Check private scalar stack accesses and validate the unedited final module.

This follow-up weakens only source-side TBAA attachments inside one named
function. It leaves all other instructions, metadata definitions and the
entire target module untouched. Refusal is a result. The syntax filter
is intentionally much narrower than LLVM IR.
"""
from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import ctypes as C
from pathlib import Path
import re
import subprocess

from .alive import validate
from .extract import fingerprint
from .paired import table
from .publish import digest, read, require, write
from .stages import digest as sha
from .typed import LLVM

I=r"%[-.A-Za-z0-9_$]+"
MD=r"(?:, !dbg !\d+)?(?:, !tbaa !(\d+))?"
ALLOCA=re.compile(rf"({I}) = alloca i(\d+), align \d+(?:, !dbg !\d+)?")
ACCESS=re.compile(rf"(?:{I} = (load)|(store)) i(\d+)(?: (?:{I}|-?\d+|true|false))?, ptr ({I}), align \d+{MD}")
LIFE=re.compile(rf"(?:tail )?call void @llvm\.lifetime\.(start|end)\.p0\(i64 [^,]+, ptr (?:nonnull )?({I})\).*")
RET=re.compile(rf"(?m)^([ \t]*)ret i(\d+) ({I}|-?\d+|true|false)((?:, !dbg !\d+)?)$")
TAGS=re.compile(r"(?m)^!(\d+) = !\{!(\d+), !\2, i64 0\}$")
FIELDS=("record query pair project arm status slots loads stores lifetime tagged tag_types "
        "raw stripped final changed").split()
PROOFS="id parent mode src tgt status us".split()


def locate(blob,name):
    hits=list(re.finditer(rb"(?ms)^define [^\n]*? @"+re.escape(name.encode("ascii"))+
                          rb"\([^\n]*\{\n.*?^\}",blob))
    require(len(hits)==1,"definition")
    return hits[0].span()


def region(blob,name):
    i,j=locate(blob,name)
    return blob[i:j].decode("ascii")


def parse(body,tags):
    allocation={}
    events=[]
    visits={}
    kinds=Counter()
    lines=body.splitlines()
    require(" ptr " not in lines[0] and not re.search(r"\bptr\b",lines[0]),"pointer")
    for raw in lines[1:-1]:
        s=raw.strip()
        slot=ALLOCA.fullmatch(s)
        if slot:
            key,width=slot.groups()
            require(key not in allocation and 1<=int(width)<=64,"stack")
            allocation[key]=int(width)
            kinds["slots"]+=1
            continue
        op=ACCESS.fullmatch(s)
        if op:
            load,store,n,addr,tag=op.groups()
            require(allocation.get(addr)==int(n),"access")
            action="loads" if load else "stores"
            kinds[action]+=1
            if tag is not None:
                require(tag in tags and visits.setdefault(addr,tag)==tag,"metadata")
                kinds["tagged"]+=1
            events.append((action,addr,int(n),tag is not None))
            continue
        life=LIFE.fullmatch(s)
        if life:
            require(life[2] in allocation and "!tbaa" not in s,"lifetime")
            events.append(("lifetime",life[2],0,False))
            kinds["lifetime"]+=1
            continue
        require(not re.search(r"\b(?:ptr|alloca|load|store|fence|cmpxchg|atomicrmw|asm|invoke|callbr)\b|!tbaa",s),
                "other_pointer")
        if re.search(r"\bcall\b",s):
            require(re.search(r"@llvm\.(?:abs|[su]m(?:ax|in)|ctpop|ctlz|cttz|bswap|bitreverse|fsh[rl])\.i\d+\(",s),
                    "callee")
    require(allocation and kinds["tagged"],"no_tags")
    stats={k:kinds[k] for k in ("slots","loads","stores","lifetime","tagged")}
    stats["tag_types"]=len(set(visits.values()))
    return allocation,events,stats


class Reader(LLVM):
    def __init__(self):
        super().__init__()
        P,U,B=C.c_void_p,C.c_uint,C.c_char_p
        for name,result,args in [
                ("GetNextBasicBlock",P,[P]),("GetAllocatedType",P,[P]),
                ("GetModuleContext",P,[P]),("GetMDKindIDInContext",U,[P,B,U]),
                ("GetMetadata",P,[P,U]),("GetFirstUse",P,[P]),
                ("GetNextUse",P,[P]),("GetUser",P,[P])]:
            fn=getattr(self.so,"LLVM"+name)
            fn.restype,fn.argtypes=result,args
            setattr(self,name,fn)

    def label(self,v):
        n=C.c_size_t()
        raw=self.GetValueName2(v,C.byref(n))
        require(raw and len(raw)==n.value,"name")
        return raw.decode("ascii")

    def inspect(self,blob,name):
        with self.read(blob) as mod:
            kind=self.GetMDKindIDInContext(self.GetModuleContext(mod),b"tbaa",4)
            f=self.GetNamedFunction(mod,name.encode("ascii"))
            require(f,"API_function")
            allocations={}
            uses={}
            commands=[]
            block=self.GetFirstBasicBlock(f)
            while block:
                ins=self.GetFirstInstruction(block)
                while ins:
                    code=self.GetInstructionOpcode(ins)
                    mark=bool(self.GetMetadata(ins,kind))
                    if code==26:
                        ty=self.GetAllocatedType(ins)
                        require(self.GetTypeKind(ty)==8 and not mark,"API_type")
                        allocations[ins]=("%"+self.label(ins),self.GetIntTypeWidth(ty))
                        uses[ins]=set()
                    elif code in (27,28,45):
                        if code==45:
                            op=self.label(self.GetCalledValue(ins))
                            if not op.startswith("llvm.lifetime."):
                                require(not mark,"API_call")
                                ins=self.GetNextInstruction(ins)
                                continue
                            verb,n="lifetime",0
                        elif code==27:
                            verb,n="loads",self.width(ins)
                        else:
                            verb,n="stores",self.width(self.GetOperand(ins,0))
                        pointer=self.GetOperand(ins,int(code!=27))
                        require(pointer in allocations,"API_operand")
                        uses[pointer].add(ins)
                        commands.append((verb,allocations[pointer][0],n,mark))
                    else:
                        require(not mark,"API_attachment")
                    ins=self.GetNextInstruction(ins)
                block=self.GetNextBasicBlock(block)
            for pointer,seen in uses.items():
                # Reject even a single additional use of a pointer, including
                # an address conversion or a user outside the parsed sequence.
                users=[]
                p=self.GetFirstUse(pointer)
                while p:
                    users.append(self.GetUser(p))
                    p=self.GetNextUse(p)
                require(len(users)==len(seen) and set(users)==seen,"API_escape")
            return dict(allocations.values()),commands


def strip(original,name,reader):
    left,right=locate(original,name)
    code=original[left:right].decode("ascii")
    tags=dict(TAGS.findall(original.decode("utf8","replace")))
    slots,events,stats=parse(code,tags)
    require(reader.inspect(original,name)==(slots,events),"API_stack")
    text,n=re.subn(r", !tbaa !\d+(?=\n)", "",code)
    require(n==stats["tagged"],"tag_removal")
    result=original[:left]+text.encode()+original[right:]
    check=[(op,v,w,False) for op,v,w,_ in events]
    require(reader.inspect(result,name)==(slots,check),"API_recheck")
    return result,stats


def flip(final,name):
    i,j=locate(final,name)
    code=final[i:j].decode("ascii")
    require("%invalidOutput" not in code and "!tbaa" not in code,"target")
    seq=iter(range(256))
    def edit(m):
        space,n,v,dbg=m.groups()
        w="%invalidOutput"+str(next(seq))
        return f"{space}{w} = xor i{n} {v}, -1{dbg}\n{space}ret i{n} {w}{dbg}"
    new,n=RET.subn(edit,code)
    require(n>0 and n==len(re.findall(r"(?m)^\s*ret ",code)),"returns")
    return final[:i]+new.encode()+final[j:]


def save(path,data):
    with path.open("xb") as f:
        f.write(data)
    require(digest(path)==sha(data),"local_hash")
    proc=subprocess.run(["opt-18","-passes=verify","-disable-output",str(path)],
                        capture_output=True,timeout=90)
    require(proc.returncode==0,"LLVM_verify")


def run(root,out,tv,lib,n):
    modules=out/"modules"
    logs=out/"logs"
    modules.mkdir(parents=True,exist_ok=False)
    logs.mkdir()
    cases={r["id"]:r for r in read(root/"ledger.jsonl")}
    originals=[t for t in table(root/"module/whole.csv") if t["mode"]=="original"]
    rows=[]
    index={}
    tasks=[]
    reader=Reader()
    for t in originals:
        uid=t["record"]
        r=cases[uid]
        name=r["symbol"]
        ref={k:t[k]for k in ("record","query","pair","arm")}
        row={k:"" for k in FIELDS}|dict(ref,project=r["project"],raw=t["src"],final=t["tgt"])
        paths=[root/"module/modules"/(t[k]+".ll") for k in ("src","tgt")]
        src,final=[p.read_bytes() for p in paths]
        require(r["pair"]==t["pair"] and t["query"]==r["representative"] and
                sha(src)==row["raw"] and sha(final)==row["final"],"frozen_modules")
        try:
            clean,stats=strip(src,name,reader)
            damaged=flip(final,name)
        except ValueError as e:
            reason=str(e)
            row.update(status=reason if re.fullmatch(r"[A-Za-z_]{1,32}",reason) else "unsupported")
            rows.append(row)
            continue
        clean_path=modules/(uid+"-in.ll")
        err_path=modules/(uid+"-flip.ll")
        save(clean_path,clean)
        save(err_path,damaged)
        row.update(stats,status="checked",stripped=sha(clean),changed=sha(damaged))
        rows.append(row)
        for label,goal in (("final",paths[1]),("changed",err_path)):
            key=fingerprint("stack_guard",uid,label)
            index[key]=dict(parent=uid,mode=label)
            tasks.append(((key,name,clean_path,goal,row["stripped"],row[label]),tv,logs,lib))
    write(out,"stack",FIELDS,rows)
    print(Counter(t["status"] for t in rows),flush=True)
    with ProcessPoolExecutor(n) as pool:
        data=[dict(t,**index[t["id"]]) for t in pool.map(validate,tasks)]
    write(out,"validations",PROOFS,data)
    print(Counter((t["mode"],t["status"]) for t in data),flush=True)


if __name__=="__main__":
    ap=ArgumentParser(description=__doc__)
    for k in ("roots","out","alive"):
        ap.add_argument(k,type=Path)
    ap.add_argument("--library",type=Path)
    ap.add_argument("--jobs",type=int,default=2)
    a=ap.parse_args()
    run(a.roots.resolve(),a.out.resolve(),a.alive.resolve(),a.library,a.jobs)
