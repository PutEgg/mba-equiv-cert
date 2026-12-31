"""Source overlap screens for L (post hoc) and M/N (prespecified).

Locate each queried compound statement by Clang AST offsets. Compare these
token strings with brace-delimited text in all earlier C and header files.
This heuristic includes inactive branches and does not expand macros.
"""
from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess

from .extract import fingerprint
from .fetch import HERE, load
from .paired import table
from .publish import digest, read, require, safe_name, write
from .stages import FLAGS, manifest

WORDS = set(b"""auto break case char const continue default do double else enum extern float
for goto if inline int long register restrict return short signed sizeof static struct
switch typedef union unsigned void volatile while _Alignas _Alignof _Atomic _Bool
_Complex _Generic _Imaginary _Noreturn _Static_assert _Thread_local""".split())
LEX = re.compile(
    rb"""//[^\n]*|/\*.*?\*/|(?:u8|[LuU])?(?:'(?:\\.|[^'\\\n])*'|"(?:\\.|[^"\\\n])*")"""
    rb"""|[a-zA-Z_]\w*|(?:\.[0-9]|[0-9])(?:[pPeE][+-]|[\w.])*"""
    rb"""|<<=|>>=|\.\.\.|->|\+\+|--|<<|>>|&&|\|\||[-+*/%&^|!<>=]=|##|\S""", re.S)
IDENT = re.compile(rb"[a-zA-Z_]\w*")
LABELS = ("exact","renamed","erased")
COLUMNS = "id pair origin tokens exact renamed erased".split()
OVERLAP = "id wave unit body symbol exact renamed erased".split()


def tokens(data):
    text = data.replace(b"\\\r\n",b"").replace(b"\\\n",b"")
    return [t for t in LEX.findall(text) if not t.startswith((b"//",b"/*"))]


def signatures(seq):
    words = {}
    names = []
    simple = []
    for t in seq:
        if t not in WORDS and IDENT.fullmatch(t):
            v = words.setdefault(t,len(words))
            names.append(v)
            simple.append(v)
        else:
            names.append(t)
            simple.append(None if t[:1].isdigit() or (t.startswith(b".") and t[1:2].isdigit())
                          or b'"' in t or b"'" in t else t)
    return tuple(seq),tuple(names),tuple(simple)


def coordinates(rec, root, job, *, include_expansions=False):
    flags = [v for v in FLAGS if v not in ("-S","-emit-llvm")]
    env = ["--sysroot="+os.environ["SYSROOT"]] if os.getenv("SYSROOT") else []
    name = rec["symbol"]
    safe_name(rec["file"])
    cmd = ["clang-18",*env,*flags,*job["args"],"-fsyntax-only","-Xclang","-ast-dump=json",
           "-Xclang","-ast-dump-filter","-Xclang",name,rec["unit"]]
    data = subprocess.run(cmd,capture_output=True,cwd=root,timeout=180,check=True).stdout
    text = data.decode().strip()
    found = []
    dec = json.JSONDecoder()
    while text:
        obj,pos = dec.raw_decode(text)
        text = text[pos:].lstrip()
        loc=obj.get("loc",{})
        if include_expansions and "expansionLoc" in loc:
            loc=loc["expansionLoc"]
            # The body still has to live entirely at ordinary source offsets.
            if not loc.get("file") or Path(loc["file"])!=Path(rec["file"]):
                continue
        if (obj.get("kind"),obj.get("name"),loc.get("line")) != (
                "FunctionDecl",name,rec["line"]):
            continue
        for g in obj.get("inner",[]):
            if g["kind"]=="CompoundStmt":
                where = g["range"]
                found.append((where["begin"]["offset"],where["end"]["offset"]))
    (a,b), = found
    file = root/rec["file"]
    data = file.read_bytes()
    require(data[a:a+1]==b"{" and data[b:b+1]==b"}","body offsets")
    seq = tokens(data[a:b+1])
    require(b"return" in seq,"body without literal return")
    return digest(file),seq


def blocks(data,lengths):
    if b"return" not in data or b"{" not in data:
        return
    seq = tokens(data)
    stack = []
    for i,t in enumerate(seq):
        if t==b"{":
            stack.append(i)
        elif t==b"}" and stack:
            start = stack.pop()
            if i+1-start in lengths:
                part = seq[start:i+1]
                if b"return" in part:
                    yield signatures(part)


def tag(key):
    # Typed numeric renaming labels cannot collide with literal tokens.
    return fingerprint([t.hex() if isinstance(t,bytes) else t for t in key])


def run(sample,older,jk,out,previous_l=None,*,include_expansions=False,previous_m=None,previous_n=None):
    out.mkdir(parents=True,exist_ok=False)
    if previous_n is not None:
        from .sample_o import manifest as cohort_o
        require(previous_l is not None and previous_m is not None and include_expansions,"O settings")
        selected,study,location=cohort_o(),"driver","sourcesO"
        known=table(HERE/"holdout-N/first/files.csv")
    elif previous_m is not None:
        from .sample_n import manifest as cohort_n
        require(previous_l is not None and include_expansions,"N settings")
        selected,study,location=cohort_n(),"roots","sourcesN"
        known=table(HERE/"holdout-M/first/files.csv")
    elif previous_l is None:
        selected,study,location=manifest(),"stages","sourcesL"
        known=table(HERE/"holdout-JK/followup/history/files.csv")
    else:
        from .sample_m import manifest as cohort_m
        selected,study,location=cohort_m(),"milestones","sourcesM"
        known=table(HERE/"holdout-L/followup/files.csv")
    items = {t["id"]:t for t in selected}
    cases = read(sample/study/"inputs.jsonl")
    pred = {(t["project"],t["unit"]):t["sha256"] for t in read(sample/study/"units.jsonl")}
    names = {r["symbol"].encode("ascii") for r in cases}
    ids,keys = {},[]
    seek = [set() for _ in LABELS]
    lengths = set()
    for rec in cases:
        root = sample/location/rec["project"]
        try:
            origin,seq = coordinates(rec,root,items[rec["project"]],
                                     include_expansions=include_expansions)
        except (ValueError,KeyError,subprocess.SubprocessError,OSError,UnicodeError,TypeError):
            if previous_l is None:
                raise
            # Negative counts below deliberately prevent a strict classification.
            keys.append(dict(id=rec["id"],pair=rec["pair"],origin="",tokens=0,
                             exact="",renamed="",erased=""))
            ids[rec["id"]]=(pred[rec["project"],rec["unit"]],"",rec["symbol"].encode("ascii"),None)
            continue
        lengths.add(len(seq))
        sig = signatures(seq)
        keys.append(dict(id=rec["id"],pair=rec["pair"],origin=origin,tokens=len(seq),
                         **dict(zip(LABELS,map(tag,sig)))))
        for k,goal in zip(sig,seek,strict=True):
            goal.add(k)
        ids[rec["id"]] = (pred[rec["project"],rec["unit"]],origin,rec["symbol"].encode("ascii"),sig)
    write(out,"body",COLUMNS,keys)
    reports,details = [],[]
    waves="ABCDEFGHIJK"+("L" if previous_l is not None else "")+("M" if previous_m is not None else "")
    if previous_n is not None:
        waves+="N"
    for w in waves:
        base = (previous_n if w=="N" else previous_m if w=="M" else previous_l if w=="L" else jk if w in "JK" else older)/("sources"+w)
        hashes,symbols = Counter(),Counter()
        hist = [Counter() for _ in LABELS]
        check = sha256()
        size,n = 0,0
        for t in sorted(load(HERE/("sources-"+w+".json")),key=lambda r:r["id"]):
            project = base/t["id"]
            require(project.is_dir(),"missing "+w+" sources")
            for f in sorted(project.rglob("*"),key=lambda p:p.as_posix()):
                if not (f.is_file() and f.suffix.lower() in (".c",".h",".inc",".inl")):
                    continue
                data=f.read_bytes()
                n+=1
                size+=len(data)
                digi=sha256(data).hexdigest()
                check.update((digi+"  "+f.relative_to(base).as_posix()+"\n").encode())
                hashes[digi]+=1
                for s in names:
                    if s in data and re.search(rb"\b"+re.escape(s)+rb"\b",data):
                        symbols[s]+=1
                for parts in blocks(data,lengths):
                    for g,k,c in zip(seek,parts,hist,strict=True):
                        if k in g:
                            c[k]+=1
        report=dict(wave=w,count=n,bytes=size,index=check.hexdigest())
        if len(reports)<len(known):
            require({k:str(v) for k,v in report.items()}==known[len(reports)],"prior files changed")
        reports.append(report)
        print(w,n,[sum(h.values())for h in hist],flush=True)
        for uid,(unit,src,name,sig) in ids.items():
            matches=({t:h[s] for t,h,s in zip(LABELS,hist,sig,strict=True)} if sig else
                     {t:-1 for t in LABELS})
            details.append(dict(id=uid,wave=w,unit=hashes[unit],body=hashes[src] if src else -1,
                                symbol=symbols[name],**matches))
    write(out,"files","wave count bytes index".split(),reports)
    write(out,"history",OVERLAP,details)
    print(sum(r["count"]for r in reports),
          {k:len({r["id"]for r in details if r[k]>0}) for k in OVERLAP[2:]},flush=True)


if __name__=="__main__":
    ap=ArgumentParser(description=__doc__)
    for f in ("sample","older","jk","out"):
        ap.add_argument(f,type=Path)
    ap.add_argument("--previous-l",type=Path,help="supply cohort L to screen cohort M")
    ap.add_argument("--previous-m",type=Path,help="supply cohort M to screen cohort N")
    ap.add_argument("--previous-n",type=Path,help="supply cohort N to screen cohort O")
    ap.add_argument("--include-expansions",action="store_true",
                    help="post hoc for M, frozen for N: match macro-generated names at the expansion site")
    o=ap.parse_args()
    run(o.sample,o.older,o.jk,o.out,o.previous_l,include_expansions=o.include_expansions,
        previous_m=o.previous_m,previous_n=o.previous_n)
