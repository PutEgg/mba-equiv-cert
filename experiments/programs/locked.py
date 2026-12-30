"""Two preselected pools. Fetch pinned public source archives, or select
complete signedness controls. Never run upstream executables or builds.
"""
from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import csv
from pathlib import Path, PurePosixPath
import json
import shutil
import subprocess
import tarfile

from .bodies import FIELDS, SYMBOL, digest, process
from .extract import fingerprint, lines
from .fetch import HERE, load, materialize
from .path_study import jobs
from .typed import check


PINS = {
    "J": ("60a898cdcf6fc335d796d888d3c61cedee624621da16ddb2786c37598f8856e4",
          1893, "181c91cfaae816a9e250410104b776c2febad35b1da3d121020502dc0ae90974"),
    "K": ("5692786ba18c195fc4f8c5e3ce9213cc2dc5a780b7884cb13dee02b09e6dcde6",
          3634, "55c87661b55e139663dc5bb23bdd10dafe60097584b3d966d4cb4f4010e59829")
}
PRIOR = "87cc8c9bbc14df9528bd437ff175673d7bba55c18e2700a095f8eab85043e982"


def pinned(wave):
    file = HERE/("sources-"+wave+".json")
    check(digest(file.read_bytes())==PINS[wave][0],"changed pool")
    return load(file)


def gcc(entry,folder):
    """Only C and header files from the gcc.c-torture subtree."""
    import hashlib
    check(entry["repo"]=="gcc-mirror/gcc","unexpected archive")
    root = folder/entry["id"]
    raw = folder/(entry["id"]+".tar.gz")
    if not raw.is_file():
        url = "https://codeload.github.com/"+entry["repo"]+"/tar.gz/"+entry["rev"]
        part = raw.with_suffix(".part")
        subprocess.run(["curl","--proto","=https","-fsSL","--retry","3","--max-time","900",
                        "--output",str(part),url],check=True)
        part.rename(raw)
    with raw.open("rb") as fp:
        checksum = hashlib.file_digest(fp,"sha256").hexdigest()
    root.mkdir()
    count = total = 0
    with tarfile.open(raw,"r|gz") as source:
        for info in source:
            path = PurePosixPath(info.name)
            if not info.isfile() or path.parts[1:4]!=("gcc","testsuite","gcc.c-torture"):
                continue
            check(path.parts[0].endswith("-"+entry["rev"]) and not path.is_absolute()
                  and ".." not in path.parts and "\\" not in info.name,"bad archive member")
            if path.suffix not in (".c",".h"):
                continue
            total += info.size
            check(total<20000000,"subtree size")
            file = root.joinpath(*path.parts[1:])
            file.parent.mkdir(parents=True,exist_ok=True)
            with source.extractfile(info) as src, file.open("xb") as dst:
                shutil.copyfileobj(src,dst)
            count += 1
    return dict(project=entry["id"],rev=entry["rev"],sha256=checksum,files=count)


def get(root,wave):
    folder = root/("sources"+wave)
    folder.mkdir(parents=True,exist_ok=True)
    log = folder/"archives.jsonl"
    records = {r["project"]:r for r in map(json.loads,log.read_text().splitlines())} if log.exists() else {}
    with log.open("a",encoding="ascii") as fp:
        for entry in pinned(wave):
            if entry["id"] in records:
                check((folder/entry["id"]).is_dir() and records[entry["id"]]["rev"]==entry["rev"],"incomplete")
                continue
            r = (gcc if wave=="K" else materialize)(entry,folder)
            print(json.dumps(r,sort_keys=True),file=fp,flush=True)
            print(wave,r["project"],r["files"],flush=True)
    inventory(root,wave,root)


def inventory(root,wave,modules):
    pinned(wave)
    data = list(jobs(root,modules,wave))
    names = "".join(c["id"]+"/"+n+"\n" for _,c,_,n,_ in data)
    check((len(data),digest(names.encode()))==PINS[wave][1:],"file selection changed")
    return data


def exclusions():
    src = HERE/"prior-J.csv"
    check(digest(src.read_bytes())==PRIOR,"exclusion registry")
    with src.open(encoding="ascii") as fp:
        rows = list(csv.DictReader(fp))
    return [{t["pair"] for t in rows if t["stratum"]==k} for k in ("paths","legacy")]


def select(data):
    # Recheck earlier keys under both historical wire formats.
    past,legacy = exclusions()
    used = set()
    for wave in "JK":
        count = 0
        candidates = [r for r in data if r["wave"]==wave]
        for r in sorted(candidates,key=lambda x:(x["stage"]!="early",x["blocks"]==1,
                                                fingerprint("body-v2",x["pair"]),x["id"])):
            q = r["pair"]
            old = q in past or any(fingerprint(i,r["left"],r["right"]) in legacy
                                   for i in range(-2,13))
            if not r["eligible_trace"]:
                r["decision"] = "size" if r["site"]>=0 else "layout"
            elif old:
                r["decision"] = "prior"
            elif q in used:
                r["decision"] = "duplicate"
            elif count>=96:
                r["decision"] = "cap"
            else:
                r["decision"] = "keep"
                used.add(q)
                count += 1
    return sorted(data,key=lambda r:r["id"])


def run(root,output,workers):
    for tool in ("clang-18","opt-18"):
        check("18.1.3" in subprocess.check_output([tool,"--version"],text=True).splitlines()[0],tool)
    modules = output/"modules"
    modules.mkdir(parents=True,exist_ok=False)
    todo = [job for tag in "JK" for job in inventory(root,tag,modules)]
    units,data = [],[]
    with ProcessPoolExecutor(workers) as pool:
        for i,(job,(unit,rows)) in enumerate(zip(todo,pool.map(process,todo),strict=True),1):
            units.append(dict(unit,wave=job[0]))
            data.extend(dict(r,wave=job[0]) for r in rows)
            if i%400==0:
                print("units",i,len(data),flush=True)
    check(len({r["id"] for r in data})==len(data),"id collision")
    ledger = select(data)
    selected = [dict(r,function=SYMBOL,track="direct",module=r["id"]) for r in ledger if r["decision"]=="keep"]
    lines(output/"units.jsonl",units)
    lines(output/"ledger.jsonl",({k:r[k] for k in [*FIELDS,"wave"]} for r in ledger))
    lines(output/"inputs.jsonl",selected)
    print(Counter((r["wave"],r["stage"],r["decision"]) for r in ledger))


if __name__=="__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("root",type=Path)
    parser.add_argument("--fetch",choices=list(PINS))
    parser.add_argument("--jobs",type=int,default=4)
    args = parser.parse_args()
    if args.fetch:
        get(args.root.resolve(),args.fetch)
    else:
        run(args.root.resolve(),args.root.resolve()/"controlsJK",args.jobs)
