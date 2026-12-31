"""Study O single-site controls. Attach every attempt to a selected driver pair."""
from argparse import ArgumentParser
from collections import Counter
from pathlib import Path
import subprocess

from . import ordinary,roots
from .ir import functions,Skip
from .publish import read,write,require,digest
from .roundtrip import NAME
from .stages import LLVM,checked,reason

FIELDS="parent kind index status record".split()


def run(root,pilot):
    lib=LLVM()
    opt=root/"optim"
    folder=root/"modules"
    rows=[]
    attempts=[]
    for t in read(opt/"inputs.jsonl"):
        for arm,tag,side,h in (("initial","src","left","src"),("final","direct","right","tgt")):
            path=opt/"modules"/(t["id"]+"-"+tag+".ll")
            require(digest(path)==t[h],"source module")
            ref=checked(functions(path.read_text())[NAME],lib,opt)
            require(ref[1]==t[side] and ref[2]==path.read_bytes(),"source endpoint")
            for j in range(ref[0].dynamic()):
                audit=dict(parent=t["id"],kind=arm,index=j,record="")
                meta={k:t[k] for k in roots.ATTRS}|dict(kind=arm,index=j)
                try:
                    changes={k:roots.change(ref,j,k,lib,opt) for k in ("signed","exact","both")}
                    signed=changes.pop("signed")
                    result=roots.record(meta,ref,signed,folder,changes)
                    audit.update(status="formed",record=result["id"])
                    rows.append(result)
                except (Skip,subprocess.TimeoutExpired,UnicodeError) as exc:
                    audit.update(status=reason(exc))
                attempts.append(audit)
    lookup={(r["project"],r["unit"]):r["sha256"] for r in read(root/"units.jsonl")}
    ledger=roots.select(rows,lookup,ordinary.history(pilot))
    chosen=[r for r in ledger if r["decision"]=="keep"]
    roots.save(root,"sites",chosen)
    write(root,"opportunities",FIELDS,attempts)
    write(root,"edits",roots.FIELDS,[{k:t[k]for k in roots.FIELDS} for t in ledger])
    if pilot:
        write(root,"prior-O-sites",roots.PAST,[{k:t[k]for k in roots.PAST} for t in ledger])
    print(Counter((r["kind"],r["status"])for r in attempts))
    print(Counter((r["kind"],r["decision"])for r in ledger))


if __name__=="__main__":
    ap=ArgumentParser(description=__doc__)
    ap.add_argument("driver",type=Path)
    ap.add_argument("--pilot",action="store_true")
    args=ap.parse_args()
    run(args.driver.resolve(),args.pilot)
