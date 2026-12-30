"""Repeat unresolved round-trip checks on identical bytes at a longer timeout.

All original attempts remain in their own directories. The emitted LLVM is
recovered by its digest, not rewritten by the retry.
"""
from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import csv
from hashlib import sha256
from pathlib import Path

from .alive import validate
from .roundtrip import FIELDS, NAME
from .typed import check


def run(args):
    out = args.output.resolve()
    out.mkdir(parents=True,exist_ok=False)
    todo,tasks = [],[]
    for folder in args.inputs:
        root = folder.resolve()
        with (root/"roundtrip.csv").open(encoding="ascii") as f:
            for row in csv.DictReader(f):
                if row["status"] in ("proved","different"):
                    continue
                token = "-".join((row["id"],row["side"],row["kind"]))
                label = row["id"]+"-"+row["side"]+"-"
                sources = {sha256(p.read_bytes()).hexdigest():p for p in root.glob(label+"*.ll")}
                a,b = row["src"],row["tgt"]
                task = (token,NAME,sources[a],sources[b],a,b)
                tasks.append((task,args.alive.resolve(),out,args.library,args.seconds))
                todo.append(row)
    check(len({t[0][0] for t in tasks})==len(tasks),"repeated case")
    totals = Counter()
    with (out/"roundtrip.csv").open("x",encoding="ascii",newline="") as fp:
        w = csv.DictWriter(fp,fieldnames=FIELDS,lineterminator="\n")
        w.writeheader()
        with ProcessPoolExecutor(args.jobs) as pool:
            for r,reply in zip(todo,pool.map(validate,tasks),strict=True):
                check(reply["src"]==r["src"] and reply["tgt"]==r["tgt"],"changed module")
                r.update(status=reply["status"],us=reply["us"])
                w.writerow(r)
                fp.flush()
                totals[r["status"]] += 1
                print(r["id"][:8],r["side"],r["kind"],r["status"],reply["us"]//1000,flush=True)
    print(totals)


if __name__=="__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("output",type=Path)
    ap.add_argument("inputs",type=Path,nargs="+")
    ap.add_argument("--alive",type=Path,required=True)
    ap.add_argument("--library",type=Path)
    ap.add_argument("--seconds",type=int,choices=(180,480),default=180)
    ap.add_argument("--jobs",type=int,default=2)
    run(ap.parse_args())
