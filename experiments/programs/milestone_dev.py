"""Reconstruct the L pilot and verify its full exclusion ledger before M."""
from argparse import ArgumentParser
from pathlib import Path

from .fetch import HERE
from .milestones import run
from .publish import digest, read, require, write
from .stages import manifest, prior


def development(sample,target):
    projects={x["id"]:x for x in manifest()}
    items=read(sample/"stages/units.jsonl")
    tasks=[("L",projects[r["project"]],sample/"sourcesL",r["unit"])
           for r in items if r["counts"].get("instrumented")]
    require(len(tasks)==135,"development batch")
    output=target/"milestones"
    run(output,tasks,3,prior())
    fields="id pair lhs rhs first second".split()
    records=read(output/"ledger.jsonl")
    require(len(records)==101,"development pairs")
    write(output,"prior-M",fields,[{k:t[k] for k in fields} for t in records])
    require(digest(output/"prior-M.csv")==digest(HERE/"prior-M.csv"),"exclusion ledger")


if __name__=="__main__":
    ap=ArgumentParser(description=__doc__)
    ap.add_argument("sample",type=Path)
    ap.add_argument("output",type=Path)
    cfg=ap.parse_args()
    development(cfg.sample.resolve(),cfg.output.resolve())
