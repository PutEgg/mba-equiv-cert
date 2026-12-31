"""Rebuild six development comparisons on three previously used J units."""
from argparse import ArgumentParser
from pathlib import Path

from .fetch import HERE, load
from .paired import table
from .publish import read, require
from .stage_release import PILOT
from .stages import run


def prepare(jk, out):
    projects = {t["id"]:t for t in load(HERE/"sources-J.json")}
    tasks = [("J",projects[s],jk/"sourcesJ",path) for s,path in PILOT]
    run(jk,out/"stages",tasks,3,[set() for _ in range(4)])
    reference = table(HERE/"prior-L.csv")
    ledger = read(out/"stages/ledger.jsonl")
    require(reference == [{k:t[k] for k in reference[0]} for t in ledger], "different pilot")


if __name__=="__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("jk",type=Path)
    ap.add_argument("output",type=Path)
    args = ap.parse_args()
    prepare(args.jk,args.output)
