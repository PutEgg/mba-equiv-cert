"""Reread only the size exclusions using exactly the original inventory.

A separate exploratory test. No eligibility decision is changed.
"""
from argparse import ArgumentParser
from pathlib import Path
from .bodies import process, SYMBOL
from .extract import lines
from .locked import inventory
from .post_e import read
from .typed import check


def run(root,out):
    folder = out/"modules"
    folder.mkdir(parents=True,exist_ok=False)
    seen = read(root/"controlsJK/ledger.jsonl")
    dropped = {r["id"]:r for r in seen if r["decision"]=="size"}
    cases = []
    for wave in "JK":
        for job in inventory(root,wave,folder):
            if not any((r["wave"],r["project"],r["unit"])==(wave,job[1]["id"],job[3])
                       for r in dropped.values()):
                continue
            _,rows = process(job)
            for r in rows:
                if r["id"] in dropped:
                    before = dropped[r["id"]]
                    check(all(before[k]==v for k,v in r.items() if k not in ("left","right")),
                          "comparison drift")
                    cases.append(dict(r,wave=wave,decision="size",function=SYMBOL,
                                      track="direct",module=r["id"]))
    check(set(dropped)=={r["id"] for r in cases},"missing case")
    lines(out/"inputs.jsonl",cases)
    print(len(cases),"oversize controls")


if __name__=="__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("root",type=Path)
    ap.add_argument("out",type=Path)
    args = ap.parse_args()
    run(args.root.resolve(),args.out.resolve())
