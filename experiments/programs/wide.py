"""Supplementary replay on units excluded by the wide-product guard.

Follow the frozen front end. Allow a flagged product of two zero extensions
only with a checked width bound. Do not change the prospective results.
"""
from argparse import ArgumentParser
from collections import Counter
from pathlib import Path

from .defined_cfg import Builder, lower
from .extract import lines
from .ir import need
from .locked import exclusions, inventory
from .path_study import FIELDS, run_unit, select
from .post_e import read
from .trace_proof import typed
from .typed import check


class Product(Builder):
    def origin(self, name, width):
        need(name.startswith("%t"), "flag_width")
        op,n,_,_,m = self.ops[int(name[2:])]
        need(op=="zext" and m==width and 0<n<m, "flag_width")
        return n

    def flag(self, op, w, args, v, mark):
        if op!="mul" or w<=32:
            return super().flag(op,w,args,v,mark)
        check(mark in ("nuw","nsw"),"unknown flag")
        a,b = (self.origin(t,w) for t in args)
        need(a+b<=w-int(mark=="nsw"),"flag_width")
        # Both operands are nonnegative, and even their product is
        # strictly below 2^(a+b). Incoming validity bits remain in op().
        return "1"


def translate(flow):
    return lower(flow,builder=Product)


def wide(root,out):
    original = root/"pathsJK"
    modules = out/"modules"
    modules.mkdir(parents=True,exist_ok=False)
    units = {(r["wave"],r["project"],r["unit"]):r for r in read(original/"units.jsonl")
             if any(k.endswith("_flag_width") and n for k,n in r["counts"].items())}
    logs,items = [],[]
    for tag in "JK":
        for job in inventory(root,tag,modules):
            key = tag,job[1]["id"],job[3]
            if key not in units:
                continue
            before, _ = run_unit(job)
            check(before==units[key],"initial census")
            after, rows = run_unit(job,translate=translate)
            check(after["sha256"]==before["sha256"],"source mismatch")
            logs.append(after)
            items.extend(rows)
    check(len(logs)==len(units),"missing unit")
    prior,_ = exclusions()
    prior.update(r["pair"] for r in read(original/"ledger.jsonl"))
    ledger = select(items,prior)
    selected = [r for r in ledger if r["decision"]=="keep"]
    lines(out/"units.jsonl",logs)
    lines(out/"ledger.jsonl",({k:r[k] for k in FIELDS} for r in ledger))
    lines(out/"inputs.jsonl",selected)
    lines(out/"terms.jsonl",(dict(id=t["id"],flags=0,lhs=typed(t["left"]),rhs=typed(t["right"]))
                              for t in selected))
    print(len(logs), Counter((r["wave"],r["track"],r["decision"]) for r in ledger))


if __name__=="__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("root", type=Path)
    ap.add_argument("output", type=Path)
    args = ap.parse_args()
    wide(args.root.resolve(),args.output.resolve())
