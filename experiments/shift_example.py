"""A complete, dependency-free example for two shift dictionaries.

python3 -B -m experiments.shift_example --width 64 --certificate |
    node tools/verify_increment.mjs
"""
from argparse import ArgumentParser
import json

from experiments.check_sets import separators
from tools.verify_diagram_set import at, generators
from tools.verify_increment import extend, verify


def example(w):
    if type(w) is not int or not 2 <= w <= 64:
        raise ValueError("Use a width in 2..64")
    source = dict(widths=[w, w], ops=[["lshr", w, ["%a0", "%a1"], [], 0]], ret=[w, "%t0"])
    paired = extend(source, 0)
    old = [["0", "0"], ["1", "0"], ["0", "1"], ["1", "1"]]
    extra = [[str(1 << (w-1)), str(w-1)]]
    before = [at(source, p) for p in old]
    after = [at(paired, p) for p in old+extra]

    def lower_bound(rows):
        return [[str(k) for k in r] for r in separators(rows, w)]

    first = dict(points=old, separators=lower_bound(before))
    trial = dict(base=first, extra=extra, separators=lower_bound(after))
    entry = dict(program=source, site=0, certificate=trial)
    if not verify(**entry):
        raise ValueError("rejected incremental proof")
    return entry, before, after


def bundle(w):
    """All three optima and the exact hit range, using the same four old points."""
    before = example(w)[0]
    half = 1 << (w-1)
    old = before["certificate"]["base"]["points"]
    extra = before["certificate"]["extra"]
    # The last two readings agree modulo two. The scaled constraint
    # H*(y+z)=0 certifies an index of two in the enlarged free module.
    extend = [[[3,str(half)],[4,str(half)]]]
    failing = [[str(half),"1"],[str(half+1),"1"]]
    normals = []
    if w>2:
        failing += [[str(half+2),"1"],[str(half),"2"]]
    else:
        # The only failing words at width two have c=y=1.
        normals = [[[0,str(half)],[j,str(half)]] for j in (2,3)]
    colors = [dict(points=old,normal=[]),dict(points=failing,normal=normals)]
    order = [[i,b] for i in (1,0) for b in reversed(range(w))]
    c = dict(points=old,extra=extra,flag=extra,base=[],extension=extend,
             colors=colors,order=order,split=0,trim=True)
    return dict(program=before["program"],site=0,certificate=c)


def report(w):
    entry, a, b = example(w)
    x = entry["certificate"]
    return dict(width=w, inputs=x["base"]["points"]+x["extra"],
                source_minimum=len(a), extended_minimum=len(b),
                source_log2=generators(a,w)[1], extended_log2=generators(b,w)[1],
                rank_mod_2=generators(b,1)[1],
                old_agreed=all(r[-2] == r[-1] for r in b[:-1]),
                extra_logical=b[-1][-2], extra_arithmetic=b[-1][-1])


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--width", type=int, default=8)
    output = ap.add_mutually_exclusive_group()
    output.add_argument("--certificate", action="store_true")
    output.add_argument("--bundle", action="store_true")
    args = ap.parse_args()
    if args.bundle:
        print(json.dumps(bundle(args.width), separators=(",",":")))
    elif args.certificate:
        print(json.dumps(example(args.width)[0], separators=(",",":")))
    else:
        print(json.dumps(report(args.width), indent=2))
