"""Closed-form reference for the multi-block ordinary comparison in sample I.

Use the low byte, constant division by 256 and a sign correction. Impose the
domain separately. Check equivalence in both directions, including after
the signedness intervention. Reuse each distinct isolated body once.
"""
from argparse import ArgumentParser
from collections import Counter
import csv
import json
from hashlib import sha256
from pathlib import Path

from .alive import validate
from .roundtrip import NAME, interface, module
from .typed import check


def reference(signed, total):
    lines = [interface([("%x",32),("%b",32),("%s",32)],32),"entry:"]
    if not total:
        lines += ["%zero = icmp eq i32 %b, 0","%count = icmp ule i32 %b, 32",
                  "%position = icmp ult i32 %s, 32","%mid = and i1 %count, %position",
                  "%valid = or i1 %zero, %mid","br i1 %valid, label %good, label %bad",
                  "bad:","unreachable","good:"]
    extend = "sext" if signed else "zext"
    shift = "ashr" if signed else "lshr"
    lines += ["%z = trunc i32 %x to i8",f"%v = {extend} i8 %z to i64",
              "%k = and i32 %b, 63","%j = zext i32 %k to i64","%pow = shl i64 1, %j",
              "%a = mul i64 %v, %pow",f"%q = {shift} i64 %a, 8","%u = trunc i64 %q to i32",
              "%t = and i32 %s, 31","%v1 = shl i32 %u, %t","%active = icmp ne i32 %b, 0",
              "%v2 = select i1 %active, i32 %v1, i32 0","ret i32 %v2"]
    return module(lines)


def select(root, sub):
    folder = root/sub
    with (folder/"regenerated/roundtrip.csv").open() as f:
        records = [r for r in csv.DictReader(f) if r["kind"]=="forward"]
    with (folder/"ledger.jsonl").open() as f:
        cases = [r for r in map(json.loads,f) if r["function"]=="doMask256" and r["decision"]=="keep"]
    check(len(cases)==1, "unexpected sample")
    uid = cases[0]["id"]
    bodies = {}
    for row in records:
        if row["id"] != uid:
            continue
        side = row["side"]
        path = folder/"regenerated"/(uid+"-"+side+"-body.ll")
        check(sha256(path.read_bytes()).hexdigest()==row["src"],"body changed")
        bodies[side] = (uid,side,path,row["src"])
    return bodies


def run(args):
    compiler = select(args.root,"pathsI")
    intervention = select(args.root,"I")
    check(compiler["left"][-1]==intervention["left"][-1],"different base")
    out = args.output.resolve()
    logs = out/"logs"
    logs.mkdir(parents=True,exist_ok=False)
    result = []
    group = (("early",compiler["left"]),("driver",compiler["right"]),("signed",intervention["right"]))
    for name,(uid,side,path,pin) in group:
        for kind in ("spec","total"):
            alt = out/(name+"-"+kind+".ll")
            alt.write_bytes(reference(name=="signed",kind=="total").encode("ascii"))
            goal = sha256(alt.read_bytes()).hexdigest()
            for direction in ("forward","reverse"):
                a,b,src,tgt = (path,alt,pin,goal) if direction=="forward" else (alt,path,goal,pin)
                task = ("-".join((name,kind,direction)),NAME,a,b,src,tgt)
                r = validate((task,args.alive.resolve(),logs,args.library,10))
                r.pop("id")
                result.append(dict(id=uid,side=side,body=name,kind=kind,direction=direction,**r))
    with (out/"spec.csv").open("x",newline="",encoding="ascii") as f:
        tab = csv.DictWriter(f,fieldnames=list(result[0]),lineterminator="\n")
        tab.writeheader()
        tab.writerows(result)
    print(Counter((r["kind"],r["direction"],r["status"]) for r in result))


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("root",type=Path)
    ap.add_argument("output",type=Path)
    ap.add_argument("--alive",type=Path,required=True)
    ap.add_argument("--library",type=Path)
    run(ap.parse_args())
