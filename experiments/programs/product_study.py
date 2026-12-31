"""Post-study counts for every unresolved outcome in the first O run."""
from argparse import ArgumentParser
from copy import deepcopy
from pathlib import Path
import json
import subprocess
import sys

from .outcome_study import inputs, record, ROOT, MASKS, require, table, digest, write, fingerprint

FIELDS = "id pair record first second proof size damaged width python js".split()+MASKS


def trial(dest, ref, endpoints):
    msg = dict(zip(("left","right"), endpoints, strict=True))
    require([fingerprint(x) for x in endpoints] == [ref["first"],ref["second"]], "endpoints")
    bad = deepcopy(msg)
    mul = next(x for x in bad["right"]["program"]["ops"] if x[0]=="mul")
    mul[2][1] = "0"
    data = record(msg)
    payload = data+record(bad)+record(dict(msg, left=dict(msg["left"], returns=[])))
    result = {}
    for tag,cmd,ext in (("python",[sys.executable,"-B","-O"],".py"),("js",["node"],".mjs")):
        out = subprocess.run([*cmd,ROOT/"tools"/("verify_product"+ext)],input=payload,
                             capture_output=True,check=True,timeout=120).stdout.splitlines()
        require(len(out)==3 and out[1:]==[b"REJECTED"]*2, "product controls")
        t = json.loads(out[0])
        result[tag] = t.pop("nodes")
        if tag=="python":
            want = t
        else:
            require(t==want,"counts differ")
    counts = want["counts"]
    require(sum(map(int,counts))==1<<int(ref["bits"]), "partition")
    require(ref["unknown"]=="0" and ref["solver"]==fingerprint(
        ["sat" if int(n) else "unsat" for n in counts]),"independent solver")
    proof = dest/(ref["record"]+".jsonl")
    proof.write_bytes(data)
    return dict(**{k:ref[k] for k in FIELDS[:5]},proof=digest(proof),size=len(data),damaged=4,
                width=want["width"], **result, **dict(zip(MASKS,counts,strict=True)))


def run(root,dest):
    dest.mkdir(parents=True,exist_ok=False)
    pending = {r["record"]:r for r in table(root/"outcomes/outcomes.csv") if r["status"]!="verified"}
    rows = []
    for row,_,ep in inputs(root):
        if row["record"] in pending:
            rows.append(trial(dest,pending.pop(row["record"]),ep))
    require(not pending,"incomplete")
    write(dest,"product",FIELDS,rows)


if __name__=="__main__":
    ap=ArgumentParser(description=__doc__)
    ap.add_argument("root",type=Path)
    ap.add_argument("dest",type=Path)
    args=ap.parse_args()
    run(args.root,args.dest)
