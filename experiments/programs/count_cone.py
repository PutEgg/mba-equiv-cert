"""Replay a return congruence and the exact cones of all ordinary counts.

Run after scoring. Include every comparison irrespective of prior results.
"""
from argparse import ArgumentParser
from collections import Counter
import csv
from hashlib import sha256
from pathlib import Path
import subprocess
import sys
import time

from tools.verify_count_cone import same
from .barrel import points
from .count_models import schedules
from .extract import fingerprint
from .post_e import read
from .run import ROOT, dumps
from .typed import check

FIELDS = "id pair wave method result proof size python_us js_us attempts".split()


def run_one(t,out):
    a,b = t["left"],t["right"]
    check(fingerprint(a,b)==t["pair"],"different comparison")
    r = dict(id=t["id"],pair=t["pair"],wave=t["wave"],method=-1,result="sample",proof="",
             size=0,python_us=0,js_us=0,attempts="")
    for test in points(a["widths"]):
        try:
            matched = same(a,b,test)
        except ValueError:
            continue
        break
    else:
        return r
    if not matched:
        r["result"] = "unmatched"
        return r
    r["result"] = "unknown"
    trials = []
    for i,(order,split) in enumerate(schedules(a)):
        r["method"] = i
        plan = dict(point=test,order=order,split=split)
        wire = (dumps(dict(left=a,right=b,proof=plan))+"\n").encode()
        flags = []
        for key,cmd in (("python_us",[sys.executable,"-B","-O",ROOT/"tools/verify_count_cone.py"]),
                        ("js_us",["node",ROOT/"tools/verify_count_cone.mjs"])):
            start = time.perf_counter_ns()
            try:
                child = subprocess.run(cmd,input=wire,capture_output=True,timeout=25)
                check(child.returncode==0 and child.stdout in (b"VERIFIED\n",b"REJECTED\n"),"replay process")
                flags.append("verified" if child.stdout==b"VERIFIED\n" else "rejected")
            except subprocess.TimeoutExpired:
                flags.append("timeout")
            r[key] += (time.perf_counter_ns()-start)//1000
        trials.append("/".join(flags))
        if flags==["verified","verified"]:
            (out/(t["id"]+".jsonl")).write_bytes(wire)
            r.update(result="verified",size=len(wire),proof=sha256(wire).hexdigest())
            break
        if r["python_us"]+r["js_us"]>=120000000:
            break
    r["attempts"] = " ".join(trials)
    return r


if __name__=="__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("output",type=Path)
    ap.add_argument("inputs",nargs="+",type=Path)
    args = ap.parse_args()
    args.output.mkdir(parents=True,exist_ok=False)
    results = []
    with (args.output/"cones.csv").open("x",encoding="ascii",newline="") as f:
        tab = csv.DictWriter(f,fieldnames=FIELDS,lineterminator="\n")
        tab.writeheader()
        for src in args.inputs:
            for entry in read(src/"inputs.jsonl"):
                row = run_one(entry,args.output)
                print(row["wave"],row["id"][:8],row["method"],row["result"],flush=True)
                tab.writerow(row)
                results.append(row)
    print(Counter((r["wave"],r["result"]) for r in results))
