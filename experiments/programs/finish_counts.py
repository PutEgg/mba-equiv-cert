"""Complete the exact-count ledger without replacing any frozen results."""
from argparse import ArgumentParser
from collections import Counter
import json
from pathlib import Path
import subprocess
import sys

from .exposure_proof import record
from .extract import fingerprint
from .publish import read, require, write
from .run import ROOT
from .stages import csv_rows

FIELDS="live target lost gain different".split()


def rules(items):
    offers=[]
    for t in items:
        a,b=t["left"],t["right"]
        require(fingerprint(a,b)==t["pair"],"DAG")
        offers.extend([dict(left=a,right=b),dict(left=a,right=a),dict(left=b,right=a)])
    req=b"".join(map(record,offers))
    ref=None
    for lang,suffix in (([sys.executable,"-B","-O"],"py"),(["node"],"mjs")):
        cmd=lang+[ROOT/"tools"/("verify_slice_count."+suffix)]
        run=subprocess.run(cmd,input=req,timeout=120,check=True,capture_output=True)
        lines=run.stdout.splitlines()
        require(len(lines)==len(offers) and all(s==b"REJECTED" for j,s in enumerate(lines) if j%3),
                "damaged controls")
        result=[None if s==b"REJECTED" else json.loads(s) for s in lines[::3]]
        require(ref is None or result==ref,"formula disagreement")
        ref=result
    return ref


def complete(arm,root,models,axis):
    queries=read(root/"inputs.jsonl")
    prior={r["id"]:r for r in csv_rows(models/"models.csv")}
    require(len(prior)==len(queries)==len({t["id"] for t in queries}),"coverage")
    data=[]
    for t,rule in zip(queries,rules(queries),strict=True):
        key=t["id"]
        old=prior[key]
        require(old["pair"]==t["pair"],"frozen count")
        facts=([("diagram",{k:old[k]for k in FIELDS})] if old["status"]=="counted" else [])
        if rule:
            facts.append((rule["rule"],{k:rule[k]for k in FIELDS}))
        if key in axis:
            for r in axis[key]:
                require(r["pair"]==t["pair"],"input shear")
            hit=axis[key][0]
            require(all(r["live"]==hit["live"] and r["different"]==hit["different"]for r in axis[key]),
                    "context projection")
            facts.append(("axes",dict(live=hit["live"],target=hit["live"],lost="0",gain="0",
                                      different=hit["different"])))
        require(facts and all(facts[0][1]==v for _,v in facts),"missing or inconsistent census")
        kind,values=facts[0]
        row=dict(arm=arm,id=key,pair=t["pair"],bits=sum(t["left"]["widths"]),method=kind,
                 window=rule["rule"] if rule else "",table=fingerprint(rule) if rule else "",
                 independent=len(facts),damaged=4,**values)
        data.append(row)
    return data


def run(sample,development,shear,out):
    out.mkdir(parents=True,exist_ok=False)
    keys=csv_rows(shear/"exposure.csv")
    groups={k:[r for r in keys if r["id"]==k] for k in {r["id"] for r in keys}}
    require(len(groups)==4 and all({r["mode"] for r in z}=={"guarded","full"} and
                                  len(z)==2 for z in groups.values()),"axis cases")
    base=sample/"milestones/signed"
    rows=complete("dev",development/"milestones/signed",development/"models",{})
    rows+=complete("M",base,base/"models",groups)
    print(Counter((r["arm"],r["method"])for r in rows))
    print(Counter((r["arm"],r["window"])for r in rows))
    write(out,"complete",list(rows[0]),rows)


if __name__=="__main__":
    ap=ArgumentParser(description=__doc__)
    for k in ("sample","development","axes","out"):
        ap.add_argument(k,type=Path)
    opts=ap.parse_args()
    run(opts.sample,opts.development,opts.axes,opts.out)
