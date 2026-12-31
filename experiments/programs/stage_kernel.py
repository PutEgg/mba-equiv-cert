"""Post-study kernel replay of every L implication in the frozen corpus."""
from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
import csv
import os
from pathlib import Path
import subprocess

from .extract import fingerprint
from .post_e import index
from .run import ROOT
from .stage_hints import AUTO, HINTS, SWAP, hint
from .whole_lean import full_statement, check
from .word_replay import verify

SUPPORT = ("Word", "Columns", "ShiftBounds", "PathBounds", "Rotation", "Product")


def source(uid,t,original):
    names = [p+str(j) for p, side in (("a","lhs"),("b","rhs"))
             for j in range(len(t[side]["ops"]))]
    pre = original.split("  bv_decide (config")[0]
    header = ("import Product\nimport Rotation\nimport PathBounds\n"
              "open MBA.Product MBA.Rotation MBA.Paths MBA.Columns\n"
              "set_option linter.unusedVariables false")
    pre = pre.replace("import Std.Tactic.BVDecide",header)
    return pre+hint(uid[:8],names)+"\n"+original[original.index("#print axioms "):]


def jobs(root,out):
    inputs,terms=(index(root/(s+".jsonl")) for s in ("inputs","terms"))
    check(inputs.keys()==terms.keys(),"case list")
    full=AUTO|SWAP|set(HINTS)
    check(len(terms)==len(full)==len(AUTO)+len(SWAP)+len(HINTS) and
          {k[:8] for k in terms}==full,"kernel coverage")
    for key,t in terms.items():
        case=inputs[key]
        check(case["wave"]=="L" and fingerprint(case["left"],case["right"])==case["pair"],"id")
        original=full_statement(t)
        file=root/"typed"/("Check"+key+".lean")
        check(file.read_bytes()==original.encode("utf8"),"statement drift")
        yield out,180,"L",key,original,source(key,t,original),0,0,case["pair"]


def run(root,out,n):
    out=out.resolve()
    out.mkdir(parents=True,exist_ok=False)
    os.environ["LEAN_PATH"]=str(out)
    for stem in SUPPORT:
        name=stem+".lean"
        (out/name).write_bytes((ROOT/"formal"/name).read_bytes())
        subprocess.run(["lean","-o",stem+".olean",name],cwd=out,check=True)
    with ThreadPoolExecutor(n) as pool:
        data=list(pool.map(verify,list(jobs(root,out))))
    with (out/"proofs.csv").open("x",encoding="ascii",newline="") as f:
        wr=csv.DictWriter(f,fieldnames=list(data[0]),lineterminator="\n")
        wr.writeheader()
        wr.writerows(data)
    check(all(r["kernel"] for r in data),"unverified theorem")
    print(len(data),"kernel replays")


if __name__=="__main__":
    ap=ArgumentParser(description=__doc__)
    ap.add_argument("locked",type=Path)
    ap.add_argument("output",type=Path)
    ap.add_argument("--jobs",type=int,default=2)
    a=ap.parse_args()
    run(a.locked,a.output,a.jobs)
