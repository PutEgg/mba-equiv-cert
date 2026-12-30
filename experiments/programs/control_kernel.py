"""Reconstruct unchanged live and universal statements from recorded checks.

Replace the bit-blast tactic with ordinary proof terms in the equal cases.
Recheck the original concrete inputs by kernel reduction for every case.
"""
from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import csv
import os
from pathlib import Path
import re
import subprocess

from .control_hints import HINTS
from .defined import statement
from .kernel import audit, digest
from .post_e import index
from .run import ROOT
from .typed import check


def jobs(folders):
    for d in folders:
        cases = index(d/"inputs.jsonl")
        with (d/"defined/defined.csv").open(encoding="ascii") as fp:
            rows = list(csv.DictReader(fp))
        check(len(cases)==len(rows) and set(cases)=={r["id"] for r in rows},"different cases")
        for r in rows:
            uid,kind = r["id"],r["claim"]
            t = cases[uid]
            check(kind==r["status"] and kind in ("difference","equal"),"different result")
            src = (d/"defined"/("compare_"+uid+".lean")).read_bytes().decode()
            point = re.findall(r"let x\d+ : BitVec \d+ := (\d+)#\d+",src)
            original,key = statement(t["left"],t["right"],kind,point)
            check(src==original and digest(src)==r["lean"],"incorrect comparison")
            names = ["live_"+key]
            head = src.split("  bv_decide (config")[0]
            code = head.replace("import Std.Tactic.BVDecide",
                                "import Signedness\nimport PathBounds\nopen MBA.Signedness")
            if kind=="equal":
                names.append("comparison_"+key)
                variables = [s+str(i) for s in "st" for i in range(len(t["left"]["ops"]))]
                code += "  intro "+" ".join(variables)+"\n"+HINTS[uid[:8]]+"\n"
                code += "#print axioms "+names[-1]+"\n"
            goal = head[head.index("theorem "):]
            check(code.count(goal)==1 and
                  not any(x in code for x in ("bv_decide","native_decide","admit","sorry","axiom ")),
                  "changed statement or forbidden tactic")
            yield dict(id=uid,wave=t["wave"],pair=t["pair"],claim=kind,original=digest(src),
                       statement=digest(goal),proof=digest(code)),code,names


def verify(out,job):
    row,code,names = job
    f = out/(row["id"]+".lean")
    f.write_bytes(code.encode("utf8"))
    p = subprocess.run(["lean","-j1","-s","65536",f.name],cwd=out,text=True,
                       capture_output=True,timeout=150)
    log = p.stdout+p.stderr
    f.with_suffix(".log").write_text(log,encoding="utf8")
    axioms = [audit(name,log) for name in names]
    ok = p.returncode==0 and None not in axioms
    row.update(kernel=int(ok),axioms=" ".join(sorted(set().union(*axioms))) if ok else "")
    if not ok:
        print("unproved",row["id"][:8])
    return row


def main(args):
    out = args.output.resolve()
    out.mkdir(exist_ok=False,parents=True)
    os.environ["LEAN_PATH"] = str(out)
    for stem in ("Word","Columns","ShiftBounds","PathBounds","Signedness"):
        (out/(stem+".lean")).write_bytes((ROOT/"formal"/(stem+".lean")).read_bytes())
        subprocess.run(["lean","-o",stem+".olean",stem+".lean"],cwd=out,check=True)
    with ThreadPoolExecutor(args.jobs) as pool:
        data = list(pool.map(lambda job:verify(out,job),list(jobs(args.inputs))))
    with (out/"proofs.csv").open("x",encoding="ascii",newline="") as fp:
        table = csv.DictWriter(fp,fieldnames=list(data[0]),lineterminator="\n")
        table.writeheader()
        table.writerows(data)
    print(Counter((r["wave"],r["claim"],r["kernel"]) for r in data))
    check(all(x["kernel"] for x in data),"at least one proof failed")


if __name__=="__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("output",type=Path)
    ap.add_argument("inputs",type=Path,nargs="+")
    ap.add_argument("--jobs",type=int,default=3)
    main(ap.parse_args())
