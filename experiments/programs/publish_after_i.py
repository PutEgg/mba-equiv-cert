"""Follow-ups to I, plus the independent rerun from pinned sources.

Do not export IR, terms, generated proofs, model assignments or test inputs.
"""
from argparse import ArgumentParser
import csv
import json
from pathlib import Path

from .guarded import FIELDS as GRID
from .publish import digest, index, require, write, check_sha
from .publish_bounds import EXPOSURE
from .publish_f import COMPARE, KERNEL, REFINE, table
from .publish_g import OBS, INC

COUNTS = "id pair bits status method split order live target lost gain different python js prior us".split()
SPECS = "id side body kind direction src tgt status us".split()


def filtered(path, keys):
    with path.open(encoding="ascii") as f:
        reader = csv.DictReader(f)
        require(reader.fieldnames == keys,"columns")
        data = list(reader)
    for r in data:
        for k,v in r.items():
            if k in ("id","src","tgt","pair","order"):
                check_sha(v)
            elif k in ("side","body","kind","direction","status"):
                require(v in {"left","right","early","driver","signed","spec","total","forward","reverse",
                              "proved","different","counted"},"tag")
            elif k=="prior":
                require(set(v.split()) <= {"limit","timeout","js-limit","js-timeout"},"earlier trial")
            else:
                require(v.isdigit(),"non-integer")
    return data


def additional(folder, output):
    for name, fields, path in (
            ("trace", REFINE, "refinement/refine.csv"), ("word", INC, "word/incremental.csv"),
            ("observation", OBS, "observation/observation.csv"), ("bounds", EXPOSURE, "bounds/exposure.csv")):
        table(output,name,fields,folder/path)


def repeat(root, again, output):
    output.mkdir()
    identity = []
    for name in ["pathsI/inputs","pathsI/ledger","pathsI/terms","I/inputs","I/ledger","I/minima/sign/inputs"]:
        file = name+".jsonl"
        a, b = digest(root/file),digest(again/file)
        require(a==b,"changed sample")
        identity.append(dict(file=file,first=a,again=b))
    write(output,"identity",["file","first","again"],identity)
    table(output,"defined",COMPARE,again/"I/defined/defined.csv")
    additional(again/"I/minima",output)

    def stable(f):
        with f.open(encoding="ascii") as fp:
            rows = list(csv.DictReader(fp)) if f.suffix==".csv" else list(map(json.loads,fp))
        return sorted(json.dumps({k:v for k,v in r.items() if k!="us" and not k.endswith("_us")},
                                 sort_keys=True,separators=(",",":")) for r in rows)
    for file in ("pathsI/typed/lean.jsonl","pathsI/full/status.jsonl","pathsI/full/z3.jsonl",
                 "pathsI/bridge/bridge.csv","pathsI/low/bridge.csv","pathsI/alive.jsonl",
                 "pathsI/regenerated/roundtrip.csv","I/alive.jsonl","I/regenerated/roundtrip.csv"):
        require(stable(root/file)==stable(again/file),"changed result "+file)


def publish(args):
    out = args.output
    out.mkdir(parents=True,exist_ok=False)
    repeat(args.root,args.again,out/"repeat")
    additional(args.extended/"extra",out)
    table(out,"kernel",KERNEL,args.kernel/"proofs.csv")
    table(out,"masked",GRID,args.grid/"grid.csv")
    counts = filtered(args.counts/"models.csv",COUNTS)
    write(out,"models",COUNTS,counts)
    specs = filtered(args.spec/"spec.csv",SPECS)
    for row in specs:
        name = "-".join(row[k] for k in ("body","kind","direction"))
        log = (args.spec/"logs"/(name+".txt")).read_text("utf8")
        if row["status"]=="different":
            require("ERROR: Source is more defined than target" in log,"unexpected mismatch")
        ref = args.spec/(row["body"]+"-"+row["kind"]+".ll")
        require(digest(ref)==row["tgt" if row["direction"]=="forward" else "src"],"spec digest")
    write(out,"spec",SPECS,specs)
    index(out)
    print("Supplement index", digest(out/"SHA256SUMS"))


if __name__=="__main__":
    ap = ArgumentParser(description=__doc__)
    for k in ("root","again","extended","kernel","grid","counts","spec","output"):
        ap.add_argument(k,type=Path)
    publish(ap.parse_args())
