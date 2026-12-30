"""Export only public identifiers, hashes and numerical replay measurements."""
from argparse import ArgumentParser
import csv
from pathlib import Path
from .publish import digest, index, require, write, check_sha


TIMES = "python python_us python_nodes python_calls python_terms js js_us js_nodes js_calls js_terms"
METRICS = "equations k log_card word flag low hits high"
FULL = ("id pair basis proof size method split "+METRICS+" "+TIMES+" trials").split()
LOCAL = ("id pair basis "+METRICS+" parent proof size failed total solved linear widest "
         "trials timeouts limits search_us "+TIMES).split()
FINAL = ("id pair mode proof size instructions width local folded partitioned smaller "+TIMES).split()
STATES = {"verified","rejected","timeout","skip","error"}


def read(folder,columns):
    with (folder/"evidence.csv").open("r",encoding="ascii") as fp:
        records = csv.DictReader(fp)
        require(records.fieldnames==columns,"columns")
        data = list(records)
    require(len({r["id"] for r in data})==len(data)>0,"not a unique selection")
    for row in data:
        for k,v in row.items():
            if k=="proof" and not v:
                require(columns==LOCAL and row["failed"]!="-1","absent proof")
            elif k in {"id","pair","basis","parent","proof"}:
                check_sha(v)
            elif k=="mode":
                require(v in ("local","full","hint","open"),"choice")
            elif k in ("python","js"):
                require(v in STATES,"status")
            elif k=="trials" and columns==FULL:
                pairs = [x.split("/") for x in v.split()]
                require(pairs and all(len(x)==2 and set(x)<=STATES for x in pairs),"trials")
            else:
                require(v.isdecimal() or (k=="failed" and v=="-1"),"not a number")
        if row["proof"]:
            obj = folder/(row["id"]+".jsonl")
            require(digest(obj)==row["proof"] and obj.stat().st_size==int(row["size"]),"proof mismatch")
    return data


def publish(args):
    out = args.output
    out.mkdir(exist_ok=False,parents=True)
    for group in "FGHI":
        d = args.root/("after"+group)
        for name,source,cols in [("all",args.all,FULL),("cuts",args.cuts,LOCAL),("final",args.final,FINAL)]:
            data = read(d/source,cols)
            write(out,group+"-"+name,cols,data)
    index(out)
    print(digest(out/"SHA256SUMS"))


if __name__=="__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("root",type=Path)
    ap.add_argument("output",type=Path)
    ap.add_argument("--all",default="all")
    ap.add_argument("--cuts",default="cuts")
    ap.add_argument("--final",default="final")
    publish(ap.parse_args())
