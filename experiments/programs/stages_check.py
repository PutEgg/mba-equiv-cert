"""Check that the selected programs occur in all numerical comparisons."""
from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from .check_locked import FIELDS, attempt
from .extract import fingerprint
from .paired import table
from .publish import digest, read, require, write
from .transfer import METRICS, replay


def checks(root,rows):
    expected={r["id"]:r for r in rows}
    count=Counter()
    for sub,name in (("compare","results"),("cones","cones")):
        directory=root/sub
        for r in table(directory/(name+".csv")):
            k=r["id"]
            route=r.get("mode","cones")
            count[k,route]+=1
            t=expected[k]
            require(r["pair"]==t["pair"],"comparison pair")
            if not r["proof"]:
                continue
            fname=k+("-"+route if route!="cones" else "")+".jsonl"
            path=directory/fname
            msg,=read(path)
            require(fingerprint(msg["left"],msg["right"])==t["pair"],"proof query")
            yield r,route,path,r["proof"]
    require(count==Counter((k,z) for k in expected for z in ("raw","masked","short","cones")),
            "incomplete comparison schedule")


def transfers(root,rows,route):
    table_rows=table(root/route/"transfer.csv")
    out=[]
    for r,t in zip(table_rows,rows,strict=True):
        require(r["id"]==t["id"] and r["pair"]==t["pair"],"transfer pair")
        if not r["proof"]:
            require(r["status"]!="verified","missing verified certificate")
            continue
        path=root/route/(r["id"]+".jsonl")
        require(digest(path)==r["proof"] and path.stat().st_size==int(r["bytes"]),"transfer digest")
        msg,=read(path)
        require(fingerprint(msg["left"],msg["right"])==t["pair"],"transfer query")
        result,val,raw=replay(t["left"],t["right"],msg["proof"],seconds=300)
        require(result==r["status"]=="verified" and raw==path.read_bytes(),"transfer replay")
        require(all(int(r[n])==val[n] for n in METRICS),"transfer results")
        out.append(dict(id=t["id"],pair=t["pair"],route=route,proof=r["proof"],
                        python=1,js=1,negative1=2,negative2=2,nodes_python=0,nodes_js=0))
    return out


def run(opts):
    root=opts.folder
    rows=read(root/"inputs.jsonl")
    require(all(t["pair"]==fingerprint(t["left"],t["right"]) for t in rows),"statement")
    with ThreadPoolExecutor(opts.jobs) as pool:
        records=list(pool.map(attempt,list(checks(root,rows))))
    for route in ("transfer","assisted"):
        records.extend(transfers(root,rows,route))
    write(root,"negative",FIELDS,records)
    print(Counter(r["route"]for r in records))


if __name__=="__main__":
    ap=ArgumentParser(description=__doc__)
    ap.add_argument("folder",type=Path)
    ap.add_argument("--jobs",type=int,default=3)
    run(ap.parse_args())
