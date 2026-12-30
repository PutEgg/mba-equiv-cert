"""Final independent replay of selected local/whole plans.

Try the automatically produced local certificate when both consumers
accepted it. Else retain the original successful full plan. If neither
succeeded, a separately labeled hand-specified *cut* can be tried. Its
indices and bit order supply no equations or sample points.
"""
from argparse import ArgumentParser
from concurrent.futures import ProcessPoolExecutor
from collections import Counter
import csv
from hashlib import sha256
import json
from pathlib import Path
import resource
import time

from .extract import fingerprint
from .paired import table
from .run import dumps
from .trace_bundle import replay
from .typed import check
from tools.verify_trace import substitute

# Keep the count expression and the changed shift. The result of the
# comparison feeding select can remain free. This choice was made after
# seeing the failed plan search. Use it only for the recorded case.
HINTS = {
    "14a1c5cd497d116c77e60d6b8fdaf44c93d34a2a2c2c0a88e2f74fac4d5212e6":
        [[4,[]]]*8+[[2,[3,4,5,6,7]]]*2,
}


def ok(r):
    return r["python"]==r["js"]=="verified"


def one(job):
    full,local,out,a,b,source = job
    uid = a["id"]
    resource.setrlimit(resource.RLIMIT_CORE,(0,0))
    summary = {k:int(a[k]) for k in ("k","log_card","word","flag","low","hits","high")}
    check(all(a[k]==b[k] for k in ("id","pair","basis","equations",*summary)) and
          a["proof"]==b["parent"],"different goals")

    def read(d,r):
        data = (d/(uid+".jsonl")).read_bytes()
        check(sha256(data).hexdigest()==r["proof"],"different proof")
        return json.loads(data)

    def core(msg):
        return dict(msg,certificate={k:v for k,v in msg["certificate"].items()
                                     if k not in ("order","split","cuts","trim")})

    orig = read(full,a)
    if ok(b):
        chosen = read(local,b)
        mode = "local"
    elif ok(a):
        chosen = orig
        mode = "full"
    elif uid in HINTS:
        chosen = core(orig)
        chosen["certificate"]["cuts"] = HINTS[uid]
        mode = "hint"
    else:
        chosen = orig
        mode = "open"
    check(core(orig)==core(chosen),"point or equation changed")
    p = chosen["program"]
    t = substitute(p,chosen["site"])
    check(source["left"]==p and source["right"]==t and source["site"]==chosen["site"],"wrong program")
    key = fingerprint(source["parameter"],p,t) if "parameter" in source else fingerprint(p,t)
    check(key==source["pair"]==a["pair"],"wrong directed key")
    data = (dumps(chosen)+"\n").encode()
    r = dict(id=uid,pair=a["pair"],mode=mode,proof=sha256(data).hexdigest(),size=len(data),
             instructions=len(p["ops"]),width=sum(p["widths"]))
    plans = chosen["certificate"].get("cuts",[])
    r.update(local=len(plans),folded=sum(s==4 for s,t in plans),
             partitioned=sum(s>=5 for s,t in plans),
             smaller=sum(s!=4 and len(t)<len(p["ops"]) for s,t in plans))
    for key in ("python","js"):
        t = time.perf_counter_ns()
        r[key],details = replay(key,data,summary,180)
        r[key+"_us"] = (time.perf_counter_ns()-t)//1000
        for k in ("nodes","calls","terms"):
            r[key+"_"+k] = details.get(k,0)
    (out/(uid+".jsonl")).write_bytes(data)
    print(uid[:8],mode,r["python"],r["js"],flush=True)
    return r


def run(args):
    a,b,out=args.full,args.local,args.output
    out.mkdir(parents=True,exist_ok=False)
    selected = [json.loads(s) for f in args.cases for s in f.read_text().splitlines()]
    cases = {r["id"]:r for r in selected}
    check(len(cases)==len(selected),"duplicate input id")
    records = table(a/"evidence.csv")
    local = {t["id"]:t for t in table(b/"evidence.csv")}
    check({t["id"] for t in records}==set(local)==set(cases),"input mismatch")
    with ProcessPoolExecutor(args.jobs) as pool:
        results = list(pool.map(one,[(a,b,out,r,local[r["id"]],cases[r["id"]]) for r in records]))
    with (out/"evidence.csv").open("x",encoding="ascii",newline="") as fp:
        wr = csv.DictWriter(fp,fieldnames=list(results[0]),lineterminator="\n")
        wr.writeheader()
        wr.writerows(results)
    print(Counter((r["mode"],r["python"],r["js"]) for r in results))


if __name__=="__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("full",type=Path)
    ap.add_argument("local",type=Path)
    ap.add_argument("output",type=Path)
    ap.add_argument("--cases",type=Path,nargs="+",required=True)
    ap.add_argument("--jobs",type=int,default=2)
    run(ap.parse_args())
