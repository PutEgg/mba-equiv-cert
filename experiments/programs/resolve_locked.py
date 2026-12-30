"""Retrospective checks for all J/K signedness cases left open.

Reuse an existing full candidate, if present. Otherwise regenerate points
and check a general one-column lift for the failure bit. This does not
modify results.csv. A selected proof must pass both independent consumers.
"""
from argparse import ArgumentParser
import csv
from hashlib import sha256
import json
from pathlib import Path
import signal

from tools.verify_diagram_set import generators
from tools.trace_cut import verify_cut
from tools.verify_barrel import Limit
from tools.verify_trace import equations, flag_parts, substitute
from .blind import METRICS, prepare, record
from .count_models import schedules
from .exposure import certify, discover, propose
from .extract import fingerprint
from .incremental import appended, certificate, grow
from .local_bundle import jobs
from .observation import augment, order
from .paired import table
from .post_e import read
from .trace_bundle import replay, scaled, sparse
from .trace_proof import at, columns, widths
from .trace_search import seek
from .typed import check


def bit_lift(p,q,points,w,size):
    """A nonzero failure bit can obey a congruence on the source.

    Try either color for a violation of the current column. Keep one
    point with maximal fiber among the violations seen so far. Only
    successful independent replay establishes coverage.
    """
    base = [augment(p,q,x) for x in points]
    h,col = certificate(base,w,size)
    extra = []
    while h<w:
        for bit,form in enumerate(flag_parts(col,w)):
            pt = propose(p,q,bit,[(w,form)])
            if pt is not None:
                break
        else:
            break
        trial = augment(p,q,pt)
        new,col = certificate(base+[trial],w,size)
        check(new>h,"fiber did not grow")
        h,extra = new,[pt]
    return extra,sparse(col),h


def flag_goal(t):
    p,q,j = t["left"],t["right"],t["site"]
    log = dict(added=0,calls=0)
    points = seek(p,log)
    w = widths(p)[1]
    samples = [augment(p,q,x) for x in points]
    a = [r[:-1] for r in samples]
    size = order(a,w)
    check(size==log["log_card"],"cardinality")
    ext,pos = appended(t)
    _,_,col,extra,_ = grow(ext,pos,points,size)
    marked,relation,h = bit_lift(p,q,points,w,size)
    groups = discover(p,q,points)
    lo,hi,hh,forms = certify(p,q,points,groups,size)
    colors = [dict(points=xs,normal=scaled(v,w)) for xs,v in zip(groups,forms,strict=True)]
    c = dict(points=points,extra=extra,flag=marked,base=scaled(columns(a,w,p),w),
             extension=[sparse(col)],colors=colors)
    if relation:
        c["flag_extension"] = relation
    k = len(points)
    return dict(program=p,site=j,certificate=c),h,dict(k=k,word=k+len(extra),flag=k+len(marked),
            log_card=size,low=lo,hits=hh,high=hi)


def backward(p,j,col):
    # Start from both the support of the equation and the domain marker.
    # Stop at products. Their free results overapproximate the data.
    ops = p["ops"]
    first = 1+len(p["widths"])
    support = {i for i in range(len(ops)) if col and col[first+i]}
    markers = {i for i,(op,n,_,_,_) in enumerate(ops) if op in ("shl","lshr","ashr") and n==1}
    for start in (support,support|markers,support|markers|{j}):
        keep = set()
        pending = list(start)
        while pending:
            i = pending.pop()
            if i in keep or ops[i][0]=="mul":
                continue
            keep.add(i)
            pending.extend(int(x[2:]) for x in ops[i][2] if x.startswith("%t"))
        yield sorted(keep)


def design(msg):
    env,targets = jobs(msg)
    p,_,j,_ = env
    cut = []
    for goal in targets:
        options = [[4,[]]]
        for keep in backward(p,j,goal[1]):
            options.extend([[mode,keep] for mode in (1,2,0,3)])
        for plan in options:
            try:
                signal.setitimer(signal.ITIMER_REAL,4)
                verify_cut(*env,goal,plan,equations)
            except (ValueError,Limit,RecursionError,TimeoutError):
                continue
            finally:
                signal.setitimer(signal.ITIMER_REAL,0)
            cut.append(plan)
            break
        else:
            raise ValueError("missing cut for "+str(len(cut)))
    return dict(msg,certificate=dict(msg["certificate"],cuts=cut))


FIELDS = "id wave pair initial basis same_basis revised proof size plan flag_log k log_card word flag low hits high".split()


def strengthen(t,msg,need):
    # Feed all existing color and flag witnesses back into the word
    # extension. This uses no fresh solver calls and retains every old
    # source point. Adding several points is unnecessary for a chain ring.
    c = msg["certificate"]
    pool = c["extra"]+c["flag"]+[v for part in c["colors"] or [] for v in part["points"]]
    ext,pos = appended(t)
    w = widths(t["left"])[1]
    old = [at(ext,v) for v in c["points"]]
    size = order(old,w)
    best = []
    for v in pool:
        m = generators(old+[at(ext,v)],w)[1]
        if m>size:
            size,best = m,[v]
    if len(best)<=len(c["extra"]) and (not best or
            generators(old+[at(ext,c["extra"][0])],w)[1]==size):
        return 0
    check(len(best)==1,"invalid candidate")
    h,col = certificate(old+[at(ext,best[0])],w,need["log_card"],pos)
    # An explicit row refutes the old column. Do not report its value.
    sample = at(ext,best[0])
    q = c["extension"][0]
    check(sum(sample[i]*int(a) for i,a in q)%(1<<w)!=0,"expected a failed congruence")
    c.update(extra=best,extension=[sparse(col)])
    need["word"] = need["k"]+1
    return 1


def one(entry,src,dest,raw):
    uid,p,q,j = entry["id"],entry["left"],entry["right"],entry["site"]
    check(entry["pair"]==raw["pair"]==fingerprint(p,q) and substitute(p,j)==q,"input drift")
    saved = src/(uid+"-goal.jsonl")
    revised = 0
    if saved.exists():
        wire = saved.read_bytes()
        check(sha256(wire).hexdigest()==raw["goal"],"candidate changed")
        msg = json.loads(wire)
        check(msg["program"]==p and msg["site"]==j,"different goal")
        need = {k:int(raw[k]) for k in METRICS}
        h = widths(p)[1] if msg["certificate"]["flag"] else 0
        revised = strengthen(entry,msg,need)
        plans = [("slice",design(msg))]
    else:
        check(raw["stage"]=="flag","unexpected missing candidate")
        msg,h,need = flag_goal(entry)
        plans = [("global",dict(msg,certificate=dict(msg["certificate"],order=o,split=s)))
                 for o,s in schedules(p)]
    for name,proof in plans:
        wire = record(proof)
        if all(replay(lang,wire,need,60)[0]=="verified" for lang in ("python","js")):
            break
    else:
        raise ValueError("no joint replay")
    basis = sha256(record(msg["certificate"]["points"])).hexdigest()
    (dest/(uid+".jsonl")).write_bytes(wire)
    return dict(id=uid,wave=entry["wave"],pair=entry["pair"],initial=raw["stage"],basis=basis,
                same_basis=int(basis==raw["basis"]),proof=sha256(wire).hexdigest(),size=len(wire),
                plan=name,revised=revised,flag_log=h,**need)


if __name__=="__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("selection",type=Path)
    ap.add_argument("output",type=Path)
    args = ap.parse_args()
    prepare()
    folder = args.selection/"proofs"
    initial = {r["id"]:r for r in table(folder/"results.csv")}
    inputs = read(args.selection/"inputs.jsonl")
    check(set(initial)=={t["id"] for t in inputs},"missing baseline")
    args.output.mkdir(parents=True,exist_ok=False)
    with (args.output/"repair.csv").open("x",encoding="ascii",newline="") as fp:
        tab = csv.DictWriter(fp,fieldnames=FIELDS,lineterminator="\n")
        tab.writeheader()
        for t in inputs:
            old = initial[t["id"]]
            if old["result"]=="verified":
                continue
            print(t["id"][:8],end=" ",flush=True)
            r = one(t,folder,args.output,old)
            tab.writerow(r)
            print(r["plan"],r["flag_log"],r["same_basis"],*[r[k] for k in METRICS],flush=True)
