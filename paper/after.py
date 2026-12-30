"""Reassemble the retrospective checks on I. Require all original keys."""
from collections import Counter
from fractions import Fraction
import re

from confirmation import I, census, control_scores, key, points
from holdout import EXP, check, is_key, join, rows
from validation import verify

OUT = EXP/"after-I"
PIN = "d2e7a2ffce58c49eb4aa7cdeea72045b205b4ac8afe1a0c842dc73cf74eb0728"


def repeated(pool,traces,failures):
    d = OUT/"repeat"
    files = rows(d/"identity.csv")
    check(len(files)==6 and all(is_key(r["first"]) and r["first"]==r["again"] for r in files)
          and {r["file"] for r in files} == {s+".jsonl" for s in
          ("pathsI/inputs","pathsI/ledger","pathsI/terms","I/inputs","I/ledger","I/minima/sign/inputs")},
          "repeat input comparison")
    counts = Counter()
    for name, ids, keys in [
        ("defined",pool,"status claim native"),
        ("trace",traces,"k rank log_card equations status native"),
        ("word",traces,"k new final status w log_card native"),
        ("observation",traces,"k new w log_card hits after verified_by"),
        ("bounds",traces & failures,"k hits low high equations status")]:
        left, right = [join(p/(name+".csv"),ids) for p in (I,d)]
        if name=="trace":
            tests = {j:r["payload"] for j,r in right.items()}
        for j,t in left.items():
            u = right[j]
            check(all(t[k]==u[k] for k in keys.split()),"repeat value")
            if name!="defined":
                check(u["payload"]==tests[j] and is_key(u["payload"]), "repeat inputs")
            if name=="trace":
                counts.update(n=1, changed=int(t["payload"]!=u["payload"]))
    return dict(counts)


def rotation(pairs):
    frozen = join(I/"paths/lean.csv",pairs)
    ordinary = join(OUT/"kernel.csv",pairs)
    for j,t in ordinary.items():
        check(t["group"]=="I" and t["kernel"]=="1" and t["payload"]==pairs[j]["pair"]
              and t["original"]==frozen[j]["sha256"] and is_key(t["statement"]) and is_key(t["proof"])
              and set(t["axioms"].split()) <= {"propext","Classical.choice","Quot.sound"}, "ordinary proof")
    data = rows(OUT/"masked.csv")
    by_key = {(r["id"],r["guarded"]):r for r in data}
    check(len(data)==len(by_key)==12,"order trials")
    grid = {}
    for t in range(2,8):
        n = t*(t+1)
        a,b = [by_key[key("grid",n),i] for i in "01"]
        check(a["width"]==b["width"]==str(n) and a["order"]==b["order"] and a["pair"]==b["pair"]
              and is_key(a["order"]) and is_key(a["pair"]) and b["status"]=="proved","grid pairing")
        for r in (a,b):
            good = r["status"]=="proved"
            check(r["status"] in ("proved","limit") and is_key(r["payload"]) and int(r["us"])>0
                  and (0 < int(r["nodes"]) <= 220000)==good and
                  (r["python"]==r["js"]=="1")==good, "grid trial")
        grid[n] = [int(a["nodes"]),int(b["nodes"])]
    rotations = {t["function"] for t in pairs.values() if "rot" in t["function"]}
    check(rotations=={"rotr32","ma_rotl32","bit_rotl32","bit_rotl64","bit_rotr32","bit_rotr64"},
          "rotation names")
    return dict(grid=grid,kernel=len(ordinary),rotations=len(rotations))


def spec(pool,pairs):
    base = {r["function"]:r for r in pairs.values()}["doMask256"]
    signed = {r["function"]:r for r in pool.values()}["doMask256"]
    check(base["track"]=="direct" and signed["stage"]=="early" and
          base["blocks"]==signed["blocks"]=="4" and base["target_blocks"]=="1","field case")
    body = {(r["id"],r["side"]):r["src"] for d in ("compiler","control")
            for r in rows(I/d/"roundtrip.csv") if r["kind"]=="forward"}
    cases = rows(OUT/"spec.csv")
    data = {(r["body"],r["kind"],r["direction"]):r for r in cases}
    check(len(data)==len(cases)==12 and body[base["id"],"left"]==body[signed["id"],"left"],
          "body provenance")
    refs = {}
    for name, uid, side in (("early",base["id"],"left"),("driver",base["id"],"right"),
                            ("signed",signed["id"],"right")):
        for op in ("spec","total"):
            a,b = [data[name,op,k] for k in ("forward","reverse")]
            check(a["id"]==b["id"]==uid and a["side"]==b["side"]==side
                  and a["src"]==b["tgt"]==body[uid,side] and is_key(a["tgt"]) and a["tgt"]==b["src"]
                  and a["status"]=="proved" and b["status"]==("proved" if op=="spec" else "different"),
                  "reference results")
            refs[name,op] = a["tgt"]
    check(len(set(refs.values()))==4 and all(refs["early",k]==refs["driver",k] for k in ("spec","total")),
          "reference texts")
    return signed["id"]


def model_counts(pool,failures,field):
    data = join(OUT/"models.csv",pool)
    probs = {}
    c = Counter()
    for j,t in data.items():
        live,target,bits,lost,gain,diff = (int(t[k]) for k in "live target bits lost gain different".split())
        trial, split = int(t["method"]),int(t["split"])
        check(0 < live == target <= 1 << bits and lost==gain==0 and 0 <= diff <= live
              and (diff>0)==(j in failures) and t["pair"]==pool[j]["pair"] and t["status"]=="counted"
              and is_key(t["order"]) and 0<=trial<=7 and trial==len(t["prior"].split())
              and split==max(0,trial-3) and 1<int(t["python"])<=220000 and 1<int(t["js"])<=450000,
              "domain count")
        c.update(n=1,equal=int(not diff),unpartitioned=int(not split),first=int(trial==0))
        probs[j] = Fraction(diff,live)
        if j==field:
            check(bits==96 and live==(1<<32)*((1<<32)+32*32)
                  and diff==(1<<31)*sum(range(1,32)),"field count")
            c.update(field_live=live,field_bad=diff)
        elif diff:
            check(Fraction(15,32) <= probs[j] <= Fraction(1,2),"prevalence range")
            c.update(ordinary=1)
    c["split"] = max(int(x["split"]) for x in data.values())
    c["max_bits"] = max(int(x["bits"]) for x in data.values())
    return dict(c),probs


def compute():
    verify(OUT,PIN)
    _,pool,_,pairs = census()
    _,bad,selected = control_scores(pool)
    field = spec(pool,pairs)
    model,probs = model_counts(pool,bad,field)
    report = dict(repeat=repeated(pool,selected,bad), rotation=rotation(pairs), counts=model)
    records = []
    for stage,group,d in (("selected",selected,I),("additional",pool.keys()-selected,OUT)):
        result,_ = points(pool,group,bad,d)
        report[stage] = result
        trace,flag,word = [join(d/(s+".csv"),group) for s in ("trace","observation","word")]
        bounds = join(d/"bounds.csv",group & bad)
        for j in sorted(group, key=lambda x:(pool[x]["project"],pool[x]["function"])):
            t = pool[j]
            check(int(t["site"])>=0 and (j in selected)==(int(t["left_ops"])<=48), "extra controls")
            b = bounds.get(j,dict(low=0,high=0))
            rec = dict(id=j, stage=stage, name=t["function"], source=t["stage"], blocks=int(t["blocks"]),
                       size=int(t["left_ops"]), k=int(trace[j]["k"]), rank=int(trace[j]["rank"]),
                       new=int(word[j]["new"]), lo=int(b["low"]), hi=int(b["high"]), hits=int(flag[j]["hits"]),
                       rate=str(probs[j]))
            if j==field:
                report["field"] = rec
            records.append(rec)
    report["rows"] = records
    return report


def table(report):
    lines = [r"\begin{tabular}{@{}llrrrrrrrrr@{}}",r"\toprule",
             r"Function & IR & Blk & Ops & Rank & $k$ & $k'$ & Lo & Hit & Hi & $p$ \\",r"\midrule"]
    for r in report["rows"]:
        if r["stage"]=="additional" and not any("Larger bodies" in x for x in lines):
            lines.extend([r"\midrule",r"\multicolumn{11}{@{}l}{\emph{Larger bodies, after scoring}}\\"])
        name = re.sub("util_round_uint([0-9]+)_to_number_of_bits", r"round\1",r["name"])
        parts = [r"\texttt{"+name.replace("_",r"\_")+"}","E" if r["source"]=="early" else "O"]
        parts += [str(r[k]) for k in ("blocks","size","rank","k","new","lo","hits","hi")]
        prob = float(Fraction(r["rate"]))
        if prob and prob<1e-4:
            label = f"{prob*1e8:.2f}"+r"$\cdot10^{-8}$"
        else:
            label = f"{prob:.4f}" if prob else "0"
        lines.append(" & ".join(parts+[label])+r" \\")
    return "\n".join(lines+[r"\bottomrule",r"\end{tabular}"])+"\n"
