"""Link standalone replay outcomes to the exact original inputs and intervals."""
from collections import Counter
from statistics import median

from holdout import EXP, check, is_key, join, rows
from validation import AUX, verify

ROOT = EXP/"traces"
PIN = "c9368518254caf781ea7361581133dbd7058a435fe72406f852bdd154f8f5359"


def keys(wave):
    d = EXP/("holdout-"+wave)
    if wave=="I":
        cohort = {r["id"]:r for r in rows(d/"ledger.csv") if r["decision"]=="keep"}
        def both(name):
            items = [r for p in (d,EXP/"after-I") for r in rows(p/(name+".csv"))]
            b = {r["id"]:r for r in items}
            check(len(items)==len(b),"overlap")
            return b
        trace,obs,word,bounds = [both(k) for k in ("trace","observation","word","bounds")]
    else:
        cohort = {r["id"]:r for r in rows(d/"sign/cases.csv")}
        trace = {r["id"]:r for r in rows(d/"trace.csv") if r["group"]=="control"}
        if wave=="G":
            trace.update({r["id"]:r for r in rows(AUX/"expanded.csv")})
        obs = join((d/"followup" if wave=="F" else d)/"observation.csv",cohort)
        word = join(d/"word.csv" if wave=="H" else AUX/("word-"+wave+".csv"),cohort)
        bounds = {r["id"]:r for r in rows(EXP/"bounds"/(wave+".csv"))}
    check(set(cohort)==set(trace)==set(word)==set(obs) and set(bounds)<=set(cohort),"wrong trace keys")
    return cohort,trace,word,obs,bounds


def success(r):
    return r["python"]==r["js"]=="verified"


def tally(wave):
    cohort,traces,words,obs,bounds = keys(wave)
    full,local,final = [join(ROOT/(wave+"-"+name+".csv"),cohort) for name in ("all","cuts","final")]
    c = Counter()
    sizes = []
    for uid,t in cohort.items():
        a,b,f = full[uid],local[uid],final[uid]
        src,ext,col = traces[uid],words[uid],obs[uid]
        check(t["pair"]==a["pair"]==b["pair"]==f["pair"] and a["proof"]==b["parent"]
              and a["basis"]==b["basis"]==src["payload"]==ext["payload"]
              and a["equations"]==b["equations"]==src["equations"]
              and a["k"]==b["k"]==src["k"]==ext["k"]
              and a["log_card"]==b["log_card"]==src["log_card"]==ext["log_card"]
              and a["word"]==b["word"]==ext["new"],"basis or word changed")
        if col["method"]=="missing":
            check(wave=="G" and uid not in bounds and a["flag"]==src["k"],"repaired case")
        else:
            check(a["flag"]==col["new"] and a["basis"]==col["payload"],"failure-bit mismatch")
        check(all(a[k]==b[k] for k in ("flag","hits","low","high")) and a["hits"]==col["hits"]
              and int(a["flag"])==int(a["k"])+int(uid in bounds),"wrong failure bit")
        if uid in bounds:
            g = bounds[uid]
            check(g["payload"]==a["basis"] and all(g[x]==a[x] for x in ("low","high","hits","k")),
                  "different hit range")
        else:
            check(a["low"]==a["high"]==a["hits"]=="0","nonzero count for equality")

        x,y = success(a),success(b)
        mode = "local" if y else "full" if x else "hint"
        check(success(f) and f["mode"]==mode and int(f["instructions"])==int(t["left_ops"])
              and all(is_key(v["proof"]) and int(v["size"])>0 for v in (f,a))
              and 0<int(f["width"])<=768,"final identity")
        if mode!="hint":
            check(f["proof"]==(b if y else a)["proof"],"nonidentical chosen evidence")
        else:
            check(wave=="G" and t["function"]=="efanoenc64" and t["project"]=="turbo","manual plan")
        seq = a["trials"].split()
        check(seq[-1]==a["python"]+"/"+a["js"] and seq.count("verified/verified")==int(x),
              "trial outcomes")
        check((b["failed"]=="-1")==is_key(b["proof"]) and int(b["solved"])<=int(b["total"]),
              "local plan")
        for r in (a,b,f):
            if success(r):
                check(int(r["python_us"])>0 and int(r["js_us"])>0 and int(r["size"])>0
                      and 0<=int(r["python_nodes"])<=220000 and 0<=int(r["js_nodes"])<=450000,
                      "replay resources")
        check((int(f["local"])==0 if mode=="full" else f["local"]==b["total"])
              and 0<=int(f["smaller"])+int(f["folded"])<=int(f["local"])
              and 0<=int(f["partitioned"])<=int(f["local"])-int(f["folded"]),"plan counts")
        c.update(n=1,full=int(x),cut=int(y),both=int(x and y),extra=int(y and not x),full_only=int(x and not y),
                 either=int(x or y),hint=int(not (x or y)),final=1,folded=int(f["folded"]),
                 smaller=int(f["smaller"]),partitioned=int(f["partitioned"]),local=int(f["local"]),
                 split_cases=int(int(f["partitioned"])>0),bad=int(uid in bounds),
                 enlarged=int(a["k"]!=a["word"]))
        sizes.append(int(f["size"]))
    return c,sizes


def compute():
    verify(ROOT,PIN)
    report = {}
    total,sizes = Counter(),[]
    for v in "FGHI":
        stats,items = tally(v)
        report[v] = dict(stats)
        total.update(stats)
        sizes.extend(items)
    check(total["n"]==total["both"]+total["extra"]+total["full_only"]+total["hint"]
          and total["final"]==total["n"] and total["hint"]==1,"matched endpoints")
    report["all"] = dict(total,total_bytes=sum(sizes),median_bytes=median(sizes),max_bytes=max(sizes))
    return report


def table(study):
    lines = [r"\begin{tabular}{@{}lrrrrrrrr@{}}",r"\toprule",
             r"Sample & $n$ & Global & Local & Both & G only & L only & Either & Final \\",r"\midrule"]
    for v,title in zip(["F","G","H","I","all"],["VI","VII","Suite","Confirmation","Total"],strict=True):
        r = study[v]
        if v=="all":
            lines.append(r"\midrule")
        fields = ("n","full","cut","both","full_only","extra","either","final")
        lines.append(" & ".join([title]+[str(r[k]) for k in fields])+r" \\")
    return "\n".join(lines+[r"\bottomrule",r"\end{tabular}"])+"\n"
