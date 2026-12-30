"""Recompute the independent complete-body confirmation and later sensitivity checks."""
from collections import Counter
from hashlib import sha256
import json

from bounds import interval
from holdout import EXP, check, digest, is_key, join, rows
from validation import H, path_results, verify

I = EXP/"holdout-I"
WIDE = EXP/"history-I"
PIN = "d553e353b217968934d7d3a63079488a4ff31b3120a04140598fc541432becdc"
HISTORY = "e4e310651cc41828011d6ea521b4f3e96521ea15c10b8e12bbe33da215b3e724"


def key(*items):
    return sha256(json.dumps(items, separators=(",",":"), sort_keys=True).encode()).hexdigest()


def census():
    verify(I, PIN)
    verify(WIDE, HISTORY)
    summary = json.loads((I/"summary.json").read_bytes())
    verify(I/"paths", summary["paths"])
    check(digest(EXP/"sources-I.json") == "5ae1d3305cce151cbbbdace3a640c513f10bd32480c99151fb0e529666bba4ca"
          and digest(EXP/"prior-I.csv") == "45fb80e654d8bcf43e797d2cf844a28ada779bd76ad1cbd8e1e6ac319c492aba",
          "new sample")
    manifest = json.loads((EXP/"sources-I.json").read_bytes())
    projects = {r["id"]:r for r in manifest}
    all_names = [t["repo"].lower() for p in sorted(EXP.glob("sources-*.json"))
                 for t in json.loads(p.read_bytes())]
    check(len(all_names) == len(set(all_names)), "repeated project")
    archives = rows(I/"archives.csv")
    check(len(projects) == len(manifest) == len(archives) == 30 and all(is_key(r["sha256"])
          and projects[r["project"]]["rev"] == r["rev"] and int(r["files"]) > 0 for r in archives)
          and {r["project"] for r in archives} == projects.keys(), "project archives")
    prior = {x["pair"] for w in "GHI" for x in rows(EXP/f"prior-{w}.csv") if x["stratum"] == "paths"}
    check(len(prior) == 43 and {r["pair"] for r in rows(EXP/"prior-I.csv")} ==
          {r["pair"] for t in ("paths","inline") for r in rows(H/t/"ledger.csv")}, "earlier comparisons")
    units = rows(I/"units.csv")
    order = "".join(r["project"]+"/"+r["unit"]+"\n" for r in units)
    check(len(units) == 1632 and sha256(order.encode()).hexdigest() ==
          "d40981876cda40bcef91a8531856a4a8e45acaf5be6dd877bed6b71e48446e51", "file order")
    totals = Counter(projects=len(projects), files=len(units))
    units_by_key = {}
    for r in units:
        idx = r["project"], r["unit"]
        c = Counter({k:int(v) for k,v in r.items() if k not in {"project","unit","sha256"}})
        check(idx not in units_by_key and is_key(r["sha256"]) and min(c.values()) >= 0, "unit row")
        for stage in ("early", "optimized"):
            check(c[stage+"_compiled"]+c[stage+"_failed"] == 1 and c[stage+"_candidate"] ==
                  c[stage+"_eligible"]+sum(n for k,n in c.items() if k.startswith(stage+"_excluded_")),
                  "excluded controls")
        totals.update(c)
        units_by_key[idx] = c
    ledger = rows(I/"ledger.csv")
    taken, names, controls = set(), set(), {}
    for r in sorted(ledger, key=lambda x: (x["stage"]!="early",x["blocks"]=="1",key("body-v1",x["pair"]),x["id"])):
        uid, name, q = r["id"], r["function"], r["pair"]
        check(all(is_key(r[k]) for k in ("src","tgt","module_digest","graph","id","pair"))
              and r["stage"] in ("early","optimized") and int(r["dynamic"]) > 0
              and int(r["count_width"]) <= 64 and 1 <= int(r["blocks"]) <= 32
              and max(int(r[x]) for x in ("left_ops","right_ops")) <= 256, "body coordinates")
        units_by_key[r["project"], r["unit"]][r["stage"]+"_eligible"] -= 1
        label = ("prior" if q in prior else "duplicate" if q in taken else
                 "symbol" if name in names else "cap" if len(taken) >= 96 else "keep")
        check(label == r["decision"], "intervention selection")
        totals[label] += 1
        if label == "keep":
            taken.add(q)
            names.add(name)
            controls[uid] = r
    check(all(not (r["early_eligible"] or r["optimized_eligible"]) for r in units_by_key.values())
          and len(ledger) == len({t["id"] for t in ledger}) == summary["candidates"]
          and len(controls) == summary["kept"] and is_key(summary["goals"]) and is_key(summary["subset"]),
          "selected count")
    compiler, pairs = path_results(I/"paths", prior)
    check(compiler["units"]["eligible"] == totals["early_eligible"] and
          compiler["units"]["compiled"] == totals["early_compiled"], "screen consistency")
    totals.update(overlap=len({r["function"] for r in pairs.values()} & names))
    return dict(totals), controls, compiler, pairs


def translation(pool, group):
    data = rows(I/group/"roundtrip.csv")
    index = {(r["id"],r["side"],r["kind"]): r for r in data}
    check(len(data) == len(index) == 10*len(pool), "translation row count")
    c = Counter()
    for uid, r in pool.items():
        for side, mod in (("left","src"),("right","tgt")):
            def get(op):
                t = index[uid,side,op]
                check(t["query"] == r["pair"] and t["wave"] == "I" and t["module"] == r[mod]
                      and is_key(t["src"]) and is_key(t["tgt"]) and int(t["us"]) > 0, "module binding")
                return t
            a,b,x,y,z = [get(k) for k in ("forward","reverse","output","guard","erase")]
            check(a["status"] == b["status"] == "proved" and a["tgt"] == b["src"]
                  and a["src"] == b["tgt"] == x["src"] == y["src"] == z["tgt"]
                  and x["diagnosis"] == "value" and y["diagnosis"] == "domain"
                  and z["diagnosis"] in ("domain","ok") and x["status"] == y["status"] == "different"
                  and len({a["tgt"],x["tgt"],y["tgt"],z["src"]}) == 4, "roundtrip")
            if group == "control":
                check(a["src"] == r[mod], "isolated interface")
            c.update(verified=2,output=1,guard=1,erase=int(z["status"]=="different"))
    return dict(c)


def masked(pairs):
    out = rows(I/"followup/masked.csv")
    a,b = [{r["id"]:r for r in out if r["guarded"] == s} for s in "01"]
    check(len(out) == 2*len(a) and a.keys() == b.keys() and pairs.keys() <= a.keys(), "matched guards")
    synthetic = {}
    c = Counter()
    new = set()
    for j, first in a.items():
        second = b[j]
        for t in (first,second):
            success = t["status"] == "proved"
            check(is_key(t["payload"]) and is_key(t["pair"]) and t["status"] in ("limit", "proved")
                  and int(t["us"]) > 0 and (0 < int(t["nodes"]) <= 220000) == success
                  and (t["python"] == t["js"] == "1") == success, "paired result")
        check(is_key(first["order"]) and first["order"] == second["order"]
              and first["pair"] == second["pair"] and first["width"] == second["width"], "paired order")
        x,y = int(first["nodes"]),int(second["nodes"])
        if j in pairs:
            check(first["pair"] == pairs[j]["pair"] and first["width"] == "0", "paired input")
            c.update(before=int(x > 0), after=int(y > 0), costlier=int(y > x > 0), same=int(x == y > 0))
            if y:
                new.add(j)
            if y and not x:
                check(pairs[j]["function"] == "rotr32", "unexpected recovery")
                c.update(recovered=1,rotation_nodes=y)
        else:
            w = int(first["width"])
            check(j == key("masked-rotation", w) and w not in synthetic, "synthetic id")
            synthetic[w] = [x,y]
    check(sorted(synthetic) == [4,8,16,32,64], "synthetic sizes")
    from validation import bridge
    direct = {r["id"] for r in rows(I/"paths/full.csv") if r["status"] == "1"}
    frozen = direct | bridge(rows(I/"paths/bridge.csv"),pairs.keys()-direct)
    c.update(cumulative=len(frozen|new))
    return dict(c, family=synthetic), frozen


def control_scores(pool):
    first, tv = [join(I/(k+".csv"), pool) for k in ("defined","alive")]
    long = {j for j,r in pool.items() if max(int(r[k]) for k in ("left_ops","right_ops")) > 80}
    extra = join(I/"followup/long.csv", long)
    failures, traces = set(), set()
    c = Counter()
    for j,r in pool.items():
        d, t = first[j], tv[j]
        check((d["status"] == "oversize") == (j in long) and d["group"] == "control"
              and d["claim"] == d["status"] and is_key(d["lean"]) == (j not in long)
              and int(d["us"]) == int(d["replay_us"]) == 0, "first run recovery")
        actual = extra.get(j,d)
        state = actual["status"]
        check(state == actual["claim"] and state in ("equal","difference")
              and is_key(actual["lean"]) and t["src"] == r["src"] and t["tgt"] == r["tgt"]
              and (state == "equal" and t["status"] == "proved"
                   or state == "difference" and t["status"] == "different" and actual["native"]=="0"),
              "isolated results")
        if state == "difference":
            failures.add(j)
        active = int(r["site"]) >= 0 and int(r["left_ops"]) <= 48
        check(active == (r["eligible_trace"] == "1"), "trace predicate")
        if active:
            traces.add(j)
        c.update(n=1, multi=int(int(r["blocks"])>1), early=int(r["stage"] == "early"),
                 initial=int(j not in long), fixed=int(j in long), native=int(actual["native"]),
                 max_ops=0, multi_bad=int(int(r["blocks"])>1 and state=="difference"))
        c[state] += 1
    c["max_ops"] = max(int(t["left_ops"]) for t in pool.values())
    c["max_blocks"] = max(int(t["blocks"]) for t in pool.values())
    c["projects"] = len({r["project"] for r in pool.values()})
    return dict(c), failures, traces


def points(pool, traces, bad, folder=I):
    trace, flag, word = [join(folder/(s+".csv"), traces) for s in ("trace", "observation", "word")]
    limit = join(folder/"bounds.csv", traces & bad)
    c = Counter()
    extra = set()
    for j in traces:
        a,b,z = trace[j], flag[j], word[j]
        check(a["status"] == z["status"] == "verified" and a["group"] == "control"
              and b["verified_by"] == "triangular" and is_key(a["payload"])
              and all(is_key(x) for x in (a["lean"],z["lean"],z["proof"]))
              and all(a[k] == b[k] == z[k] for k in ("k","log_card","payload")), "verified points")
        fail = j in bad
        k, w = int(a["k"]), int(z["w"])
        check(b["w"] == z["w"] and int(b["new"]) == k+fail and is_key(b["proof"]) == fail
              and 0 <= int(b["hits"]) <= k and (b["method"] == "zero") == (not fail)
              and int(b["after"]) == int(a["log_card"])+w*fail, "flag extension")
        inc = int(z["first"]) < int(z["final"])
        check(0 <= int(z["first"]) <= int(z["final"]) < w and int(z["new"]) == k+inc
              and inc == (int(z["changes"]) > 0), "word increment")
        if inc:
            extra.add(j)
        c.update(n=1,multi=int(int(pool[j]["blocks"])>1),base=k,word=k+inc,flag=k+fail,
                 extra=int(inc), failures=int(fail),visible=int(int(b["hits"])>0),
                 lower_rank=int(int(a["rank"]) < k), native=int(a["native"]), new_native=int(z["native"]))
    ext = interval(limit,flag)
    check(ext["verified"] == len(limit) and ext["hint"] == 0, "prospective rank certificates")
    return dict(c, interval=dict(ext)), extra


def compute():
    counts, pool, comp, pairs = census()
    intervention, failures, traces = control_scores(pool)
    sets, add = points(pool,traces,failures)
    graph = {t["function"] for t in pairs.values()}
    check(graph <= {r["function"] for r in pool.values()}, "names overlap")
    diagram, frozen = masked(pairs)
    check(len(frozen) == comp["scored"], "projection")
    report = dict(census=counts, controls=intervention, compiler=comp, sets=sets, mask=diagram,
                  translation={k:translation(s,k) for k,s in (("compiler",pairs),("control",pool))})
    all_ids = set(pairs)|set(pool)
    check(len(all_ids) == len(pairs)+len(pool), "identifier clash")
    clean = all_ids
    corpus = rows(WIDE/"files.csv")
    check([x["wave"] for x in corpus] == list("ABCDEFGH") and
          all(is_key(r["index"]) and min(int(r[k]) for k in ("count","bytes")) > 0 for r in corpus),
          "expanded token scan")
    for name, folder, files in (("screen", I, sum(len(rows(d/"units.csv")) for d in
              (EXP/"paths",EXP/"holdout-G/paths",H/"paths"))),
              ("wide", WIDE, sum(int(x["count"]) for x in corpus))):
        ids = join(folder/"identifiers.csv",all_ids)
        kept = set()
        for j,r in ids.items():
            check(r["group"] == ("compiler" if j in pairs else "control"), "screen stratum")
            if not any(int(r[k]) for k in "ABCDEFGH"):
                kept.add(j)
        check(kept <= clean, "screen order")
        clean = kept
        report[name] = dict(files=files, pairs=len(pairs.keys()&kept), scored=len(frozen&kept),
                            control=len(pool.keys()&kept), bad=len(failures&kept), proofs=len(traces&kept),
                            extra=len(kept&add), covered_failures=len(traces&failures&kept))
    return report


def table(report):
    a,b = report["compiler"], report["controls"]
    lines = [r"\begin{tabular}{@{}lrrrrrr@{}}", r"\toprule",
             r"Selection & Unique & Multi & Projects & Alive2 & Lean & Both \\", r"\midrule"]
    def line(*items):
        return " & ".join(map(str, items))+r" \\"
    lines += [line("Compiler",a["n"],a["multi"],a["projects"],a["alive"],a["lean"],a["scored"]),
              line("Signedness",b["n"],b["multi"],b["projects"],b["n"],b["initial"],"--"),
              r"\midrule",r"Earlier files & Pairs & Both & Controls & Bad & Sets & Added \\", r"\midrule"]
    for name in ("screen","wide"):
        t = report[name]
        lines.append(line(f"{t['files']:,}",*[t[k] for k in ("pairs","scored","control","bad","proofs","extra")]))
    return "\n".join(lines+[r"\bottomrule",r"\end{tabular}"])+"\n"
