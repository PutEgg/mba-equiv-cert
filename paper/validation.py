"""Audit whole control-flow queries and the final prospective evaluation."""
from collections import Counter
import gzip
import json
from statistics import median

import field
from holdout import AD, E, EXP, POST, check, digest, is_key, join, rows

F = field.F
G = EXP/"holdout-G"
H = EXP/"holdout-H"
AUX = G/"followup"
PATHS = EXP/"paths"
ORIG = "075dffb09f73edf7c970196f5423fe933bea86a829cc0a72e252c2c0d64c3df3"
DIGEST = "6e1174752425b8cbdf10753072a5f6c82d900d64ba3ac4b217e6c0ee6f3bd5d3"
REUSE = "d3f5d924b8176c25019e5c42ebdd660d3965f4858e5804a4bbaa0b0d3059b624"


def verify(root, expected):
    idx = root/"SHA256SUMS"
    check(digest(idx) == expected, "published digests")
    records = [line.split("  ") for line in idx.read_text("ascii").splitlines()]
    names = {filename: d for d, filename in records}
    check(len(names) == len(records) and names == {
        f.relative_to(root).as_posix(): digest(f)
        for f in root.rglob("*") if f.is_file() and f.name != "SHA256SUMS"
    }, "all indexed files")


def pins():
    verify(G, DIGEST)
    verify(G/"paths", json.loads((G/"summary.json").read_bytes())["paths"])
    verify(PATHS, ORIG)
    check(digest(EXP/"sources-G.json") == "a1afd113a6e5d888db419272e7d97ca091f501a796801a443d4df35fc9418336"
          and digest(EXP/"prior-G.csv") == "548532a257f01ffa2b364ddbeef4a1a311dcb2b72d1f34e9a1a3dc881f8f447b"
          and digest(POST/"identifiers.csv") == REUSE, "G input or identifier scan")
    old = rows(EXP/"prior-G.csv")
    with gzip.open(F/"sign/ledger.jsonl.gz") as fp:
        signs = {json.loads(line)["pair"] for line in fp}
    earlier = {x["pair"] for x in rows(PATHS/"ledger.csv")}
    check(len(old) == len(signs)+len(earlier) and {("sign", x) for x in signs}
          | {("paths", x) for x in earlier} == {(x["stratum"], x["pair"]) for x in old},
          "prospective exclusions")
    return earlier


def path_sample(folder, earlier):
    records = rows(folder/"units.csv")
    sources = dict(A=AD/"A", B=AD/"B", C=AD/"C", D=AD/"D", E=E, F=F) if folder == PATHS else {folder.parent.name[-1]: folder.parent}
    keys = {(w, t["project"], t["unit"]): t["sha256"] for w, d in sources.items()
            for t in rows(d/"units.csv") if t["unit"].endswith(".c")}
    data = {}
    total = Counter()
    for x in records:
        loc = x["wave"], x["project"], x["unit"]
        check(loc not in data and keys[loc] == x["sha256"], "unit join")
        c = Counter({k: int(v) for k, v in x.items() if k not in ("wave", "project", "unit", "sha256")})
        check(c["units"] == c["compiled"]+c["failed"] == 1 and min(c.values()) >= 0 and
              c["candidate"] == c["eligible"]+sum(n for k,n in c.items() if k.startswith("source_")),
              "path coverage")
        for track in ("direct", "passes"):
            check(c["eligible"] == sum(n for k,n in c.items() if k.startswith(track+"_")), "target losses")
        data[loc] = c
        total.update(c)
    check(data.keys() == keys.keys(), "complete file population")
    items = rows(folder/"ledger.csv")
    counts, seen, pool = Counter(), set(), {}
    for r in sorted(items, key=lambda t: (t["track"] == "passes", t["id"])):
        track, uid, key = r["track"], r["id"], r["pair"]
        loc = r["wave"], r["project"], r["unit"]
        check(data[loc]["compiled"] and track in ("direct", "passes") and
              all(is_key(r[k]) for k in ("id", "pair", "src", "tgt", "module", "graph"))
              and int(r["dynamic"]) > 0 and 1 <= int(r["inputs"]) <= 12
              and 1 <= int(r["blocks"]) <= 32 and 1 <= int(r["target_blocks"]) <= 32
              and max(int(r["left_query"]), int(r["right_query"])) <= 256, "path source")
        counts[loc, track] += 1
        expect = "prior" if key in earlier else "duplicate" if key in seen else "keep"
        seen.add(key)
        check(expect == r["decision"], "path inclusion")
        if expect == "keep":
            pool[uid] = r
    for loc, cs in data.items():
        for track in ("direct", "passes"):
            check(counts[loc,track] == cs[track+"_changed"], "path accounting")
    summary = json.loads((folder/"summary.json").read_bytes())
    check(summary["selected"] == len(pool) and len(items) == len({r["id"] for r in items}) ==
          summary["count"] and summary["units"] == len(keys) and is_key(summary["inputs"]) and
          is_key(summary["terms"]), "path selection")
    total.update(r["decision"] for r in items)
    return dict(total), pool


def bridge(rows0, missing):
    check({r["id"] for r in rows0} == set(missing) and len(rows0) == len(missing), "second pass")
    accepted = set()
    for r in rows0:
        if r["method"] == "rejected":
            check(is_key(r["payload"]) and min(int(r[t]) for t in ("python_us","node_us")) > 0,
                  "rejected payload")
            continue
        if r["method"] == "unknown":
            check(not r["payload"], "unknown proof")
            continue
        check(r["method"] in ("normal", "cut", "order", "low") and is_key(r["payload"])
              and min(int(r[k]) for k in ("size", "python_us", "node_us")) > 0 and
              (int(r["cuts"]) > 0) == (r["method"] == "cut"), "two consumers")
        accepted.add(r["id"])
    return accepted


def path_results(folder, prior):
    units, pool = path_sample(folder, prior)
    lean, dual, smt, tv = [join(folder/(k+".csv"), pool) for k in ("lean", "full", "solver", "alive")]
    mult = {k for k, x in pool.items() if int(x["blocks"]) > 1}
    direct = {k for k, x in pool.items() if x["track"] == "direct"}
    first, typed = set(), set()
    for k, x in pool.items():
        t = tv[k]
        check(t["status"] == "proved" and t["src"] == x["src"] and t["tgt"] == x["tgt"],
              "unmodified modules")
        q = smt[k]
        check(q["status"] == q["live"] == "1" and q["unsafe"] == q["unequal"] == "0", "smt comparison")
        a, b = dual[k], lean[k]
        check(b["attempt"] == "1" and is_key(b["sha256"]) and b["flags"] == "0", "typed query")
        if b["ok"] == "1":
            typed.add(k)
        if a["status"] == "1":
            check(a["python"] == a["js"] == "1" and is_key(a["proof"]), "diagram replay")
            first.add(k)
        else:
            check((a["status"], a["reason"]) in {("0", "limit"), ("2", "timeout")}, "unclosed path")
    recs = rows(folder/"bridge.csv")
    extra = [r for r in recs if r["group"] == "paths"]
    done = first | bridge(extra, pool.keys()-first)
    info = dict(units=units, n=len(pool), multi=len(mult), direct=len(direct), ordinary_multi=len(mult&direct),
                projects=len({x["project"] for x in pool.values()}), dynamic=sum(int(x["dynamic"]) for x in pool.values()),
                first=len(first), first_multi=len(mult&first), first_direct=len(direct&first),
                second=dict(Counter(r["method"] for r in extra)), combined=len(done),
                mult_closed=len(done&mult), lean=len(typed), native=sum(int(lean[k]["native"]) for k in typed),
                complete_all=len(done&typed), solver=len(smt), alive=len(tv),
                max_blocks=max(int(x["blocks"]) for x in pool.values()))
    if folder == PATHS:
        todo = {r["id"] for r in rows(F/"literal/outcomes.csv") if r["n"] == "0" and r["precision"] != "1"}
        check(bridge([r for r in recs if r["group"] == "literal"], todo) == todo, "F literals")
        fixes = join(folder/"word.csv", pool.keys()-typed)
        check(all(x["kernel"] == "1" and x["original"] == lean[k]["sha256"]
                  and is_key(x["proof"]) and is_key(x["statement"])
                  and set(x["axioms"].split()) <= {"Quot.sound", "propext", "Classical.choice"}
                  for k,x in fixes.items()), "distribution proof")
        info.update(fixed=len(fixes), literals=len(todo))
    elif folder.parent == H:
        done |= bridge(rows(H/("low-"+folder.name+".csv")), pool.keys()-first)
        check(info["combined"] == len(done), "unexpected projection hit")
        if folder.name == "paths":
            runs = rows(H/"followup/split.csv")
            original = {r["id"]:r for r in extra if r["method"] == "rejected"}
            check(set(original) == pool.keys()-done, "split scope")
            for depth in ("0", "1"):
                sub = [x for x in runs if x["split"] == depth]
                check(len(sub) == len(original) and {x["id"] for x in sub} == original.keys(),
                      "pair coverage")
                for x in sub:
                    a = original[x["id"]]
                    check(is_key(x["payload"]) and x["python_ok"] == "1" and x["node_ok"] == depth and
                          (x["payload"] == a["payload"]) == (depth == "0"), "split follow-up")
                info["nodes"+depth] = sum(int(x["nodes"]) for x in sub)
            check(len(runs) == 2*len(original), "partition keys")
            info.update(post=len(done)+len(original))
    elif folder.parent.name == "holdout-I":
        low = bridge(rows(folder.parent/"low.csv"), pool.keys()-first)
        info.update(scored=len(done|low))
    else:
        info.update(post=len(done | bridge(rows(AUX/"low.csv"), pool.keys()-done)))
    return info, pool

def outcome(pool, retained, folder=G):
    tr, cmp, classified, obs = [join(folder/(name+".csv"), pool)
                                 for name in ("trace", "defined", "counts", "observation")]
    sizes, missing = [], set()
    info, restricted = Counter(), Counter()
    for uid in pool:
        t, v, c, r = tr[uid], cmp[uid], classified[uid], obs[uid]
        answer = v["status"]
        check(answer == v["claim"] == c["direct"] == c["assisted"] and
              answer in ("equal", "difference", "loss") and is_key(v["lean"]) and
              (answer == "equal" or v["native"] == "0"), "verified comparison")
        info[answer] += 1
        info.update(n=1, comparison_native=int(v["native"]))
        if uid in retained:
            restricted[answer] += 1
        check(t["group"] == v["group"] == c["group"] == "control" and
              is_key(t["payload"]) and is_key(t["lean"]), "G trace")
        if t["status"] != "verified":
            check(t["status"] == "unproved" and r["method"] == "missing" and
                  c["count"] == "unknown" and answer == "equal" and not r["payload"], "missing trace")
            missing.add(uid)
            info.update(rejected_k=int(t["k"]), rejected_size=int(t["log_card"]))
            continue
        k, b = int(t["k"]), int(t["rank"])
        w, bad = int(r["w"]), int(answer != "equal")
        a, n = int(r["hits"]), int(r["new"])
        check(0 < b <= k and r["k"] == t["k"] and 1 <= w <= 64 and t["log_card"] == r["log_card"]
              and c["count"] == "varying" and t["first"] == "1" and r["verified_by"] == "triangular"
              and r["payload"] == t["payload"] and int(r["after"]) == int(r["log_card"])+bad*w
              and n == k+bad and 0 <= a <= k, "increment")
        if bad:
            check(r["method"] in ("solver", "neighbor") and is_key(r["proof"]) and
                  a+int(r["witness"]) > 0, "extra observation")
        else:
            check(r["method"] == "zero" and a == 0 and not r["proof"], "zero observation")
        sizes.append(k)
        info.update(verified=1, native=int(t["native"]), deficient=int(b < k), exposed=int(a > 0),
                    needed=int(int(t["added"]) > 0), more=int(t["added"]), augmented=bad, before=k, after=n,
                    extra_exposes=int(r["witness"]), witnessed_twice=int(a > 0 and int(r["witness"])),
                    whole=int(pool[uid]["kind"] == "whole"))
        if uid in retained:
            restricted.update(verified=1, exposed=int(a > 0), augmented=bad)
    if folder == H:
        check(not missing, "unverified H basis")
        amended = {}
    else:
        amended = join(AUX/"expanded.csv", missing)
    for uid, r in amended.items():
        check(r["status"] == "verified" and all(is_key(r[k]) for k in ("lean", "payload"))
              and r["payload"] != tr[uid]["payload"] and
              int(r["log_card"]) > int(tr[uid]["log_card"]), "G follow-up")
        info.update(repaired=int(r["k"]), repaired_rank=int(r["rank"]), repaired_size=int(r["log_card"]))
        tr[uid] = r
    return dict(info, min=min(sizes), max=max(sizes), median=median(sizes), restricted=dict(restricted)), tr


def incremental(wave, pool, tr, retained):
    base = {"F":F, "G":G, "H":H}[wave]
    items = join(H/"word.csv" if wave=="H" else AUX/("word-"+wave+".csv"), pool)
    site = join(base/"followup/site.csv", pool)
    obs = join((field.AFTER if wave == "F" else base)/"observation.csv", pool)
    comparison = {r["id"]: r for r in rows(base/"defined.csv")}
    count, reduced, positive = Counter(), Counter(), []
    for k in pool:
        a, b, t = items[k], site[k], tr[k]
        w, n, h, after = (int(a[col]) for col in ("w", "n", "first", "final"))
        new = int(h < after)
        check(a["status"] == "verified" and is_key(a["proof"]) and is_key(a["lean"])
              and a["payload"] == b["payload"] == t["payload"] and a["k"] == t["k"]
              and a["log_card"] == t["log_card"] and 1 <= n <= w <= 64 and
              0 <= h <= after < w and int(a["new"]) == int(a["k"])+new and
              (int(a["changes"]) > 0) == bool(new), "word increment")
        label = b["method"]
        active = label == "diverge"
        bad = comparison[k]["status"] != "equal"
        hits = int(b["return_hits"])+int(b["lost"])
        check(label in ("nonnegative", "coupled", "diverge") and (active or not bad and after == 0)
              and hits == int(obs[k]["hits"]) and 0 <= hits <= int(b["site_hits"]) <= int(a["k"])
              and is_key(b["proof"]), "local versus observed")
        if after:
            positive.append(after)
        count[label] += 1
        count.update(n=1, before=int(a["k"]), after=int(a["new"]), native=int(a["native"]),
                     hidden=int(active and not bad), hits=int(int(b["site_hits"]) > 0),
                     measured=int(h > 0), added=new, redundant=int(active and not new),
                     repeated=int(int(a["changes"]) > 1), full=int(after == w),
                     query_us=int(a["us"]), lean_us=int(a["replay_us"]),
                     sparse=int(a["terms"] == "2"))
        if k in retained:
            reduced.update(n=1, active=int(active), added=new, failed=int(bad), exposed=int(hits > 0))
    return dict(count, min=min(positive), max=max(positive), restricted=dict(reduced))


def compute():
    prior = pins()
    units = field.universe(G, "G", "ABCDEF", 29)
    controls, selection = field.select(G, sign_only=True)
    check(units["contexts"] == selection["sign"]["candidates"], "G candidate denominator")
    dev = path_results(PATHS, set())[0]
    blind, cases = path_results(G/"paths", prior)
    f, _ = field.select()
    g = controls["sign"]
    tests = dict(F=f, G=dict(sign=g, paths=cases))
    all_keys = {k for groups in tests.values() for group in groups.values() for k in group}
    identifiers = join(POST/"identifiers.csv", all_keys)
    kept, count = {}, {}
    for wave, groups in tests.items():
        for group, pool in groups.items():
            for uid in pool:
                a = identifiers[uid]
                check(a["group"] == group and a["wave"] == wave and
                      all(int(a[c]) >= 0 and (c < wave or a[c] == "0") for c in "ABCDEF"), "symbol coverage")
            left = {uid for uid in pool if all(identifiers[uid][c] == "0" for c in "ABCDEF")}
            count[wave+"_"+group] = len(left)
            if group == "sign":
                kept[wave] = left
    score, trace_g = outcome(g, kept["G"])
    trace_f = {r["id"]: r for r in rows(F/"trace.csv") if r["group"] == "control"}
    shapes = {v["shape"] for v in f["sign"].values()}
    repeated = [t for t in g.values() if t["shape"] in shapes]
    return dict(development=dev, blind=blind, units=units, selection=selection["sign"], symbols=count,
                repeated_templates=len(repeated), score=score,
                wordF=incremental("F", f["sign"], trace_f, kept["F"]),
                wordG=incremental("G", g, trace_g, kept["G"]))


def tables(g, f, h):
    g = dict(g, suite=h["main"], wordH=h["word"])
    path = [r"""\begin{tabular}{@{}lrrrrrrrr@{}}
\toprule
Corpus & Files & Built & Seen & Eligible & Paired & Unique & Multi & Driver \\
\midrule"""]
    for tag,title in (("development","I--VI, reused"), ("blind","VII, new"), ("suite","Suite")):
        a = g[tag]
        u = a["units"]
        path.append(" & ".join(map(str, [title, u["units"], u["compiled"], u["candidate"],
                         u["eligible"], u["passes_changed"]+u.get("direct_changed",0),
                         a["n"],a["multi"],a["direct"]]))+r" \\")
    path.append(r"""\midrule
Corpus & First & Both & Lean & Native & Z3 & Alive2 & All & Later \\
\midrule""")
    for tag,title in (("development","I--VI, reused"), ("blind","VII, new"), ("suite","Suite")):
        a = g[tag]
        path.append(" & ".join(map(str, [title,a["first"],a["combined"],a["lean"],a["native"],
                                         a["solver"],a["alive"],a["complete_all"],a.get("post",a["n"])]))+r" \\")
    path.append("\\bottomrule\n\\end{tabular}\n")

    obs = [r"""\begin{tabular}{@{}lrrrrrrrr@{}}
\toprule
Failure bit & Base & Equal & Value & Loss & Seen & Added & Old $k$ & New $k$\\
\midrule"""]
    a = f["observation"]
    tr = f["traces"]["control"]
    obs.append(" & ".join(map(str, ["VI, later",tr["n"],tr["answers"]["equal"],
                      tr["answers"]["difference"],0,a["exposed"],a["added"],a["before"],a["after"]]))+r" \\")
    for title,b in [("VII, frozen",g["score"]), ("Suite, frozen",h["score"])]:
        obs.append(" & ".join(map(str, [title,b["verified"],b["equal"]-(b["n"]-b["verified"]),
                      b["difference"],b["loss"],b["exposed"],b["augmented"],b["before"],b["after"]]))+r" \\")
    obs.append(r"""\midrule
Shift word & Base & Local & Seen & Hidden & Affine & Added & Old $k$ & New $k$\\
\midrule""")
    for tag,title in (("wordF","VI, later"),("wordG","VII, later"),("wordH","Suite, frozen")):
        r = g[tag]
        obs.append(" & ".join(map(str,[title,r["n"],r["diverge"],r["hits"],r["hidden"],
                                       r["redundant"],r["added"],r["before"],r["after"]]))+r" \\")
    obs.append("\\bottomrule\n\\end{tabular}\n")
    return {"tables/paths.tex":"\n".join(path), "tables/observed.tex":"\n".join(obs)}
