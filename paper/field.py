"""Recompute the sixth evaluation from its public numerical ledgers."""
from collections import Counter, defaultdict
import gzip
from hashlib import sha256
import json
from statistics import median

from holdout import (AD, ARMS, E, EXP, POST, check, digest, exclusions, is_key, join,
                     literal, rows, typed)

F = EXP/"holdout-F"
AFTER = F/"followup"
PILOT = "4e1d069e7be313a633feb89543cfd42ec21d77a959786e91008e5153ce8d1bb6"
DIGEST = "5fb92564930e0dc782e3c060431f8039c03652ebc202981425994097ed8d47f0"


def census():
    check(digest(F/"SHA256SUMS") == DIGEST and digest(EXP/"prior-F.csv") == PILOT, "F ledgers")
    expected = {}
    for line in (F/"SHA256SUMS").read_text("ascii").splitlines():
        d, name = line.split("  ")
        check(name not in expected, "duplicate digest")
        expected[name] = d
    check({p.relative_to(F).as_posix(): digest(p) for p in F.rglob("*")
           if p.is_file() and p.name != "SHA256SUMS"} == expected, "F digest")

    return universe(F, "F", "ABCDE", 27)


def universe(root, wave, earlier, n):
    def manifest(s):
        return json.loads((EXP/("sources-"+s+".json")).read_bytes())

    old = {r["repo"].lower() for s in ("pilot", *earlier) for r in manifest(s)}
    new = manifest(wave)
    repos = {r["repo"].lower() for r in new}
    check(len(new) == len(repos) == n and repos.isdisjoint(old), wave+" repository names")
    hashes = rows(root/"archives.csv")
    ids = {r["id"]: r["rev"] for r in new}
    check({x["project"]: x["rev"] for x in hashes} == ids and len(hashes) == len(ids) and
          all(is_key(t["sha256"]) for t in hashes), wave+" source archives")
    files = rows(root/"units.csv")
    check({t["project"] for t in files} == ids.keys() and not rows(root/"missing.csv") and
          len({(t["project"], t["unit"]) for t in files}) == len(files), wave+" unit universe")
    totals = Counter()
    for t in files:
        u = Counter({k: int(v) for k, v in t.items() if k not in ("project", "unit", "sha256")})
        check(is_key(t["sha256"]) and min(u.values()) >= 0 and
              u["early"]+u["early_failed"] == u["ordinary"]+u["ordinary_failed"] == u["units"] == 1 and
              u["early"] == u["ordinary"], wave+" unit coverage")
        check(u["definitions"] == sum(v for k, v in u.items() if k.startswith(("source_", "excluded_")))
              and u["contexts"] == u["dynamic_complete"]+u["roots"]-u["context_size"]-u["context_arity"],
              wave+" source and optimized definitions")
        admitted = sum(v for k, v in u.items() if k.startswith("source_"))
        for label in ("direct", "passes"):
            check(u[label+"_pairs"] == admitted == sum(v for k, v in u.items()
                  if k.startswith((label+"_changed_", label+"_skip_"))), wave+" optimization accounting")
        totals.update(u)
    return {**totals, "projects": len(repos),
            "compiled_projects": len({t["project"] for t in files if int(t["early"])})}


def select(folder_root=None, *, sign_only=False, external=False):
    folder_root = F if folder_root is None else folder_root
    prior = exclusions()
    for tag in prior:
        with gzip.open(E/tag/"ledger.jsonl.gz") as f:
            prior[tag].update(json.loads(t)["pair"] for t in f)
    for r in rows(EXP/"prior-F.csv"):
        prior[r["stratum"]].add(r["pair"])
    if sign_only:
        prior = {"sign": prior["sign"] | {r["pair"] for r in rows(EXP/"prior-G.csv")
                                          if r["stratum"] == "sign"}}
    if external:
        prior["sign"].update(r["pair"] for r in rows(EXP/"prior-H.csv") if r["stratum"] == "sign")
    summary = json.loads((folder_root/"summary.json").read_bytes())
    units = {(x["project"], x["unit"]) for x in rows(folder_root/"units.csv") if x["ordinary"] == "1"}

    def order(x):
        b = json.dumps(["mba-ordinary-function-v1", x["pair"]], separators=(",", ":")).encode()
        return (x["track"] == "passes", x["kind"] == "slice", x.get("dependencies", 0) < 2,
                sha256(b).hexdigest(), x["id"])

    result, pools = {}, {}
    for name, old in prior.items():
        folder = folder_root/name
        b = gzip.decompress((folder/"ledger.jsonl.gz").read_bytes())
        check(sha256(b).hexdigest() == summary[name]["ledger"], "unpacked ledger")
        data = [json.loads(line) for line in b.splitlines()]
        check(len({t["id"] for t in data}) == len(data) == summary[name]["candidates"], "identifiers")
        seen, used = set(), Counter()
        for t in sorted(data, key=order):
            key, project = t["pair"], t["project"]
            check(is_key(key) and is_key(t["id"]) and (project, t["unit"]) in units, "case origin")
            check((t["track"] == "optimized" and t["kind"] in ("whole", "slice")) if name == "sign"
                  else (t["track"] in ("direct", "passes") and t["kind"] == "whole"), "body type")
            label = ("prior" if key in old else "duplicate" if key in seen else
                     "cap" if name == "sign" and (used.total() >= 96 or (not external and used[project] >= 12)) else "keep")
            seen.add(key)
            if label == "keep":
                used[project] += 1
            check(t["decision"] == label, "selection")
        kept = [t for t in data if t["decision"] == "keep"]
        check(len(kept) == summary[name]["selected"] and rows(folder/"cases.csv") ==
              [{k: str(v) for k, v in t.items()} for t in kept], "selected projection")
        pool = {t["id"]: t for t in kept}
        shapes = join(folder/"shapes.csv", pool)
        for key, t in pool.items():
            t["shape"] = shapes[key]["shape"]
            check(is_key(t["shape"]), "F template hash")
        stats = Counter(t["decision"] for t in data)
        stats.update(t["track"] for t in kept)
        stats.update(t["kind"] for t in kept)
        family = Counter(t["shape"] for t in kept)
        stats.update(candidates=len(data), projects=len(used), largest_project=max(used.values()),
                     templates=len(family), largest=max(family.values()),
                     units=len({(t["project"], t["unit"]) for t in kept}),
                     functions=len({(t["project"], t["file"], t["function"]) for t in kept}),
                     multi=sum(t.get("dependencies", 0) >= 2 for t in kept),
                     distinct_counts=sum(t.get("coordinates", 0) >= 2 for t in kept),
                     mixed=sum(t["mixed"] for t in kept))
        pools[name], result[name] = pool, dict(stats)
    return pools, result


def strict(label, pool):
    dual = join(F/label/"full.csv", pool)
    smt = join(F/label/"solver.csv", pool)
    totals = dict(diagram=Counter(), solver=Counter(), reasons=Counter())
    for uid, x in dual.items():
        y = smt[uid]
        a, b = int(x["status"]), int(y["status"])
        check(a in (-1, 0, 1, 2) and b in (-1, 0, 1) and {a, b} != {1, -1}, "inconsistent verdicts")
        if a in (-1, 1):
            check(x["python"] == x["js"] == "1" and is_key(x["proof"]), "full-domain replay")
        else:
            totals["reasons"][x["reason"]] += 1
        for k, r in (("diagram", a), ("solver", b)):
            totals[k][{1: "equal", -1: "difference"}.get(r, "unresolved")] += 1
    return {k: dict(r) for k, r in totals.items()}


def trace_group(name, pool, tr, comp, diff, diagrams, recovered):
    result = Counter()
    accepted, counts, flags = set(), [], []
    props = Counter()
    for uid in pool:
        tl, c, u = tr[uid], comp[uid], diff[uid]
        check(tl["group"] == c["group"] == u["group"] == name, "trace population")
        n, rank, size = (int(tl[k]) for k in ("k", "rank", "log_card"))
        check(0 < rank <= n and size > 0 and is_key(tl["payload"]) and is_key(tl["lean"])
              and int(tl["replay_us"]) > 0 and tl["status"] in ("unproved", "verified"), "trace result")
        if tl["status"] == "verified":
            check(u["count"] in ("varying", "zero", "constant") and
                  (u["count"] == "varying") == (tl["first"] == "1"), "trace count")
            accepted.add(uid)
            result.update(verified=1, native=int(tl["native"]), deficient=int(rank < n),
                          total=n, varying=int(tl["first"]), zero=int(u["count"] == "zero"),
                          inconclusive=int(tl["inconclusive"]), equations=int(tl["equations"]),
                          newpoints=int(tl["added"]), needed=int(int(tl["added"]) > 0))
            counts.append(n)
        else:
            check(u["count"] == "unknown" and uid in recovered and
                  recovered[uid]["payload"] == tl["payload"] and recovered[uid]["original"] == tl["lean"],
                  "changed follow-up points or obligation")
            result.update(recovered=1, later_varying=int(tl["first"]), later_deficient=int(rank < n))
        check(u["direct"] == c["status"] and is_key(c["lean"]), "declared comparison")
        if name in ("control", "optimization"):
            check(c["status"] == c["claim"] == u["assisted"] and c["status"] in ("equal", "difference")
                  and (c["status"] != "difference" or c["native"] == "0"), "defined answers")
            flags.append(int(pool[uid]["flags"]))
        props[c["status"]] += 1
        result["comparison_native"] += int(c["native"])
        both = 0
        for method in ("diagram", "affine"):
            r = diagrams.get((uid, method))
            if r is None:
                check(name == "pilot" and not diagrams, "missing standalone run")
                continue
            check(int(r["us"]) > 0 and r["group"] == ("control" if name == "pilot" else name),
                  "standalone group")
            status = r["status"]
            check(status in ("accepted", "timeout", "miss", "budget", "replay", "replaytime"),
                  "standalone result")
            if status != "accepted":
                result[method+"_"+status] += 1
                continue
            check(all(tl[k] == r[k] for k in ("k", "rank", "log_card")) and
                  n <= int(r["d"]) and size <= int(r["bound"]) and size <= n*int(r["w"])
                  and is_key(r["payload"]) and min(int(r[k]) for k in ("python_us", "node_us", "size")) > 0,
                  "standalone disagreement")
            if method == "affine":
                check(size == int(r["bound"]), "affine size")
            else:
                check(1 <= int(r["live"]) <= 2**int(r["split"]) and int(r["local"]) >= n, "diagram")
                result.update(local=int(r["local"]), combined=n)
            both += 1
            result[method] += 1
        result.update(overlap=int(both == 2), standalone=int(both > 0),
                      both_routes=int(both > 0 and uid in accepted))
    check(result["verified"]+result["recovered"] == len(pool), "minimum completeness")
    return dict(result, n=len(pool), answers=dict(props), min=min(counts, default=0),
                max=max(counts, default=0), median=median(counts) if counts else 0,
                flag_pairs=sum(x > 0 for x in flags), flags=sum(flags))


def traces(pools, recovered):
    out = {}
    for dev in (True, False):
        root = F/"development" if dev else F
        if dev:
            d = {r["id"]: r for r in rows(AD/"runtime"/"D"/"ledger.csv") if r["decision"] == "keep"}
            e = {r["id"]: r for r in rows(E/"runtime"/"cases.csv")}
            groups = dict(D=d, E=e)
        else:
            groups = dict(control=pools["sign"], optimization=pools["runtime"])
        all_keys = set.union(*(set(g) for g in groups.values()))
        tr, comp, diff = [join(root/(k+".csv"), all_keys) for k in ("trace", "defined", "counts")]
        data = rows((POST if dev else F)/"diagram.csv")
        diagram = {(r["id"], r["method"]): r for r in data}
        check(len(diagram) == len(data) == 2*len(all_keys), "standalone cases")
        for key, g in groups.items():
            out[key] = trace_group(key, g, tr, comp, diff, diagram, recovered)
    root = F/"development"
    data = rows(root/"pilot_diagram.csv")
    diagram = {(r["id"], r["method"]): r for r in data}
    keys = {t["id"] for t in data}
    check(len(diagram) == len(data) == 2*len(keys) == 106, "pilot count")
    trial = [join(root/("pilot_"+n+".csv"), keys) for n in ("trace", "defined", "counts")]
    out["pilot"] = trace_group("pilot", keys, *trial, diagram, {})
    return out


def assisted(pools):
    raw = {}
    for group in ("literal", "runtime"):
        for r in rows(F/group/"lean.csv"):
            if r["attempt"] == "1":
                raw[r["id"]] = r
    kernels = rows(AFTER/"word.csv")+rows(AFTER/"finite.csv")
    recovered = {}
    satisfied = set()
    for r in kernels:
        uid = r["id"]
        check(r["kernel"] == "1" and all(is_key(r[k]) for k in ("statement", "proof", "original")) and
              set(r["axioms"].split()) <= {"Classical.choice", "propext", "Quot.sound"}, "kernel check")
        if r["group"] == "trace":
            check(uid not in recovered and is_key(r["payload"]), "trace correction")
            recovered[uid] = r
        else:
            check(raw[uid]["sha256"] == r["original"] and raw[uid]["flags"] == r["flags"] and
                  uid not in satisfied and uid in pools[r["group"]], "kernel equation")
            satisfied.add(uid)
    solved = {r["id"] for r in rows(F/"literal/lean.csv") if r["ok"] == "1"}
    check((pools["literal"].keys()-solved) ==
          {r["id"] for r in kernels if r["cases"] == "65536"}, "case analysis")
    extra = rows(AFTER/"extra.csv")
    missing = {x["id"] for x in rows(F/"literal/outcomes.csv") if x["n"] == "0" and x["precision"] != "1"}
    check({x["id"] for x in extra} == missing | pools["runtime"].keys() and
          {x["id"] for x in extra} <= satisfied, "secondary results")
    for r in extra:
        if r["method"] != "unknown":
            check(is_key(r["hash"]) and all(int(r[k]) > 0 for k in ("python_us", "node_us", "nodes")),
                  "follow-up evidence")
    return recovered, dict(assisted=len(satisfied), traces=len(recovered), inputs=sum(int(r["cases"]) for r in kernels),
                           extra={r["method"]: int(r["nodes"]) for r in extra})



def alive(pools):
    keys = pools["literal"].keys() | pools["runtime"].keys()
    blocks = join(AFTER/"blocks.csv", keys)
    multi = {k for k, r in blocks.items() if int(r["raw"]) > 1}
    check(all(t["target"] == "1" for t in blocks.values()), "F target blocks")
    info = dict(multi=len(multi), max_blocks=max(int(r["raw"]) for r in blocks.values()))
    forms = rows(AFTER/"format.csv")
    results = {}
    base = join(AFTER/"clean.csv", keys)
    for mode in ("clean", "stack"):
        original = join(AFTER/(mode+".csv"), keys)
        total = dict(inputs=len({(x["src"], x["tgt"]) for x in original.values()}))
        todo = set(keys)
        for tag in ("", "180", "480"):
            data = join(AFTER/(mode+tag+".csv"), todo)
            todo = set()
            for k, r in data.items():
                check(all(is_key(r[t]) and r[t] == original[k][t] for t in ("src", "tgt")) and
                      r["tgt"] == base[k]["tgt"] and r["status"] in ("proved", "unknown", "memout", "error"),
                      "Alive2 F joins")
                if r["status"] != "proved":
                    todo.add(k)
            total["seconds"+(tag or "10")] = dict(Counter(r["status"] for r in data.values()))
        total["unmodified"] = len(keys)-len(todo)
        fixed = {r["id"]: r for r in forms if r["group"] == mode}
        check(fixed.keys() == {k for k in todo if original[k]["status"] == "error"}, "format scope")
        for k, r in fixed.items():
            check(r["method"] in ("extract", "metadata") and r["status"] == "proved" and
                  is_key(r["src"]) and is_key(r["tgt"]) and
                  (r["src"] == original[k]["src"]) == (r["method"] == "extract") and
                  (r["tgt"] == original[k]["tgt"]) == (r["method"] == "metadata"), "format proof")
        pending = todo-fixed.keys()
        results[mode] = pending
        total.update(post=len(keys)-len(pending), multiple=len(multi-pending), adjusted=len(fixed),
                     runtime=len(pools["runtime"].keys()-pending),
                     direct=sum(t["track"] == "direct" and k not in pending for k, t in pools["literal"].items()))
        info[mode] = total
    info.update(unresolved_both=len(set.intersection(*results.values())))
    return info


def observation(pools):
    keys = set(pools["sign"])
    primary = {r["id"]: r for r in rows(F/"trace.csv")}
    answers = {r["id"]: r for r in rows(F/"defined.csv")}
    counts = {r["id"]: r for r in rows(F/"counts.csv")}
    places = join(AFTER/"site.csv", keys)
    expanded = join(AFTER/"observation.csv", keys)
    info = Counter()
    affine = {r["id"] for r in rows(F/"diagram.csv")
              if r["method"] == "affine" and r["status"] == "accepted"}
    for uid in keys:
        t, v, r = primary[uid], places[uid], expanded[uid]
        valid = answers[uid]["status"] == "equal"
        k, n, w = int(t["k"]), int(r["new"]), int(r["w"])
        check(r["k"] == t["k"] and r["log_card"] == t["log_card"] and
              v["payload"] == r["payload"] == t["payload"] and is_key(v["proof"]) and
              int(v["lost"]) == 0 and 0 <= int(v["return_hits"]) == int(r["hits"]) <= int(v["site_hits"]) <= k,
              "observations on identical points")
        if r["verified_by"] == "affine":
            check(t["status"] != "verified" and uid in affine, "secondary source proof")
        else:
            check(t["status"] == "verified" and r["verified_by"] == "triangular", "source proof")
        method = v["method"]
        check(method in ("nonnegative", "coupled", "diverge") and
              (method != "coupled" or counts[uid]["count"] == "zero") and
              (method == "diverge" or valid and v["site_hits"] == "0"), "local shift condition")
        check(1 <= w <= 64 and int(r["after"]) == int(r["log_card"])+w*int(not valid)
              and n == k+int(not valid), "product log size")
        if valid:
            check(r["method"] == "zero" and r["hits"] == "0" and not r["proof"], "constant observation")
        else:
            check(r["method"] in ("solver", "neighbor") and is_key(r["proof"]) and
                  int(r["hits"])+int(r["witness"]) > 0, "extended set")
        info[method] += 1
        info.update(before=k, after=n, native_site=int(v["native"]), added=int(not valid),
                    local_hits=int(int(v["site_hits"]) > 0),
                    exposed=int(int(r["hits"]) > 0), hidden=int(not valid and r["hits"] == "0"),
                    suppressed=int(valid and method == "diverge"),
                    extra_exposes=int(r["witness"]), retained=int(int(r["hits"]) > 0 and r["witness"] == "0"))
    return dict(info)


def compute():
    units = census()
    pools, selection = select()
    check(units["whole_changed"] == selection["literal"]["candidates"] and
          units["passes_changed_runtime"] == selection["runtime"]["candidates"] and
          units["contexts"] == selection["sign"]["candidates"], "F denominator")
    solved, follow = assisted(pools)
    return dict(units=units, selection=selection, literal=literal(pools["literal"], F),
                sign=strict("sign", pools["sign"]), runtime=strict("runtime", pools["runtime"]),
                lean=typed("runtime", pools["runtime"], F), traces=traces(pools, solved),
                alive=alive(pools), follow=follow, observation=observation(pools))


def tables(info):
    g = info["literal"]["subsets"]
    out = [r"""\begin{tabular}{@{}lrrrrrrr@{}}
\toprule
& \multicolumn{2}{c}{Joint by target} & \multicolumn{2}{c}{Both targets}
& \multicolumn{3}{c}{Subsets and controls} \\
\cmidrule(lr){2-3}\cmidrule(lr){4-5}\cmidrule(lr){6-8}
Method & Driver & Passes & Value & Joint & Shift & Flags & Mutants \\"""]
    for m in (None, *ARMS):
        vals = [ARMS.get(m, "Total")]
        for name, k in [("direct", "joint"), ("passes", "joint"), ("all", "value"),
                        ("all", "joint"), ("lshr", "joint"), ("all", "flags"), ("all", "refuted")]:
            other = {"flags": "flags", "refuted": "controls"}.get(k, "n")
            vals.append(g[name][m][k] if m else g[name][other])
        out.append(" & ".join(map(str, vals))+r" \\")
        if m in (None, "precision"):
            out.append(r"\midrule")
    out.append("\\bottomrule\n\\end{tabular}\n")
    methods = [r"""\begin{tabular}{@{}lrrrrrrrr@{}}
\toprule
Source traces & $n$ & Affine & BDD & Both & Either & Tri. & Native & $r<k$ \\
\midrule"""]
    for name, label in [("D", "IV slices"), ("E", "V functions"), ("control", "VI controls"),
                        ("optimization", "VI function")]:
        r = info["traces"][name]
        v = [r.get(k, 0) for k in ("n", "affine", "diagram", "overlap", "standalone", "verified",
                                    "native", "deficient")]
        methods.append(" & ".join(map(str, [label, *v]))+r" \\")
    methods.append("\\bottomrule\n\\end{tabular}\n")
    return {"tables/unforced.tex": "\n".join(out), "tables/traces.tex": "\n".join(methods)}
