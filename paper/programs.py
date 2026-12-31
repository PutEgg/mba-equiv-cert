#!/usr/bin/env python3
"""Recompute the program-study tables from published ledgers and outcome rows."""
from argparse import ArgumentParser
from collections import Counter, defaultdict
import csv
import gzip
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path
from statistics import median

import holdout
import field
import validation
import external
import replays
import bounds
import confirmation
import after
import traces
import locked
import stage
import milestone
import twoflags
import driver_results

HERE = Path(__file__).resolve().parent
STUDY = HERE.parent/"experiments"/"programs"
BASE = STUDY/"results"
WAVES = ("A", "B", "C", "D")
DRIVER = WAVES[:3]
ORDER = ("pilot", "A", "recovery", "B", "recovery-B", "C", "D", "recovery-D")
PRIMARY = dict(A="shift", B="extended", C="precision", D="precision")
NAMES = dict(frozen="Original six rules", cover="Cover only", plain="Decision table only",
             shift="Shift (I)", extended="Window (II)", precision="Projection (III)",
             native="Bitwright", bitwuzla="Bitwuzla", z3="Z3", cvc5="cvc5")
NEW = ("shift", "cover", "plain", "extended", "precision")


def check(ok, cause):
    if not ok:
        raise ValueError(cause)


def read(file):
    with file.open(encoding="ascii", newline="") as fp:
        return list(csv.DictReader(fp))


def verify_index():
    index = BASE/"SHA256SUMS"
    expected = {}
    for line in index.read_text("ascii").splitlines():
        d, k = line.split("  ")
        check(k not in expected, "duplicate digest")
        expected[k] = d
    files = {p.relative_to(BASE).as_posix(): sha256(p.read_bytes()).hexdigest()
             for p in BASE.rglob("*") if p.is_file() and p != index}
    check(files == expected, "program measurement digests")


def shifted(r):
    return r["left_lshr"]+r["right_lshr"] > 0


def rank(r):
    key = json.dumps(["words-llvm18-2026-v1", r["pair"]], separators=(",", ":")).encode()
    return r["kind"] == "slice", sha256(key).hexdigest(), r["id"]


def selection(folder, prior):
    meta = json.loads((folder/"summary.json").read_text())
    raw = gzip.decompress((folder/"ledger.jsonl.gz").read_bytes())
    check(sha256(raw).hexdigest() == meta["ledger"], "selection ledger")
    candidates = list(map(json.loads, raw.splitlines()))
    check(len({r["id"] for r in candidates}) == len(candidates) == meta["candidates"], "candidate IDs")
    check(meta["primary"] == PRIMARY.get(folder.name, "") and meta["label"] == folder.name, "protocol")
    groups, seen = Counter(), set()
    for x in sorted(candidates, key=rank):
        key, bucket = x["pair"], (x["project"], shifted(x))
        if key in prior:
            verdict = "prior"
        elif key in seen:
            verdict = "duplicate"
        elif x["kind"] == "slice" and groups[bucket] == 128:
            verdict = "cap"
        else:
            verdict = "keep"
            groups[bucket] += int(x["kind"] == "slice")
        check(verdict == x["decision"], (folder.name, x["id"], verdict))
        seen.add(key)
    prior.update(seen)
    kept = [r for r in candidates if r["decision"] == "keep"]
    check(len(kept) == meta["kept"] and read(folder/"cases.csv") ==
          [{k: str(v) for k, v in r.items()} for r in kept], "kept row projection")
    stats = Counter()
    units = read(folder/"units.csv")
    check(len(units) == len({(r["project"], r["unit"]) for r in units}), "duplicate unit")
    for r in units:
        stats.update({k: int(z) for k, z in r.items() if k not in ("project", "unit", "sha256")})
    check(stats["units"] == len(units) == stats["compiled"]+stats["compile_failed"], "unit census")
    check(stats["whole_changed"]+stats["slice_changed"] == len(candidates), "candidate census")
    check(stats["emitted"] == stats["nonproject"]+stats["functions"], "provenance partition")
    for kind in ("whole", "slice"):
        check(stats[kind+"_changed"] == sum(r["kind"] == kind for r in candidates), "stratum")
        excluded = sum(v for k, v in stats.items() if k.startswith(kind+"_excluded_"))
        check(stats[kind+"_source"] == excluded+sum(stats[kind+t] for t in
              ("_changed", "_collapsed", "_unchanged", "_optimizer_failure")), "admission")
    if folder.name == "pilot" or folder.name in PRIMARY:
        specs = json.loads((STUDY/("sources-"+folder.name+".json")).read_text())
        projects = {r["id"]: r["rev"] for r in specs}
        check(projects == {r["project"]: r["rev"] for r in read(folder/"archives.csv")}, "project pins")
    else:
        projects = {r["project"]: "" for r in units}
    stat = dict(stages=dict(stats), decisions=dict(Counter(r["decision"] for r in candidates)),
                candidates=len(candidates), missing=len(read(folder/"missing.csv")),
                projects=len(projects), yielding=len({r["project"] for r in kept}),
                kept=len(kept), inputs=meta["inputs"], queries=meta.get("queries", 0))
    return kept, stat, projects, units, candidates


def audit_lean(folder, byid):
    rows = read(folder/"lean.csv")
    eligible = {i for i, r in byid.items() if r["kind"] == "whole"}
    report = dict(bodies=len(eligible), flags=sum(byid[i]["flags"] for i in eligible), successes=[],
                  native=0, ordinary=0)
    missing = set(eligible)
    for i in (1, 2, 3):
        batch = [r for r in rows if int(r["attempt"]) == i]
        if not batch:
            break
        check({r["id"] for r in batch} == missing and len(batch) == len(missing), "typed cases")
        for r in batch:
            check(int(r["flags"]) == byid[r["id"]]["flags"] and r["ok"] in ("0", "1")
                  and r["native"] in ("0", "1") and len(r["sha256"]) == 64, "typed metadata")
            if r["ok"] == "1":
                missing.remove(r["id"])
                report["native" if r["native"] == "1" else "ordinary"] += 1
        report["successes"].append(len(batch)-len(missing))
    check(not missing and sum(report["successes"]) == len(eligible), "missing typed goals")
    report["prospective"] = sum(report["successes"][:2]) if folder.name in ("B", "C", "D") else 0
    return report


def driver(folder, tag, cases):
    rows = read(folder/(tag+".csv"))
    check({r["id"] for r in rows} == {k for k, v in cases.items() if v["kind"] == "whole"}
          and len(rows) == sum(v["kind"] == "whole" for v in cases.values()), "driver selection")
    valid = [r for r in rows if r["status"] == "admitted"]
    for r in valid:
        check((int(r["value"]) == 1 and r["flags"] == r["guards_ok"]) == (r["joint"] == "1"), "joint")
    return dict(total=len(rows), status=dict(Counter(r["status"] for r in rows)),
                changed=sum(int(r["changed"]) for r in valid), shifts=sum(int(r["lshr"])>0 for r in valid),
                same_goal=sum(int(r["original_goal"]) for r in valid), joint=sum(int(r["joint"]) for r in valid),
                values=sum(int(r["value"]) == 1 for r in valid), guards=sum(int(r["flags"]) for r in valid),
                guards_ok=sum(int(r["guards_ok"]) for r in valid))


def compute_wave(folder, prior):
    label = folder.name
    cases, report, projects, units, allrows = selection(folder, prior)
    if label == "pilot":
        return report
    byid = {r["id"]: r for r in cases}
    report["lean"] = audit_lean(folder, byid)
    if label in DRIVER:
        for tag in ("driver", "anchor"):
            report[tag] = driver(folder, tag, byid)
        keep = {r["id"]: r for r in read(folder/"anchor.csv")}
        for r in read(folder/"driver.csv"):
            if r["status"] == "admitted":
                check(r["query"] == keep[r["id"]]["query"], "driver mismatch")
        diff = read(folder/"additional.csv")
        check({r["id"] for r in diff} == {k for k, v in keep.items() if v["original_goal"] == "0"},
              "additional goals")
        for r in diff:
            check(r["flags"] == keep[r["id"]]["flags"] and len(r["sha256"]) == 64, "additional flags")
        report["extra"] = dict(goals=len(diff), proved=sum(int(z["ok"]) for z in diff),
                               native=sum(int(r["native"]) for r in diff if r["ok"] == "1"))
    all_cases = set(byid)
    raw = read(folder/"outcomes.csv")
    check(len(raw) == report["queries"], "query count")
    rows = {}
    for r in raw:
        key = r["id"], int(r["n"])
        check(key[0] in all_cases and key not in rows, "query identity")
        check((key[1] == 0) == (r["kind"] == "value") and (key[1] == -1) == (r["kind"] == "mutant"),
              "query kind")
        data = {k: int(r[k]) for k in NAMES}
        check(set(data.values()) <= {-1, 0, 1, 2, 3, 4}, "verdict")
        check(not ({1, -1} <= set(data.values())), "disagreement")
        rows[key] = data
    gids = {(k, j) for k in byid for j in range(1, byid[k]["flags"]+1)}
    mids = {(k, -1) for k, z in byid.items() if z["mutant_side"] in ("left", "right")}
    check(set(rows) == gids | mids | {(k, 0) for k in byid}, "query expansion")
    check(all(shifted(r) == (r["mutant_side"] != "") for r in cases), "missing control status")
    times = read(folder/"durations_us.csv")
    check(len(times) == len(raw) and all(int(t["index"]) == j and all(int(t[m]) >= 0 for m in NAMES)
                                       for j, t in enumerate(times)), "time rows")
    evidence = {}
    rules = {k: Counter() for k in NEW}
    sizes = defaultdict(list)
    byrule = defaultdict(set)
    for r in read(folder/"checks.csv"):
        i, m = int(r["index"]), r["method"]
        k = raw[i]["id"], int(raw[i]["n"])
        check(m in NEW and 0 <= i < len(raw) and (k, m) not in evidence, "proof key")
        s = rows[k][m]
        check(s in (1, -1) and (r["python"], r["js"]) == ("1", "1"), "standalone checks")
        check((s == -1) == (r["rule"] == "point"), "proof polarity")
        check(s == -1 or (int(r["size"]) > 0 and len(r["digest"]) == 64), "certificate details")
        evidence[k, m] = r
        if k[1] == 0 and s == 1:
            rules[m][r["rule"]] += 1
            byrule[m, r["rule"]].add(k[0])
            sizes[m].append(int(r["size"]))
    check(set(evidence) == {(k, m) for k, data in rows.items() for m in NEW if data[m] in (1, -1)},
          "missing evidence")
    notes = read(folder/"links.csv")
    link_ids = {(r["id"], int(r["n"])) for r in notes}
    check(len(notes) == len(link_ids) and link_ids == {k for (k, m), r in evidence.items()
          if m == "extended" and r["rule"] == "window"}, "link study")
    for r in notes:
        entry = evidence[(r["id"], int(r["n"])), "extended"]
        check(r["links"] == entry["links"] and r["full"] == "1", "full replay")
    report["delete"] = {tag: dict(n=len(rs), changed=sum(int(r["same"]) == 0 for r in rs),
                                 all_removed=sum(int(r["fresh"]) == 0 for r in rs))
                        for tag, rs in [("values", [r for r in notes if int(r["n"]) == 0]),
                                        ("guards", [r for r in notes if int(r["n"]) > 0])]}
    report["rules"] = {m: dict(rules[m]) for m in NEW}
    report["evidence_rows"] = len(evidence)
    report["bytes"] = {m: dict(total=sum(s), median=median(s), maximum=max(s)) for m, s in sizes.items()}
    report["guard_kinds"] = dict(Counter(r["kind"] for r in raw if int(r["n"]) > 0))
    good = {m: {x for x in byid if rows[x, 0][m] == 1} for m in NAMES}
    joint = {m: good[m]-{x for x, j in gids if rows[x, j][m] != 1} for m in NAMES}
    arm = PRIMARY.get(label, "precision")
    subsets = dict(all=all_cases, whole={x for x in byid if byid[x]["kind"] == "whole"},
                   lshr={x for x in byid if shifted(byid[x])}, source={x for x in byid if byid[x]["left_lshr"]},
                   mixed={x for x in byid if byid[x]["mixed"]}, commute={x for x in byid if byid[x]["commute"]},
                   flagged={x for x in byid if byid[x]["flags"]})
    subsets.update(slice=all_cases-subsets["whole"], nontrivial=all_cases-subsets["commute"],
                   target_only=subsets["lshr"]-subsets["source"])
    for name in ("whole", "slice", "mixed", "nontrivial"):
        subsets[name+"_shift"] = subsets[name] & subsets["lshr"]
        subsets[name+"_other"] = subsets[name]-subsets["lshr"]
    subsets["mixed_nontrivial"] = subsets["mixed"] & subsets["nontrivial"]
    subsets["other"] = all_cases-subsets["lshr"]

    def count(xs):
        return dict(n=len(xs), values={m: len(xs & vs) for m, vs in good.items()},
                    joint={m: len(xs & vs) for m, vs in joint.items()})

    report["subsets"] = {k: count(xs) for k, xs in subsets.items()}
    report["guards"] = dict(n=len(gids), proofs={m: sum(rows[k][m] == 1 for k in gids) for m in NAMES})
    report["controls"] = dict(n=len(mids), positive={m: sum(rows[k][m] == 1 for k in mids) for m in NAMES},
                              negative={m: sum(rows[k][m] == -1 for k in mids) for m in NAMES})
    report["codes"] = {m: {kind: dict(Counter(rows[k][m] for k in ks)) for kind, ks in
                           (("value", {(x, 0) for x in byid}), ("guard", gids), ("control", mids))}
                       for m in NAMES}
    report["diagnostic"] = dict(critical=sum(z["status"] == "admitted" and z["joint"] != "1"
                                for z in read(folder/"anchor.csv"))) if label in DRIVER else {}
    report["paired"] = {}
    for name, vs in {**good, "solver_union": good["bitwuzla"] | good["z3"] | good["cvc5"]}.items():
        self = good[arm]
        report["paired"][name] = dict(both=len(self & vs), ours=len(self-vs),
                                      other=len(vs-self), neither=len(all_cases-(self | vs)))
    for name in ("window", "projection", "domain"):
        xs = byrule["precision", name]
        report[name] = dict(n=len(xs), sh=len(xs & subsets["lshr"]), whole=len(xs & subsets["whole"]))
    report["projects_detail"] = {}
    for project in projects:
        xs = {r["id"] for r in cases if r["project"] == project}
        stats = [r for r in units if r["project"] == project]
        shift = xs & subsets["lshr"]
        report["projects_detail"][project] = dict(
            units=len(stats), compiled=sum(int(u.get("compiled", 0)) for u in stats),
            candidates=sum(r["project"] == project for r in allrows), retained=len(xs),
            whole=len(xs & subsets["whole"]), lshr=len(shift), primary=len(xs & good[arm]),
            primary_joint=len(xs & joint[arm]), primary_lshr=len(shift & good[arm]),
            final=len(xs & good["precision"]), final_joint=len(xs & joint["precision"]))
    for name in ("all", "lshr", "whole"):
        xs = subsets[name]
        vals = good[arm] & xs
        jts = joint[arm] & xs
        groups = Counter(byid[u]["project"] for u in xs)
        best = Counter(byid[u]["project"] for u in vals)
        together = Counter(byid[u]["project"] for u in jts)
        check(len(xs) > 0 or label not in PRIMARY, "stratum")
        if not groups:
            continue
        omit = [(len(vals)-best[g])/(len(xs)-groups[g]) for g in groups if groups[g] < len(xs)]
        report["subsets"][name]["sensitivity"] = dict(
            contributing=len(groups), largest=max(groups.values()),
            macro=float(sum(Fraction(best[g], n) for g, n in groups.items())/len(groups)),
            macro_joint=float(sum(Fraction(together[g], n) for g, n in groups.items())/len(groups)),
            minimum=min(omit, default=None), maximum=max(omit, default=None))
    return report


def point_sets(study):
    rows = {w: {r["id"]: r for r in read(BASE/w/"cases.csv") if int(r["left_lshr"])} for w in WAVES}
    data = {}
    keys = ("dictionaries", "affine", "affine-more", "affine-gates", "initial-D", "full-D")
    for name in keys:
        waves = ("D",) if name.endswith("-D") else WAVES[:3]
        items = read(BASE/(name+".csv"))
        targets = {(w, uid) for w in waves for uid in rows[w]}
        check(len(items) == len(targets) and {(r["wave"], r["id"]) for r in items} == targets,
              "minimum set inclusion")
        good = []
        for r in items:
            case = rows[r["wave"]][r["id"]]
            check(r["width"] == case["width"], "minimum width")
            if name == "dictionaries" and case["kind"] == "whole":
                check(r["status"] == "whole", "dictionary stratum")
            if r["status"] != "proved":
                check(not r["witness"], "invalid minimum evidence")
                continue
            n, k, q = int(r["atoms"]), int(r["minimum"]), int(r["binary"])
            check(1 <= q <= k <= n+1 and int(r["checks"]) == n+1-q, "minimum dimensions")
            check(len(r["dictionary"]) == len(r["witness"]) == 64, "minimum digests")
            if "candidates" in r:
                check(int(r["candidates"]) >= k, "input selection")
            else:
                dim = int(r["last"])
                check(dim <= k*int(r["width"]) and dim >= k+(int(r["width"])-1)*q and
                      dim-int(r["first"]) >= int(r["refinements"]) and
                      (dim == int(r["first"])) == (r["refinements"] == "0"), "submodule growth")
            good.append(r)
        unique = {r["dictionary"]: r for r in good}
        for r in good:
            check(unique[r["dictionary"]]["witness"] == r["witness"], "nondeterministic duplicate")
        cols = {}
        for key in ("minimum", "binary", "atoms", "candidates", "checks", "refinements", "seeds"):
            z = [int(r[key]) for r in unique.values() if key in r]
            if z:
                cols[key] = dict(low=min(z), median=median(z), high=max(z), total=sum(z))
        groups = {}
        for w in waves:
            group = [r for r in items if r["wave"] == w]
            whole = [r for r in group if rows[w][r["id"]]["kind"] == "whole"]
            groups[w] = dict(n=len(group), success=sum(r["status"] == "proved" for r in group),
                             whole=len(whole), bodies=sum(r["status"] == "proved" for r in whole))
        data[name] = dict(n=len(items), outcomes=dict(Counter(r["status"] for r in items)), groups=groups,
                          distinct=len(unique), summary=cols, deficient=sum(int(r["minimum"]) > int(r["binary"])
                          for r in unique.values()), refined=sum(int(r.get("refinements", 0)) > 0 for r in good),
                          **{k: sum(int(r.get(k) or 0) for r in good) for k in
                             ("negative", "checks", "parity", "divided", "gate", "mix", "arithmetic")},
                          solver=sum(int(r.get("solver") or 0) for r in items))
    for initial, full in [("affine", "affine-gates"), ("initial-D", "full-D")]:
        first, final = [read(BASE/(key+".csv")) for key in (initial, full)]
        for a, b in zip(first, final, strict=True):
            check((a["id"], a["dictionary"]) == (b["id"], b["dictionary"]), "affine comparison")
            if a["status"] == "proved":
                check(b["status"] == "proved" and a["minimum"] == b["minimum"] and
                      a["binary"] == b["binary"], "minimum mismatch")
    post = read(BASE/"post-D.csv")
    check(len(post) == 10 and len({(r["id"], r["n"]) for r in post}) == 10, "follow-up count")
    needed = {(r["id"], r["n"]) for r in read(BASE/"D/outcomes.csv") if r["precision"] in ("0","2","3","4")}
    needed |= {(r["id"], "-2") for r in read(BASE/"full-D.csv") if r["status"] != "proved"}
    check(needed == {(r["id"], r["n"]) for r in post}, "unexpected rescue")
    check(all(len(r["digest"]) == 64 for r in post), "missing rescue hashes")
    data["post"] = dict(Counter(r["rule"] for r in post))
    check([data[k]["outcomes"]["proved"] for k in keys] == [312, 495, 502, 532, 191, 213], "set table")
    return data


def runtime(study):
    prior = set()
    data = {}
    names = ("value", "guard", "mutant")
    for w in ("pilot", *WAVES):
        folder = BASE/"runtime"/w
        raw = read(folder/"ledger.csv")
        units = read(folder/"units.csv")
        check({(r["project"], r["unit"], r["sha256"]) for r in units} ==
              {(r["project"], r["unit"], r["sha256"]) for r in read(BASE/w/"units.csv")}, "runtime origins")
        counters = Counter()
        for r in units:
            counters.update({k: int(v) for k, v in r.items() if k not in ("project", "unit", "sha256")})
        check(len(raw) == counters["changed"] and counters["compiled"] == study[w]["stages"]["compiled"],
              "runtime counts")
        check(counters["whole"]+counters["slice"] == len(raw)+counters["optimizer_failure"]+
              sum(v for k, v in counters.items() if k.startswith("excluded_")), "runtime targets")
        strings = {"id", "pair", "project", "unit", "file", "function", "kind", "root", "decision"}
        restored = "".join(json.dumps({k: v if k in strings else int(v) for k, v in r.items()},
                                      sort_keys=True, separators=(",", ":"))+"\n" for r in raw)
        check(sha256(restored.encode()).hexdigest() == json.loads((folder/"summary.json").read_text())["ledger"],
              "runtime ledger digest")
        seen, caps = set(), Counter()
        for r in sorted(raw, key=rank):
            pair, project = r["pair"], r["project"]
            if pair in prior:
                state = "prior"
            elif pair in seen:
                state = "duplicate"
            elif r["kind"] == "slice" and caps[project] == 128:
                state = "cap"
            else:
                state = "keep"
                caps[project] += int(r["kind"] == "slice")
            check(state == r["decision"], "runtime selection")
            seen.add(pair)
        prior.update(seen)
        if w == "pilot":
            check(not raw, "runtime pilot")
            continue
        chosen = {r["id"]: r for r in raw if r["decision"] == "keep"}
        def arm(key):
            xs = read(folder/(key+".csv"))
            byid = {r["id"]: r for r in xs}
            check(len(xs) == len(byid) and set(byid) == set(chosen), "runtime comparators")
            return byid
        split, z3 = arm("split"), arm("symbolic")
        targets = {(uid, k, name, j) for uid, r in chosen.items() for k in range(int(r["counts"]))
                   for name in ("value", "guard") for j in range(int(r["flags"]) if name == "guard" else 1)}
        covered, controls = set(), defaultdict(list)
        for r in read(folder/"checks.csv"):
            uid, k, j = r["id"], int(r["k"]), int(r["n"])
            check(0 <= k < int(chosen[uid]["counts"]) and len(r["proof"]) == len(r["query"]) == 64,
                  "branch identity")
            if r["kind"] == "mutant":
                check(j == 0, "mutation target")
                controls[uid].append((k, int(r["status"])))
            else:
                key = (uid, k, r["kind"], j)
                check(key not in covered and r["status"] == "1", "branch result")
                covered.add(key)
        check(covered == targets and set(controls) == set(chosen), "missing branches")
        for uid, xs in controls.items():
            check(xs == [(j, -1 if j == len(xs)-1 else 1) for j in range(len(xs))], "runtime mutation")
            check([split[uid][k] for k in names] == ["1", "1", "-1"] and split[uid]["joint"] == "1",
                  "runtime aggregate")
            check(z3[uid]["value"] in ("1", "2") and z3[uid]["guard"] == "1" and
                  z3[uid]["mutant"] == "-1", "symbolic comparison")
        data[w] = dict(selection=dict(Counter(r["decision"] for r in raw)), census=dict(counters),
                       n=len(chosen), whole=sum(r["kind"] == "whole" for r in chosen.values()),
                       values=sum(int(r["counts"]) for r in chosen.values()),
                       guards=sum(int(r["counts"])*int(r["flags"]) for r in chosen.values()),
                       typed=sum(r["value"] == "1" for r in z3.values()),
                       mixed=sum(int(r["mixed"]) for r in chosen.values()),
                       widths=dict(Counter(r["counts"] for r in chosen.values())),
                       projects=dict(Counter(r["project"] for r in chosen.values())))
    check([data[w]["n"] for w in WAVES] == [15, 39, 6, 14], "runtime table")
    return data


def tables(study):
    data = [study[k] for k in WAVES]
    text = {}
    def save(k, lines):
        text["tables/"+k+".tex"] = "\n".join(lines)+"\n"
    def row(*fields):
        return " & ".join(map(str, fields))+r" \\"
    def triplet(key):
        return [r["stages"].get(key, 0) for r in data]

    t = [r"\begin{tabular}{@{}lrrrr@{}}", r"\toprule",
         row("Selection stage", "I", "II", "III", "IV"), r"\midrule"]
    t.append(row("Translation units compiled", *(f"{r['stages']['compiled']}/{r['stages']['units']}" for r in data)))
    t.append(row("Project function instances", *triplet("functions")))
    t.append(row("Eligible whole inputs", *triplet("whole_source")))
    t.append(row("Changed whole pairs", *triplet("whole_changed")))
    t.append(row("Eligible slices", *triplet("slice_source")))
    t.append(row("Changed slice pairs", *triplet("slice_changed")))
    t.append(r"\midrule")
    for name, key in [("Excluded earlier pairs", "prior"), ("Within-wave duplicates", "duplicate"),
                      ("Above slice quota", "cap")]:
        t.append(row(name, *(r["decisions"].get(key, 0) for r in data)))
    for name, key in [("Retained complete bodies", "whole"), ("Retained isolated slices", "slice"),
                      ("Total retained", "all"), ("With IR logical right shift", "lshr"),
                      ("With a source-side shift", "source"), ("Mixed arithmetic and bitwise", "mixed"),
                      ("Reordering only", "commute")]:
        t.append(row(name, *(r["subsets"][key]["n"] for r in data)))
    t.extend([row("Additional flag checks", *(r["guards"]["n"] for r in data)),
              r"\bottomrule", r"\end{tabular}"])
    save("census", t)

    t = [r"\begin{tabular}{@{}lrrrr@{\hskip 8pt}rrrr@{\hskip 8pt}rrrr@{}}", r"\toprule",
         row("", r"\multicolumn{4}{c}{Value}", r"\multicolumn{4}{c}{Joint}",
             r"\multicolumn{4}{c}{Value with \texttt{lshr}}"),
         r"\cmidrule(lr){2-5}\cmidrule(lr){6-9}\cmidrule(l){10-13}",
         row("Method", *["I", "II", "III", "IV"]*3),
         row("Pairs", *[r["kept"] for r in data]*2, *(r["subsets"]["lshr"]["n"] for r in data)),
         r"\midrule"]
    for m, name in NAMES.items():
        z = []
        for group, metric in (("all", "values"), ("all", "joint"), ("lshr", "values")):
            for k in WAVES:
                v = str(study[k]["subsets"][group][metric][m])
                if PRIMARY[k] == m:
                    v = r"\textbf{"+v+"}"
                elif m in ("shift", "extended", "precision") and list(PRIMARY.values()).index(m) > WAVES.index(k):
                    v += r"$^{*}$"
                z.append(v)
        if m in ("shift", "native"):
            t.append(r"\midrule")
        t.append(row(name, *z))
    t.extend([r"\bottomrule", r"\end{tabular}"])
    save("arms", t)

    t = [r"\begin{tabular}{@{}lrrrr@{}}", r"\toprule", row("Primary outcome", "I", "II", "III", "IV"), r"\midrule"]
    for k, title in [("whole", "Complete body"), ("whole_shift", r"Complete with \texttt{lshr}"),
                     ("whole_other", r"Complete without \texttt{lshr}"), ("slice", "Isolated slice"),
                     ("slice_shift", r"Slice with \texttt{lshr}"), ("slice_other", r"Slice without \texttt{lshr}"),
                     ("source", r"Source-side \texttt{lshr}"), ("target_only", r"Target-only \texttt{lshr}"),
                     ("mixed", "Mixed"), ("mixed_shift", r"Mixed with \texttt{lshr}"),
                     ("nontrivial", "Excluding pure reorderings"), ("mixed_nontrivial", "Mixed, excluding reorderings")]:
        def entry(label):
            r = study[label]["subsets"][k]
            m = PRIMARY[label]
            return f"{r['values'][m]} / {r['joint'][m]} / {r['n']}"
        t.append(row(title, *(entry(j) for j in WAVES)))
    t.extend([r"\midrule",
              row("Flag proofs / checks", *(f"{study[j]['guards']['proofs'][PRIMARY[j]]} / {study[j]['guards']['n']}"
                                            for j in WAVES)), r"\bottomrule", r"\end{tabular}"])
    save("strata", t)

    t = [r"\begin{tabular}{@{}lrrrrrrrr@{}}", r"\toprule",
         row("Wave", "Bodies", "Flags", "Direct", "Alg.", "Later", "Native", "Other", "Planned"),
         r"\midrule"]
    for label, numeral in zip(WAVES, ("I", "II", "III", "IV"), strict=True):
        v = study[label]["lean"]
        t.append(row(numeral, v["bodies"], v["flags"], *(v["successes"]+["--"]*2)[:3],
                     v["native"], v["ordinary"], v["prospective"] if label != "A" else "--"))
    t.extend([r"\bottomrule", r"\end{tabular}"])
    save("typed", t)

    t = [r"\begin{tabular}{@{}llrrrrrrr@{}}", r"\toprule",
         row("Waves", "Construction", "Lists", "Proved", "Bodies", r"$k$ range", r"Med. $k$", "Loss", "Goals"),
         r"\midrule"]
    for label, waves, title in (("affine", "I--III", "Initial"), ("affine-more", "I--III", "More probes"),
                                ("affine-gates", "I--III", "Full"), ("initial-D", "IV", "Initial"),
                                ("full-D", "IV", "Full")):
        if label == "initial-D":
            t.append(r"\midrule")
        v = study["minimum"][label]
        mm = v["summary"]["minimum"]
        f = v["groups"].values()
        t.append(row(waves, title, v["n"], v["outcomes"]["proved"],
                     str(sum(r["bodies"] for r in f))+"/"+str(sum(r["whole"] for r in f)),
                     str(mm["low"])+"--"+str(mm["high"]), int(mm["median"]), v["deficient"], v["checks"]))
    t.extend([r"\bottomrule", r"\end{tabular}"])
    save("programsets", t)

    t = [r"\begin{tabular}{@{}lrrrrrrrr@{}}", r"\toprule",
         row("Wave", "Changed", "Pairs", "Bodies", "Counts", "Flags", "Joint", "Refuted", "Z3 value"),
         r"\midrule"]
    for label, numeral in zip(WAVES, ("I", "II", "III", "IV"), strict=True):
        v = study["runtime"][label]
        if label == "D":
            t.append(r"\midrule")
        t.append(row(numeral, v["census"]["changed"], v["n"], v["whole"], v["values"], v["guards"],
                     v["n"], v["n"], v["typed"]))
    t.extend([r"\bottomrule", r"\end{tabular}"])
    save("runtime", t)
    return text


def kernel():
    path = STUDY/"followup"/"kernel.csv"
    check(sha256(path.read_bytes()).hexdigest() ==
          "8bdc95d1e34824450b3f125e8a8cf1a87b03df86f8b4258614524fa2bab8c8cf", "kernel digest")
    table = read(path)
    entries = {}
    for w in WAVES:
        with gzip.open(BASE/w/"ledger.jsonl.gz", "rt", encoding="ascii") as fp:
            for v in map(json.loads, fp):
                if v["decision"] == "keep" and v["kind"] == "whole":
                    entries[w, v["id"]] = v["flags"]
    seen = set()
    for r in table:
        key = r["wave"], r["id"]
        check(key in entries and key not in seen, "unselected kernel goal")
        seen.add(key)
        check(entries[key] == int(r["flags"]) and r["kernel"] == "1", "kernel status")
        check(set(r["axioms"].split()) <= {"propext", "Classical.choice", "Quot.sound"}, "axiom")
        for field in ("statement", "proof"):
            check(len(bytes.fromhex(r[field])) == 32, "kernel digest size")
        check((r["method"] == "finite") == (int(r["cases"]) > 0), "finite domain")
    kinds = Counter(r["method"] for r in table)
    cases = Counter(int(r["cases"]) for r in table)
    check(kinds == dict(columns=35, algebra=31, normalize=28, bounds=16, finite=5), "kernel methods")
    check(seen == set(entries) and len(seen) == 115 and sum(entries.values()) == 201, "all bodies")
    check(cases == {0: 110, 256: 1, 65536: 4}, "finite domain counts")
    return dict(n=len(table), flags=sum(entries.values()), methods=dict(kinds),
                assignments=sum(cases.elements()))


def compute():
    verify_index()
    prior = set()
    study = {w: compute_wave(BASE/w, prior) for w in ORDER}
    legacy = read(BASE/"legacy.csv")
    check(len(legacy) == 136 and all(r["python"] == r["js"] == r["status"] == "1"
          and int(r["index"]) == i for i, r in enumerate(legacy)), "legacy outcomes")
    check(sum(int(r["rightshift"]) for r in legacy) == 12 and
          Counter(r["rule"] for r in legacy) == {"1": 15, "3": 2, "4": 119}, "legacy rules")
    for w, fixture in zip(WAVES, [(1056, 1010, 1008, 265, 234, 45), (1075, 1056, 1056, 282, 266, 32),
                                  (1106, 1106, 1106, 174, 174, 12), (1057, 1053, 1052, 262, 260, 26)], strict=True):
        r = study[w]
        m = PRIMARY[w]
        sub = r["subsets"]
        check((r["kept"], sub["all"]["values"][m], sub["all"]["joint"][m], sub["lshr"]["n"],
               sub["lshr"]["values"][m], sub["whole"]["n"]) == fixture, "primary endpoints")
        if w != "D":
            check(sub["all"]["joint"]["precision"] == r["kept"], "retrospective run")
    study["minimum"] = point_sets(study)
    study["runtime"] = runtime(study)
    study["kernel"] = kernel()
    output = tables(study)
    study["E"] = holdout.compute()
    output.update(holdout.tables(study["E"]))
    study["F"] = field.compute()
    output.update(field.tables(study["F"]))
    study["G"] = validation.compute()
    study["H"] = external.compute()
    study["bounds"] = bounds.compute()
    output["tables/bounds.tex"] = bounds.table(study["bounds"])
    study["I"] = confirmation.compute()
    output["tables/confirmation.tex"] = confirmation.table(study["I"])
    study["traces"] = traces.compute()
    output["tables/bundles.tex"] = traces.table(study["traces"])
    study["after"] = after.compute()
    output["tables/bodycontrols.tex"] = after.table(study["after"])
    study["replay"] = replays.compute()
    output["tables/replay.tex"] = replays.table(study["replay"])
    output.update(validation.tables(study["G"], study["F"], study["H"]))
    study["JK"] = locked.compute()
    output.update(locked.tables(study["JK"]))
    for tag,analysis in (("L",stage),("M",milestone),("two_flags",twoflags),("drivers",driver_results)):
        study[tag] = analysis.compute()
        output.update(analysis.tables(study[tag]))
    output["program_counts.json"] = json.dumps(study, sort_keys=True, indent=2)+"\n"
    return output, study


def generate(verify=False):
    results, study = compute()
    for f, s in results.items():
        path = HERE/f
        if verify:
            check(path.read_bytes() == s.encode(), "stale "+f)
        else:
            path.write_bytes(s.encode())
    for w in WAVES:
        r = study[w]
        print(w, "kept", r["kept"], "queries", r["queries"], "independent checks", r["evidence_rows"])
    print("E", study["E"]["selection"]["literal"]["keep"], "literal and",
          study["E"]["runtime"]["n"], "runtime bodies")
    print("F", study["F"]["selection"]["literal"]["keep"], "literal and",
          study["F"]["selection"]["runtime"]["keep"], "runtime bodies")
    print("G", study["G"]["blind"]["n"], "paths and", study["G"]["score"]["n"], "controls")
    print("Suite",study["H"]["main"]["n"],"paths and",study["H"]["score"]["n"],"controls")
    print("Confirmation",study["I"]["compiler"]["n"],"paths and",study["after"]["counts"]["n"],"controls")
    for w in "JK":
        v = study["JK"]["groups"][w+"_all"]
        print(w, v["optimizer"]["n"], "paths and", v["control"]["n"], "controls")
    return study


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    generate(parser.parse_args().check)
