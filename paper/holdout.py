"""Recount the prospective whole-body supplement and its follow-ups.

Only standard-library code is needed. This verifies selection and ledger
arithmetic. Replaying the programs themselves requires the source archives.
"""
from collections import Counter, defaultdict
import csv
import gzip
from hashlib import sha256
import json
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
EXP = HERE.parent/"experiments"/"programs"
E = EXP/"holdout-E"
AD = EXP/"results"
POST = EXP/"followup"
DIGEST = "84fa236d9211aa813eb63feb535f33a8ddbfdbf7656e913555b86176b0653827"
EARLIER = "285601557f3303b0b1d5343bd7697440bf313ed04c99138a773b88c49e4f253a"
PILOT = "79a08d4f81af4f019f3784dfe07d96fb8dae88f6522f3b1e477015f4989f8027"
SETS = "6a83c50a9b52322051c5a617a3b70676dd0da9c744b5c211eadd6809290ee62f"
ARMS = dict(frozen="Original", cover="Cover", plain="Decision table", shift="Shift",
            extended="Window", precision="Projection", native="Bitwright",
            bitwuzla="Bitwuzla", z3="Z3", cvc5="cvc5")


def check(condition, why):
    if not condition:
        raise ValueError(why)


def digest(file):
    return sha256(file.read_bytes()).hexdigest()


def is_key(k):
    return bool(re.fullmatch(r"[0-9a-f]{64}", k))


def rows(file):
    with file.open(encoding="ascii", newline="") as f:
        return list(csv.DictReader(f))


def join(file, ids):
    data = rows(file)
    out = {r["id"]: r for r in data}
    check(len(out) == len(data) and out.keys() == set(ids), "incomplete join "+str(file))
    return out


def index():
    check(digest(E/"SHA256SUMS") == DIGEST and digest(AD/"SHA256SUMS") == EARLIER,
          "program study index changed")
    check(digest(EXP/"prior-E.csv") == PILOT and digest(POST/"diagram.csv") == SETS,
          "pilot or follow-up index")
    expected = {}
    for line in (E/"SHA256SUMS").read_text("ascii").splitlines():
        d, name = line.split("  ")
        check(name not in expected, "duplicate digest")
        expected[name] = d
    check({p.relative_to(E).as_posix(): digest(p) for p in E.rglob("*")
           if p.is_file() and p.name != "SHA256SUMS"} == expected, "E digest")


def census():
    def manifest(s):
        return json.loads((EXP/("sources-"+s+".json")).read_bytes())
    old = {r["repo"].lower() for s in ("pilot", "A", "B", "C", "D") for r in manifest(s)}
    new = manifest("E")
    projects = {t["repo"].lower() for t in new}
    check(len(new) == len(projects) == 36 and projects.isdisjoint(old), "repository holdout")
    revs = {t["id"]: t["rev"] for t in new}
    archives = rows(E/"archives.csv")
    check({x["project"]: x["rev"] for x in archives} == revs and len(archives) == 36 and
          all(is_key(r["sha256"]) for r in archives), "source revisions")
    units = rows(E/"units.csv")
    check(not rows(E/"missing.csv") and {x["project"] for x in units} == revs.keys() and
          len({(x["project"], x["unit"]) for x in units}) == len(units), "unit inventory")
    totals = Counter()
    for x in units:
        u = {k: int(v) for k, v in x.items() if k not in ("project", "unit", "sha256")}
        check(is_key(x["sha256"]) and all(z >= 0 for z in u.values()) and
              u["compiled"]+u["inventory_failed"] == u["units"] == 1, "unit counters")
        check(u["definitions"] == sum(v for k, v in u.items() if k.startswith(("source_", "admitted_")))
              and u["admitted_literal"]+u["admitted_derived"] == u["emitted"]+u["absent"]
              and u["emitted"] == u["direct_attempts"] and u["absent"] == u["retained_attempts"],
              "source accounting")
        for prefix in ("direct_", "retained_"):
            check(u[prefix+"attempts"] == sum(v for k, v in u.items()
                  if k.startswith(prefix) and k != prefix+"attempts"), "pair accounting")
        totals.update(u)
    return {**totals, "projects": len(projects),
            "compiled_projects": len({x["project"] for x in units if int(x["compiled"])})}


def exclusions():
    prior = {k: set() for k in ("literal", "runtime", "sign")}
    for s in ("pilot", "A", "recovery", "B", "recovery-B", "C", "D", "recovery-D"):
        with gzip.open(AD/s/"ledger.jsonl.gz") as z:
            prior["literal"].update(json.loads(t)["pair"] for t in z)
    for s in ("pilot", "A", "B", "C", "D"):
        prior["runtime"].update(r["pair"] for r in rows(AD/"runtime"/s/"ledger.csv"))
    for r in rows(EXP/"prior-E.csv"):
        prior[r["stratum"]].add(r["pair"])
    return prior


def select():
    prior = exclusions()
    raw = json.loads((E/"summary.json").read_bytes())
    cohorts, numbers = {}, {}

    def order(r):
        key = json.dumps(["words-llvm18-2026-v1", r["pair"]], separators=(",", ":")).encode()
        return r["track"] == "retained", sha256(key).hexdigest(), r["id"]

    for label, deny in prior.items():
        path = E/label
        buf = gzip.decompress((path/"ledger.jsonl.gz").read_bytes())
        check(sha256(buf).hexdigest() == raw[label]["ledger"], "unpacked ledger")
        data = [json.loads(b) for b in buf.splitlines()]
        check(len({x["id"] for x in data}) == len(data) == raw[label]["candidates"], "unique ids")
        seen = set()
        for r in sorted(data, key=order):
            key = r["pair"]
            choice = "prior" if key in deny else "duplicate" if key in seen else "keep"
            check(choice == r["decision"] and r["kind"] == "whole" and
                  is_key(r["id"]) and is_key(key), "selection or body type")
            seen.add(key)
        kept = [r for r in data if r["decision"] == "keep"]
        check(len(kept) == raw[label]["selected"] and rows(path/"cases.csv") ==
              [{k: str(v) for k, v in r.items()} for r in kept], label+" projection")
        chosen = {x["id"]: x for x in kept}
        shapes = join(path/"shapes.csv", chosen)
        for uid, r in chosen.items():
            r["shape"] = shapes[uid]["shape"]
            check(is_key(r["shape"]), "template hash")
        counts = Counter(r["decision"] for r in data)
        counts.update(r["track"] for r in kept)
        groups = Counter(r["shape"] for r in kept)
        counts.update(candidates=len(data), projects=len({x["project"] for x in kept}),
                      shapes=len(groups), largest=max(groups.values()))
        cohorts[label], numbers[label] = chosen, dict(counts)
    return cohorts, numbers

def typed(group, pool, base=E):
    successes, initial, assisted, native = set(), set(), set(), set()
    for r in rows(base/group/"lean.csv"):
        uid = r["id"]
        check(int(r["flags"]) == pool[uid]["flags"] and is_key(r["sha256"]) and
              r["native"] in ("0", "1") and r["ok"] in ("0", "1"), "typed record")
        if r["attempt"] == "1":
            check(uid not in initial, "duplicate initial")
            initial.add(uid)
        else:
            check(r["attempt"] == "2" and uid in initial-successes-assisted, "non-failure retried")
            assisted.add(uid)
        if r["ok"] == "1":
            successes.add(uid)
            if r["native"] == "1":
                native.add(uid)
    check(initial == pool.keys() and (group == "runtime" or assisted.issuperset(initial-successes)),
          "typed proof attempts")
    info = dict(initial=len(successes-assisted), retry=len(assisted), ok=len(successes),
                native=len(native), kernel=len(successes-native))
    if base == E and group == "literal":
        more = join(E/"typed.csv", initial-successes)
        check(all(is_key(r["hash"]) for r in more.values()), "post-selection theorem hashes")
        info["post"] = dict(Counter(r["method"] for r in more.values()))
        info["post_native"] = sum(int(r["native"]) for r in more.values())
    return info


def literal(pool, base=E):
    folder = base/"literal"
    outcomes = rows(folder/"outcomes.csv")
    times = rows(folder/"durations_us.csv")
    evidence = rows(folder/"checks.csv")
    expected = {(uid, j) for uid, r in pool.items()
                for j in range(-int(bool(r["left_lshr"]+r["right_lshr"])), r["flags"]+1)}
    byid, proofs = {}, set()
    methods = ("shift", "plain", "cover", "extended", "precision")
    for i, (r, t) in enumerate(zip(outcomes, times, strict=True)):
        key = r["id"], int(r["n"])
        check(key not in byid and ((r["kind"] == "value") == (key[1] == 0)) and
              ((r["kind"] == "mutant") == (key[1] == -1)), "literal query")
        check(int(t["index"]) == i and all(int(t[m]) >= 0 for m in ARMS), "missing duration")
        data = {m: int(r[m]) for m in ARMS}
        check(set(data.values()) <= {-1, 0, 1, 2, 3, 4} and not {1, -1} <= set(data.values()),
              "literal solver disagreement")
        byid[key] = data
        proofs.update((i, m) for m in methods if data[m] in (-1, 1))
    check(byid.keys() == expected and len(evidence) == len(proofs), "literal coverage")
    for r in evidence:
        i, m = int(r["index"]), r["method"]
        proofs.remove((i, m))
        claim = int(outcomes[i][m])
        check(r["python"] == r["js"] == "1" and (r["rule"] == "point") == (claim == -1) and
              (claim == -1 or (is_key(r["digest"]) and int(r["size"]) > 0)), "dual replay")
    if base == E:
        values = join(E/"values.csv", {k for (k, i), z in byid.items() if not i and z["precision"] != 1})
        check(all(is_key(x["hash"]) and x["method"] == "typed" for x in values.values()), "typed replay")
        selected = {r["id"] for r in rows(E/"typed.csv") if r["method"] == "selected"}
        check(selected == {k for (k, i), z in byid.items() if i > 0 and z["precision"] == -1},
              "conditional proofs")
    masks = dict(all=lambda r: True, direct=lambda r: r["track"] == "direct",
                 retained=lambda r: r["track"] == "retained",
                 lshr=lambda r: r["left_lshr"]+r["right_lshr"] > 0,
                 source=lambda r: r["left_lshr"] > 0, mixed=lambda r: r["mixed"],
                 commuted=lambda r: r["commute"], mgba=lambda r: r["project"] == "mgba",
                 other=lambda r: r["project"] != "mgba")
    if base != E:
        for key in ("mgba", "other", "retained"):
            del masks[key]
        masks["passes"] = lambda r: r["track"] == "passes"
    report = {}
    for name, pred in masks.items():
        ids = {k for k, x in pool.items() if pred(x)}
        flags = [(k, j) for k in ids for j in range(1, pool[k]["flags"]+1)]
        mutants = [(k, -1) for k in ids if (k, -1) in byid]
        groups = Counter(pool[k]["shape"] for k in ids)
        sub = dict(n=len(ids), flags=len(flags), controls=len(mutants),
                   templates=len(groups), largest=max(groups.values()),
                   projects=len({pool[x]["project"] for x in ids}))
        for m in ARMS:
            v = {k for k in ids if byid[k, 0][m] == 1}
            failed = {k for k, j in flags if byid[k, j][m] != 1}
            sub[m] = dict(value=len(v), joint=len(v-failed),
                          flags=sum(byid[t][m] == 1 for t in flags),
                          refuted=sum(byid[t][m] == -1 for t in mutants),
                          equal=sum(byid[t][m] == 1 for t in mutants),
                          complete_templates=len(groups)-len({pool[x]["shape"] for x in (ids-v)|failed}))
        report[name] = sub
    return dict(subsets=report, evidence=len(evidence), tasks=len(outcomes), lean=typed("literal", pool, base))


def runtime(label, pool):
    path = E/label
    full, smt, split, ref = [join(path/(name+".csv"), pool) for name in
                             ("full", "solver", "bounded", "bounded_solver")]
    branches = rows(path/"branches.csv")
    seen = set()
    byid = defaultdict(list)
    for t in branches:
        uid, n, k = t["id"], int(t["n"]), int(t["k"])
        check(uid in pool and (uid, t["kind"], n, k) not in seen and k >= 0 and
              pool[uid]["domain"] >> k & 1 and is_key(t["query"]), "specialization")
        check((t["status"] == "1" and is_key(t["proof"])) or
              (t["status"] == "-1" and t["rule"] == "point"), "branch evidence")
        seen.add((uid, t["kind"], n, k))
        byid[uid].append(t)
    for uid, item in pool.items():
        r, s, b, a = full[uid], smt[uid], split[uid], ref[uid]
        status = r["status"]
        check(s["live"] == "1" and s["unsafe"] == "0" and
              s["status"] == ("-1" if s["unequal"] == "1" else "1") and
              s["unequal"] in ("0", "1"), "symbolic reference")
        check((status == "2" and r["reason"] == "timeout" and r["python"] == r["js"] == "0")
              or (status == s["status"] and r["python"] == r["js"] == "1" and is_key(r["proof"])),
              "barrel replay")
        check(item["domain"].bit_length() <= item["bound"] and
              item["domain"].bit_count() == item["counts"] > 0, "source count set")
        check(b["guard"] == a["guard"] == "1" and b["value"] == s["status"] and
              a["value"] in (b["value"], "2") and b["joint"] == str(int(b["value"] == "1")),
              "bounded outcomes")
        if label == "runtime":
            check(b["mutant"] == a["mutant"] == "-1" and
                  sum(t["kind"] == "mutant" and t["status"] == "-1" for t in byid[uid]) == 1,
                  "count perturbation")
        solved = {int(t["k"]) for t in byid[uid] if t["kind"] == "value" and t["status"] == "1"}
        if b["value"] == "1":
            check(sum(1 << k for k in solved) == item["domain"], "all specializations")
        else:
            check(any(t["kind"] == "value" and t["status"] == "-1" for t in byid[uid]), "witness")
    recover = {t["id"]: t for t in rows(E/"domain.csv") if t["group"] == label}
    check(recover.keys() == {u for u, t in full.items() if t["status"] == "2"} and
          all(is_key(t["proof"]) and is_key(t["payload"]) and int(t["python_us"]) > 0 and
              int(t["node_us"]) > 0 for t in recover.values()), "domain follow-up")
    out = dict(n=len(pool), mode=dict(Counter(x["mode"] for x in pool.values())),
               branches=dict(Counter(t["kind"] for t in branches)),
               flags=sum(t["flags"] for t in pool.values()), post=len(recover),
               units=len({(t["project"], t["unit"]) for t in pool.values()}))
    for key, z, name in [("barrel", full, "status"), ("z3", smt, "status"),
                         ("split", split, "value"), ("bounded_z3", ref, "value")]:
        out[key] = dict(Counter(r[name] for r in z.values()))
    if label == "runtime":
        out["lean"] = typed(label, pool)
    return out

def minima(cohorts):
    d = {r["id"] for r in rows(AD/"runtime"/"D"/"ledger.csv") if r["decision"] == "keep"}
    e = cohorts["runtime"]
    data = rows(POST/"diagram.csv")
    byid = {(r["id"], r["method"]): r for r in data}
    check(len(data) == len(byid) and byid.keys() == {(k, mode) for k in d | set(e)
          for mode in ("affine", "diagram")}, "trace certificate coverage")
    report = {}
    for tag, keys in [("D", d), ("E", e)]:
        result = Counter()
        sizes = []
        for uid in keys:
            ok = []
            for mode in ("affine", "diagram"):
                r = byid[uid, mode]
                check(r["group"] == tag and int(r["us"]) > 0, "trace group")
                if r["status"] == "accepted":
                    n, rank, width, size = [int(r[x]) for x in ("k", "rank", "w", "log_card")]
                    check(0 < rank <= n <= int(r["d"]) and 0 < size <= n*width and
                          size <= int(r["bound"]) and is_key(r["payload"]) and
                          min(int(r[k]) for k in ("size", "python_us", "node_us")) > 0, "trace replay")
                    if mode == "affine":
                        check(size == int(r["bound"]), "triangular bound")
                    else:
                        check(0 < int(r["live"]) <= 2**int(r["split"]) and
                              int(r["local"]) >= n, "partition coverage")
                        result.update(local=int(r["local"]), global_diagram=n)
                    ok.append((n, rank, size))
                    result[mode] += 1
                else:
                    check(r["status"] in ("miss", "budget") and not r["payload"], "unexpected failure")
            check(len(set(ok)) == 1, "missing or conflicting minimum")
            n, rank, _ = ok[0]
            sizes.append(n)
            result.update(certified=1, deficient=int(rank < n), total=n, both=int(len(ok) == 2))
        report[tag] = dict(**result, minimum=min(sizes), maximum=max(sizes))
    return report


def stack_ledger(base, ids):
    keys = dict(blocks="3cab14ae5a63c14d1ca2e9886f670e940c8a2a6e0c12999d7f97552defcf5fd1",
                raw="0fe875ba2ce13387fc8a0290f03367b33b0e236ac6564d692b9c3675b759986b",
                stack="b77194ec64c44808ebe10812603766b8f484e2d65f2316c8993a5af780d533f1",
                stack180="ec02c7c6e5a1941260d7820263f567a2afbca76ff873c9305377abedeee66990",
                stack480="c6497ebc74bb2ad254f57a6617989870844cd027a23302fef067412121117c99")
    for stem, expected in keys.items():
        check(digest(POST/(stem+".csv")) == expected, "raw module audit index")
    blocks = join(POST/"blocks.csv", ids)
    check(all(r["target"] == "1" and int(r["raw"]) > 0 for r in blocks.values()), "source blocks")
    multi = {k for k, r in blocks.items() if int(r["raw"]) > 1}
    raw = join(POST/"raw.csv", ids)
    check(all(x["status"] == "error" and x["tgt"] == base[k]["tgt"]
              for k, x in raw.items()), "raw module status")
    source, pending = {}, set(ids)
    summary = dict(multiple=len(multi), raw_failures=len(raw),
                   max_blocks=max(int(x["raw"]) for x in blocks.values()))
    for tag in ("stack", "stack180", "stack480"):
        data = join(POST/(tag+".csv"), pending)
        pending = set()
        for key, r in data.items():
            check(r["tgt"] == base[key]["tgt"] and is_key(r["src"]) and
                  source.setdefault(key, r["src"]) == r["src"] and r["status"] in ("proved", "unknown"),
                  "source and target consistency")
            if r["status"] != "proved":
                pending.add(key)
        summary[tag] = len(ids)-len(pending)
    summary["multiple_passed"] = len(multi-pending)
    summary["unresolved_both"] = len(pending & {r["id"] for r in rows(E/"alive480.csv")})
    return summary


def alive(cohorts):
    runtime_ids = set(cohorts["runtime"])
    ids = runtime_ids | cohorts["literal"].keys()
    base = join(E/"alive.csv", ids)
    info = {}
    for name in ("alive", "alive180", "alive480"):
        data = base if name == "alive" else join(E/(name+".csv"), todo)
        todo = set()
        for uid, r in data.items():
            check(all(is_key(r[k]) and r[k] == base[uid][k] for k in ("src", "tgt"))
                  and r["status"] in ("proved", "unknown", "memout"), "Alive2 outcomes")
            if r["status"] != "proved":
                todo.add(uid)
        info[name] = dict(Counter(r["status"] for r in data.values()))
    check(runtime_ids.isdisjoint(todo), "unresolved runtime")
    info.update(proved=len(ids)-len(todo), n=len(ids), uncleaned=stack_ledger(base, ids),
                inputs=len({(x["src"], x["tgt"]) for x in base.values()}))
    return info


def compute():
    index()
    units = census()
    cases, selection = select()
    check(units["whole_changed"] == selection["literal"]["candidates"] and
          units["retained_runtime"] == selection["runtime"]["candidates"] and
          units["controls"] == selection["sign"]["candidates"], "denominators")
    return dict(units=units, selection=selection, literal=literal(cases["literal"]),
                runtime=runtime("runtime", cases["runtime"]), sign=runtime("sign", cases["sign"]),
                minima=minima(cases), alive=alive(cases))


def tables(report):
    complete = report["literal"]["subsets"]
    header = r"""\begin{tabular}{@{}lrrrrrrr@{}}
\toprule
 & \multicolumn{2}{c}{All} & \multicolumn{2}{c}{Either \texttt{lshr}} &
 \multicolumn{2}{c}{Excl.\ mGBA} & Flags \\
\cmidrule(lr){2-3}\cmidrule(lr){4-5}\cmidrule(lr){6-7}
Method & Value & Joint & Value & Joint & Value & Joint & Proved \\"""
    a = [header]
    end = r" \\"
    for method in [None, *ARMS]:
        z = [ARMS.get(method, "Total")]
        for tag in ("all", "lshr", "other"):
            g = complete[tag]
            for col in ("value", "joint"):
                z.append(g[method][col] if method else g["n"])
        g = complete["all"]
        z.append(g[method]["flags"] if method else g["flags"])
        a.append(" & ".join(map(str, z))+end)
        if method in (None, "precision"):
            a.append(r"\midrule")
    a.append("\\bottomrule\n\\end{tabular}\n")
    b = [r"""\begin{tabular}{@{}llrrrrrr@{}}
\toprule
& & & \multicolumn{2}{c}{Diagram} & \multicolumn{2}{c}{Word trace} & \\
\cmidrule(lr){4-5}\cmidrule(lr){6-7}
Project & Function & $d$ & Parts & Nodes & Rank & Min. & Sum \\
\midrule"""]
    diagram = {t["id"]: t for t in rows(POST/"diagram.csv") if t["group"] == "E" and
               t["method"] == "diagram" and t["status"] == "accepted"}
    for v in rows(E/"runtime"/"cases.csv"):
        r = diagram[v["id"]]
        project = dict(mgba="mGBA", wasm="wasm3", qjs="QuickJS")[v["project"]]
        function = r"\texttt{"+v["function"].replace("_", r"\_")+"}"
        b.append(" & ".join([project, function]+[r[z] for z in
                             ("d", "live", "peak_nodes", "rank", "k", "local")])+end)
    b.append("\\bottomrule\n\\end{tabular}\n")
    return {"tables/complete.tex": "\n".join(a), "tables/dynamic.tex": "\n".join(b)}
