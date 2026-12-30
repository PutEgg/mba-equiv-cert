"""Verify matched post-hoc replays against the original task and statement hashes."""
from collections import Counter
from statistics import median

from holdout import EXP, check, is_key, join, rows
from validation import AUX, F, G, H, PATHS, verify

ROOT = EXP/"checks"
PIN = "cf8dcf5406c1c4458dc2a10c8b98b1423c9a816ce2eb8fda6e6693e2f32919d7"


def ordinary(row, original, payload, tags):
    check(row["group"] in tags and row["original"] == original and row["payload"] == payload
          and row["kernel"] == "1" and row["cases"] == "0" and int(row["flags"]) >= 0
          and set(row["axioms"].split()) <= {"Classical.choice", "Quot.sound", "propext"}
          and all(is_key(row[s]) for s in ("original", "statement", "proof", "payload")), "kernel proof")


def single(wave):
    d = ROOT/wave
    source = H/"word.csv" if wave == "H" else AUX/("word-"+wave+".csv")
    ids = {r["id"] for r in rows(source)}
    word, full, scalar, both = [join(p, ids) for p in
         (source, d/"lift.csv", d/"kernel.csv", d/"paired.csv")]
    attempts = [t for t in rows((F if wave == "F" else d)/"diagram.csv") if t["group"] == "control"]
    check(len(attempts) == 2*len(ids) and {(r["id"],r["method"]) for r in attempts}
          == {(j,m) for j in ids for m in ("diagram","affine")}, "source proof attempts")
    methods = {}
    for r in attempts:
        if r["status"] != "accepted":
            continue
        j = r["id"]
        check(all(r[s] == word[j][s] for s in ("k","log_card")) and is_key(r["payload"])
              and min(int(r[s]) for s in ("python_us","node_us")) > 0, "source proof order")
        if j not in methods or r["method"] == "affine":
            methods[j] = r["method"]
    counts = Counter()
    eq = []
    for j, entry in word.items():
        f, s, p = full[j], scalar[j], both[j]
        n = int(f["equations"])
        eq.append(n)
        check(f["original"] == entry["lean"] and is_key(f["lean"]) and f["proof"] == entry["proof"]
              and f["payload"] == entry["payload"] and n > 0 and entry["status"] == "verified"
              and f["status"] in {"verified", "unproved", "replaytime"}, "matched full replay")
        ordinary(s, entry["lean"], entry["payload"], {"hint", "generic"})
        method = methods.get(j, "none")
        bound, h = int(p["bound"]), int(p["final"])
        tight = h == bound
        status = "no_base" if j not in methods else "accepted" if tight else "loose"
        ok = status == "accepted"
        check(p["original"] == entry["payload"] and p["method"] == method
              and p["final"] == entry["final"] and 0 <= h <= bound < int(entry["w"])
              and p["status"] == status and is_key(p["payload"]) == ok
              and all((int(p[s]) > 0) == ok for s in ("size", "python_us", "node_us")), "portable claim")
        counts.update(n=1, scalar=1, full=int(f["status"] == "verified"), kernel=int(s["kernel"]),
                      full_native=int(f["native"]), hint=int(s["group"] == "hint"), equations=n,
                      generic=int(s["group"] == "generic"), tight=int(tight), base=int(j in methods),
                      extra=int(entry["new"] != entry["k"]), covered_extra=int(ok and entry["new"] != entry["k"]))
        counts[status] += 1
    check(counts["n"] == counts["accepted"]+counts["loose"]+counts["no_base"], "partition")
    return counts, eq


def checked_roundtrip():
    ledger = {}
    goals = {}
    for src in (PATHS, G/"paths", H/"paths"):
        for r in rows(src/"ledger.csv"):
            if r["decision"] == "keep":
                check(r["id"] not in ledger, "comparison repeated")
                ledger[r["id"]] = r
        if src != PATHS:
            goals.update({r["id"]: r["sha256"] for r in rows(src/"lean.csv")})
    kernel = join(ROOT/"path-kernel.csv", goals)
    for j, v in goals.items():
        ordinary(kernel[j], v, ledger[j]["pair"], {ledger[j]["wave"]})
    raw = rows(ROOT/"roundtrip.csv")
    tests = {(t["id"], t["side"], t["kind"]): t for t in raw}
    check(len(raw) == len(tests) == 10*len(ledger), "return controls")
    bodies, keys, hashes = {}, set(), set()
    c = Counter(comparisons=len(ledger), kernel=len(goals))
    for uid, case in ledger.items():
        for side in ("left", "right"):
            def item(k):
                t = tests[uid, side, k]
                check(case["pair"] == t["query"] and case["wave"] == t["wave"] and
                      case["src" if side == "left" else "tgt"] == t["module"] and
                      all(is_key(t[s]) for s in ("src", "tgt")) and int(t["us"]) > 0, "body provenance")
                check(t["status"] in ("proved","different") and
                      (t["status"] == "proved") == (t["diagnosis"] == "ok"), "diagnostic")
                return t
            a,b,x,y,z = [item(k) for k in ("forward","reverse","output","guard","erase")]
            check(a["src"] == b["tgt"] == x["src"] == y["src"] == z["tgt"]
                  and a["tgt"] == b["src"] and a["status"] == b["status"] == "proved"
                  and len({a["tgt"], x["tgt"], y["tgt"], z["src"]}) == 4
                  and x["diagnosis"] == "value" and y["diagnosis"] == "domain"
                  and z["diagnosis"] in ("ok","domain"), "matched transformations")
            bodies[uid,side] = a["src"]
            keys.add((case["function"], a["module"]))
            hashes.add(a["src"])
            c.update(bodies=1, proved=2, output=1, guard=1, erase=int(z["status"] == "different"))
    c.update(keys=len(keys), hashes=len(hashes))
    refs = rows(ROOT/"spec.csv")
    pairs = {(r["id"],r["side"],r["kind"],r["direction"]):r for r in refs}
    check(len(refs) == len(pairs), "duplicated specification")
    for j, case in ledger.items():
        if case["wave"] != "H":
            continue
        name = case["function"]
        check(name in {"rotl", "shr", "gsm_L_asr"}, "unexpected function")
        for label in (["spec"] if name == "shr" else ["spec","totalize"]):
            expected = set()
            for side in ("left","right"):
                for way in ("forward","reverse"):
                    t = pairs.pop((j,side,label,way))
                    rev = way == "reverse"
                    ref = t["src" if rev else "tgt"]
                    expected.add(ref)
                    bad = rev and label == "totalize"
                    check(t["tgt" if rev else "src"] == bodies[j,side] and is_key(ref)
                          and t["status"] == ("different" if bad else "proved") and int(t["us"]) > 0
                          and int(t["corner"]) == int(bad and name == "gsm_L_asr"), "reference result")
                    c.update(spec=int(label == "spec"), totalize=int(not bad and label == "totalize"),
                             reverse_loss=int(bad), corner=int(t["corner"]))
            check(len(expected) == 1, "specification changed between runs")
    check(not pairs, "unmatched specification")
    return dict(c)


def compute():
    verify(ROOT, PIN)
    all_counts, all_eq = Counter(), []
    report = dict(body=checked_roundtrip())
    for wave in "FGH":
        record, eq = single(wave)
        all_counts.update(record)
        all_eq.extend(eq)
        report[wave] = dict(record)
    report["all"] = dict(all_counts, median=median(all_eq), minimum=min(all_eq), maximum=max(all_eq))
    return report


def table(report):
    lines = [r"\begin{tabular}{@{}lrrrrrrrr@{}}", r"\toprule",
             r"Group & New & Full & Pass & Rule & Hint & Base & Tight & Both \\", r"\midrule"]
    def one(label, d):
        return " & ".join([label]+[f"{d[k]:,}" for k in
            ("n","equations","full","generic","hint","base","tight","accepted")])+r" \\"
    for wave, label in zip("FGH", ("VI","VII","Suite"), strict=True):
        lines.append(one(label,report[wave]))
    lines.extend([r"\midrule",one("Total",report["all"]),r"\bottomrule",r"\end{tabular}"])
    return "\n".join(lines)+"\n"
