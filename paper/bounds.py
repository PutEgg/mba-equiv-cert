"""Check exact failure-hit ranges, and the second run on the same suite."""
from collections import Counter

from holdout import EXP, check, is_key, join, rows
from validation import F, G, H, verify

ROOT = EXP/"bounds"
PIN = "0051dded1b4c4bcae19f6719fdb94718f89e05c0425037337ab5b79d4c37cb6a"


def interval(records, obs):
    c = Counter()
    for j, b in records.items():
        o = obs[j]
        k, lo, hi, hits, eq, hint, native = [int(b[x]) for x in
                                            ("k", "low", "high", "hits", "equations", "hint", "native")]
        ok = b["status"] == "verified"
        check(o["payload"] == b["payload"] and o["k"] == b["k"] and o["hits"] == b["hits"]
              and is_key(b["proof"]) and is_key(b["payload"]) and 0 <= lo <= hits <= hi <= k
              and eq == lo+k-hi and is_key(b["lean"]) == (eq > 0) and 0 <= int(b["refinements"]) <= k
              and hint in (0, 1) and native in (0, 1) and b["status"] in ("verified", "unproved"),
              "invalid hit bounds")
        c.update(total=1, verified=int(ok), unresolved=int(not ok))
        if ok:
            check(hi > 0, "failure has no attaining basis")
            c.update(terms=eq, native=native, hint=hint, refined=int(int(b["refinements"]) > 0),
                     proof=int(eq > 0), k=k, lower=lo, upper=hi, hits=hits, seen=int(hits > 0),
                     unavoidable=int(lo > 0), can_miss=int(lo == 0), all_fail=int(hi == k),
                     both=int(hi == k and lo == 0))
    return c


def sample(base, name, repeat=False):
    obs = base/"followup" if name == "F" else base
    labels = {r["id"]: r for r in rows(base/"defined.csv") if r["group"] == "control"}
    outcomes = join(obs/"observation.csv", labels)
    bad = {j for j, r in labels.items() if r["status"] in ("difference", "loss")}
    ranges = join((base if repeat else ROOT)/(name+".csv"), bad)
    check(all(outcomes[j]["method"] in {"solver", "neighbor"} for j in bad), "failure observation")
    result = interval(ranges, outcomes)
    check(result["total"] == result["verified"] == len(bad), "incomplete bound")
    return result, ranges


def replication(again, first):
    rep = ROOT/"repeat"
    files = rows(rep/"identity.csv")
    check(len(files) == 6 and {r["file"] for r in files} ==
          {d+"/"+name+".jsonl" for d in ("H/sign", "pathsH", "inlineH") for name in ("ledger", "inputs")}
          and all(is_key(r["first"]) and r["first"] == r["again"] for r in files), "changed sample")
    check(all(again[j][s] == first[j][s] for j in first
              for s in ("k", "low", "high", "equations", "proof")), "different attainable interval")
    linked = {t["id"] for t in rows(H/"sign/cases.csv")}
    out = Counter()
    for name, keys in (
          ("trace", ("status", "k", "rank", "log_card", "equations", "native")),
          ("defined", ("claim", "status", "native")),
          ("observation", ("method", "k", "new", "w", "log_card", "after")),
          ("word", ("status", "k", "new", "w", "log_card", "final", "native"))):
        old, repeat = [join(folder/(name+".csv"), linked) for folder in (H, rep)]
        if name == "trace":
            inputs = {uid: repeat[uid]["payload"] for uid in linked}
        for uid, a in old.items():
            b = repeat[uid]
            check(all(a[k] == b[k] for k in keys), "different repeated result")
            if name != "defined":
                check(b["payload"] == inputs[uid], "new points disagree")
            if name == "trace":
                out.update(n=1, changed=int(a["payload"] != b["payload"]))
            elif name == "observation":
                out.update(different=int(a["hits"] != b["hits"]),
                           flipped=int(bool(int(a["hits"])) != bool(int(b["hits"]))),
                           before=int(a["hits"]), after=int(b["hits"]))
            elif name == "word":
                out.update(intermediate=int(a["first"] != b["first"]))
    return dict(out)


def compute():
    verify(ROOT, PIN)
    counts, report = Counter(), {}
    for name, base in (("F", F), ("G", G), ("H", H)):
        r, original = sample(base, name)
        report[name] = dict(r)
        counts.update(r)
    report["all"] = dict(counts)
    _, repeat = sample(ROOT/"repeat", "H", True)
    report["repeat"] = replication(repeat, original)
    return report


def table(report):
    lines = [r"\begin{tabular}{@{}lrrrrrrrr@{}}", r"\toprule",
             r"Sample & Cases & Seen & Must & Either & Points & Low & Hits & High \\", r"\midrule"]
    for key, name in (("F", "VI"), ("G", "VII"), ("H", "Suite"), ("all", "Total")):
        if key == "all":
            lines.append(r"\midrule")
        row = report[key]
        lines.append(" & ".join([name]+[str(row[k]) for k in
                     ("verified","seen","unavoidable","both","k","lower","hits","upper")])+r" \\")
    return "\n".join(lines+[r"\bottomrule",r"\end{tabular}"])+"\n"
