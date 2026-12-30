"""Post-hoc stress test of direct Clang -O2 on the originally selected whole bodies."""
from argparse import ArgumentParser
from collections import Counter, defaultdict
import csv
import json
import os
import re
from pathlib import Path
import subprocess

from .extract import CLANG, command, opt, lines, fingerprint, test_translation
from .fetch import load, HERE
from .ir import Skip, complete, functions
from .lower import lower, combined_width
from .typed import LLVM, check, statement


def read(path):
    return list(map(json.loads, path.read_text("utf8").splitlines()))


def case(row, before, after, original, lhs, rhs):
    if before.signature() != after.signature():
        raise Skip("signature_change")
    check(original["lhs"] == json.loads(json.dumps(lhs)), "changed source definition")
    check(lhs["inputs"] == rhs["inputs"] and lhs["result"][2] == rhs["result"][2],
          "different typed signature")
    w = combined_width(before, after)
    x, gx = lower(before, w)
    y, gy = lower(after, w)
    test_translation(before, x, gx, w)
    test_translation(after, y, gy, w)
    guards = [("lhs."+n, e) for n, e in gx]+[("rhs."+n, e) for n, e in gy]
    check(len(guards) == sum(len(op[3]) for r in (lhs, rhs) for op in r["ops"]), "lost flags")
    uid = row["id"]
    # Each body retains its original identifier, regardless of the new target.
    query = dict(id=uid, width=w, left=x, right=y, guards=guards, mutant_side="")
    typed = dict(id=uid, lhs=lhs, rhs=rhs, flags=len(guards))
    same = statement(original) == statement(typed)
    lshr = sum(op[0] == "lshr" for r in (lhs, rhs) for op in r["ops"])
    extra = dict(status="admitted", changed=int(before.canonical() != after.canonical() and x != y),
                 original_goal=int(same), flags=len(guards), lshr=lshr, width=w,
                 pair=fingerprint(w, x, y), query=fingerprint(w, x, y, guards))
    return query, typed, extra


def run(args):
    table = {x["id"]: x["args"] for x in load(HERE/("sources-"+args.wave+".json"))}
    previous = {q["id"]: q for q in read(args.direct/"terms.jsonl")}
    groups = defaultdict(list)
    for r in read(args.selection/"ledger.jsonl"):
        if r["kind"] == "whole" and r["decision"] == "keep":
            groups[r["project"], r["unit"]].append(r)
    check(set(previous) == {r["id"] for g in groups.values() for r in g}, "selection mismatch")
    env = ["--sysroot="+os.environ["SYSROOT"]] if os.getenv("SYSROOT") else []
    optimized = ["-O2"]+[s for s in CLANG if s not in ("-O0", "-Xclang", "-disable-O0-optnone")]
    rows, data, goals = [], [], []
    lib = LLVM()
    for (project, unit), cases in sorted(groups.items()):
        cwd = (args.sources/project).resolve()
        def compile_unit(flags):
            return command(["clang-18", *env, *flags, *table[project], unit, "-o", "-"], None, cwd)
        before = opt(compile_unit(CLANG), cwd, "mem2reg")
        raw = functions(before.decode())
        try:
            if args.retain:
                # A separate TU includes the same file and takes addresses.
                # No edits to upstream files. The addresses are never called.
                keep = []
                for i, e in enumerate(cases):
                    fn = e["function"]
                    check(re.fullmatch("[_A-Za-z][_A-Za-z0-9]*", fn), "C identifier")
                    keep.append(f"#undef {fn}\nstatic __typeof__(&{fn}) const mba_keep_{i} "
                                f"__attribute__((used)) = &{fn};")
                after = command(["clang-18", *env, *optimized, *table[project], "-include", unit,
                                 "-", "-o", "-"], ("\n".join(keep)+"\n").encode("ascii"), cwd)
                for i in range(len(keep)):
                    check(("@mba_keep_"+str(i)+" = ").encode() in after, "reference missing")
            else:
                after = compile_unit(optimized)
            new = functions(after.decode())
        except (Skip, subprocess.TimeoutExpired):
            rows.extend(dict(id=r["id"], status="compile_error") for r in cases)
            continue
        with lib.read(before) as a, lib.read(after) as b:
            for row in cases:
                name = row["function"]
                uid = row["id"]
                if name not in new:
                    rows.append(dict(id=uid, status="absent"))
                    continue
                try:
                    left, right = complete(raw[name]), complete(new[name])
                    query, goal, info = case(row, left, right, previous[uid], lib.function(a, name),
                                             lib.function(b, name))
                except Skip as exc:
                    rows.append(dict(id=uid, status="excluded_"+str(exc)))
                    continue
                rows.append(dict(id=uid, **info))
                data.append(query)
                goals.append(goal)
    args.output.mkdir(parents=True, exist_ok=False)
    lines(args.output/"terms.jsonl", goals)
    lines(args.output/"inputs.jsonl", data)
    lines(args.output/"comparison.jsonl", rows)
    print(args.wave, Counter((r["status"], r.get("changed"), r.get("original_goal")) for r in rows))


def publish(args):
    rows = read(args.output/"comparison.jsonl")
    solved = defaultdict(dict)
    results = read(args.output/"precision.jsonl") if any(t["status"] == "admitted" for t in rows) else []
    for r in results:
        check(r["n"] not in solved[r["id"]], "duplicate result")
        if r["status"] in (1, -1):
            check(r["python"] == r["js"] == 1, "consumer failure")
        solved[r["id"]][r["n"]] = r
    selected = {r["id"] for r in rows if r["status"] == "admitted"}
    check(set(solved) == selected, "incomplete run")
    for r in rows:
        if r["status"] != "admitted":
            continue
        group = solved[r["id"]]
        check(set(group) == set(range(1+r["flags"])), "missing guard")
        r.update(value=group[0]["status"], rule=group[0].get("rule", ""),
                 joint=int(all(g["status"] == 1 for g in group.values())),
                 guards_ok=sum(1 for i, g in group.items() if i and g["status"] == 1))
    with args.publish.open("x", encoding="ascii", newline="") as f:
        fields = ["id", "status", "changed", "original_goal", "lshr", "flags", "width",
                  "pair", "query", "value", "rule", "guards_ok", "joint"]
        writer = csv.DictWriter(f, fieldnames=fields, lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)
    print(args.wave, Counter((r["status"], r.get("value"), r.get("joint")) for r in rows))


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("wave", choices=("A", "B", "C"))
    ap.add_argument("sources", type=Path)
    ap.add_argument("selection", type=Path)
    ap.add_argument("direct", type=Path)
    ap.add_argument("output", type=Path)
    ap.add_argument("--publish", type=Path)
    ap.add_argument("--retain", action="store_true", help="Secondary C address-retention probe")
    args = ap.parse_args()
    (publish if args.publish else run)(args)


if __name__ == "__main__":
    main()
