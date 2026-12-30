"""Construct a complete-body-only holdout using paired Clang driver invocations."""
from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import csv
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import resource
import subprocess

from .extract import CLANG, KEYS, RANDOM_SEED, command, fingerprint, lines, opt, record
from .fetch import load
from .ir import complete, functions, project_source, Skip, need
from .runtime import FIELDS, symbol, wire
from .typed import LLVM, check
from .whole_counts import count_plan, packaged, signed_variant, EXTRA

FLAGS = ["-O2"]+[v for v in CLANG if v not in (
    "-O0", "-Xclang", "-disable-O0-optnone", "-femit-all-decls")]
PASSES = "function(sroa,mem2reg,simplifycfg)"
STRATA = ("literal", "runtime", "sign")


def crosscheck(body, term):
    """Compare all instructions, operands, return and flags of two readers."""
    def ref(t):
        tag, i, _ = t
        return {"x": "%a", "v": "%t", "k": ""}[tag]+str(i)

    data = wire(body)
    check(data["widths"] == term["inputs"], "inputs")
    check(data["ret"] == [term["result"][2], ref(term["result"])], "return")
    for step, op in zip(data["ops"], term["ops"], strict=True):
        name, width, operands, flags, dest = step
        actual, n, args, flags2 = op
        check(name.removeprefix("cmp_") == actual and n == (dest or width), "opcode or width")
        check(operands == list(map(ref, args)), "operands")
        check([a[2] for a in args] == ([1, width, width] if name == "select"
                                       else [width]*len(args)), "operand width")
        check(sorted(flags) == sorted(flags2), "flags")


def wrapper(names):
    keep = []
    for i, name in enumerate(names):
        need(re.fullmatch(r"[A-Za-z_][A-Za-z_0-9]*", name), "identifier")
        keep.append(f"#undef {name}\nstatic __typeof__(&{name}) const mba_hold_{i} "
                    f"__attribute__((used)) = &{name};")
    return ("\n".join(keep)+"\n").encode("ascii")


def unit(job):
    entry, source, folder, sysroot = job
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    stats = Counter(units=1)
    loc = dict(project=entry["id"], unit=source)
    details = dict(loc, sha256=hashlib.sha256((folder/source).read_bytes()).hexdigest(), counts=stats)
    rows = []
    errors = []
    flags = ["--sysroot="+sysroot] if sysroot else []

    def compile_ir(early=False, inventory=False, retained=None):
        pre = ["-Xclang", "-disable-llvm-passes"] if early else []
        emit = ["-femit-all-decls"] if inventory else []
        args = ["-include", source, "-"] if retained else [source]
        src = wrapper(retained) if retained else None
        ir = command(["clang-18", *flags, *FLAGS, *pre, *emit, *entry["args"], *args,
                      "-o", "-"], src, folder)
        if retained:
            for i in range(len(retained)):
                need(("@mba_hold_"+str(i)+" = ").encode() in ir, "missing_address")
        if early:
            ir = opt(ir, folder, PASSES)
        return ir, functions(ir.decode())

    def failed(label, exc):
        errors.append(dict(loc, step=label, message=str(exc)[:450]))
        stats[label+"_failed"] += 1

    try:
        inv, all_functions = compile_ir(early=True, inventory=True)
    except (Skip, subprocess.TimeoutExpired) as e:
        failed("inventory", e)
        return details, rows, errors
    stats["compiled"] += 1
    eligible = {}
    for name, f in all_functions.items():
        if not project_source(name, f[0]):
            continue
        stats["definitions"] += 1
        try:
            a = complete(f, runtime=True)
            need(a.ops, "empty")
            plan = count_plan(a)
        except Skip as e:
            stats["source_"+str(e)] += 1
            continue
        stats["admitted_"+plan["mode"]] += 1
        info = dict(loc, function=name, file=f[0][0], line=f[0][1],
                    kind="whole", block=0, root="", removed=0)
        eligible[name] = a, plan, info
    if not eligible:
        return details, rows, errors

    lib = LLVM()

    def add(stratum, r, x, y):
        check(r["flags"] == sum(len(z[3]) for t in (x, y) for z in t["ops"]), "guard count")
        r["terms"] = dict(id=r["id"], lhs=x, rhs=y, flags=r["flags"])
        rows.append((stratum, r))

    # This source-only control remains eligible even if actual optimization fails.
    if any(plan["site"] >= 0 for _, plan, _ in eligible.values()):
        with lib.read(inv) as mod:
            for name, (a, plan, info) in eligible.items():
                i = plan["site"]
                if i < 0:
                    continue
                b = signed_variant(a, i)
                x = lib.function(mod, name, runtime=True)
                crosscheck(a, x)
                ops = list(x["ops"])
                ops[i] = ("ashr", *ops[i][1:])
                y = dict(x, ops=ops)
                crosscheck(b, y)
                add("sign", packaged(dict(info, track="inventory"), a, b, plan), x, y)
                stats["controls"] += 1

    def compare(keys, track, pre, post):
        before, source_defs = pre
        after, target_defs = post
        with lib.read(before) as m, lib.read(after) as n:
            for name in keys:
                a, plan, info = eligible[name]
                tag = dict(info, track=track)
                stats[track+"_attempts"] += 1
                try:
                    need(name in source_defs and name in target_defs, "absent")
                    left = complete(source_defs[name], runtime=True)
                    need(wire(a) == wire(left), "different_input")
                    b = complete(target_defs[name], runtime=True)
                    need(left.signature() == b.signature(), "signature")
                    need(left.canonical() != b.canonical(), "unchanged")
                    if plan["mode"] == "literal":
                        need(not any(symbol(t) for _, t in b.ops), "runtime_target")
                        r = record(tag, left, b, stats)
                        need(r is not None, "collapsed")
                        stratum = "literal"
                    else:
                        r = packaged(tag, left, b, plan)
                        stratum = "runtime"
                except Skip as e:
                    stats[track+"_excluded_"+str(e)] += 1
                    continue
                x = lib.function(m, name, runtime=True)
                y = lib.function(n, name, runtime=True)
                crosscheck(left, x)
                crosscheck(b, y)
                add(stratum, r, x, y)
                stats[track+"_"+stratum] += 1

    try:
        target = compile_ir()
    except (Skip, subprocess.TimeoutExpired) as e:
        failed("target", e)
        stats["lost_target"] += len(eligible)
        return details, rows, errors
    normal = sorted(set(eligible) & target[1].keys())
    absent = sorted(set(eligible) - target[1].keys())
    stats["emitted"] += len(normal)
    stats["absent"] += len(absent)
    if normal:
        try:
            direct = compile_ir(early=True)
        except (Skip, subprocess.TimeoutExpired) as e:
            failed("early", e)
            stats["lost_early"] += len(normal)
        else:
            compare(normal, "direct", direct, target)
    if absent:
        try:
            orig = compile_ir(early=True, retained=absent)
            new = compile_ir(retained=absent)
        except (Skip, subprocess.TimeoutExpired) as e:
            failed("retained", e)
            stats["lost_retained"] += len(absent)
        else:
            compare(absent, "retained", orig, new)
    return details, rows, errors


def rank(data, prior):
    seen = set()
    for r in sorted(data, key=lambda q: (int(q["track"] == "retained"),
                                         fingerprint(RANDOM_SEED, q["pair"]), q["id"])):
        key = r["pair"]
        r["decision"] = ("prior" if key in prior else "duplicate" if key in seen else "keep")
        seen.add(key)
    return sorted(data, key=lambda q: q["id"])


def prior_keys(root):
    exclude = {s: set() for s in STRATA}
    for w in ("pilot", "A", "recovery", "B", "recovery-B", "C", "D", "recovery-D"):
        with gzip.open(root/w/"ledger.jsonl.gz", "rt", encoding="utf8") as f:
            exclude["literal"].update(json.loads(line)["pair"] for line in f)
    for w in ("pilot", "A", "B", "C", "D"):
        with (root/"runtime"/w/"ledger.csv").open(newline="", encoding="utf8") as f:
            exclude["runtime"].update(row["pair"] for row in csv.DictReader(f))
    with (Path(__file__).with_name("prior-E.csv")).open(newline="", encoding="ascii") as f:
        for row in csv.DictReader(f):
            exclude[row["stratum"]].add(row["pair"])
    return exclude


def extract(args):
    for exe in ("clang-18", "opt-18"):
        need("18.1.3" in subprocess.check_output([exe, "--version"], text=True).splitlines()[0], "version")
    excluded = prior_keys(args.prior)
    jobs, missing = [], []
    for entry in load(args.manifest):
        folder = (args.sources/entry["id"]).resolve()
        paths = set()
        for pattern in entry["files"]:
            hits = {p.relative_to(folder).as_posix() for p in folder.glob(pattern) if p.is_file()}
            if not hits:
                missing.append(dict(project=entry["id"], pattern=pattern))
            paths.update(hits)
        jobs.extend((entry, x, folder, os.getenv("SYSROOT")) for x in sorted(paths))
    root = args.output
    root.mkdir(parents=True, exist_ok=False)
    units, diagnostics = [], []
    candidates = {s: [] for s in STRATA}
    with ProcessPoolExecutor(max_workers=args.jobs) as pool:
        for i, (summary, rows, errors) in enumerate(pool.map(unit, jobs), 1):
            units.append(summary)
            diagnostics.extend(errors)
            for s, r in rows:
                candidates[s].append(r)
            if i % 100 == 0:
                print(i, len(jobs), {s: len(v) for s, v in candidates.items()}, flush=True)
    lines(root/"missing.jsonl", missing)
    lines(root/"units.jsonl", units)
    lines(root/"diagnostics.jsonl", diagnostics)
    print(sum((Counter(u["counts"]) for u in units), Counter()))
    for s in STRATA:
        folder = root/s
        folder.mkdir()
        data = rank(candidates[s], excluded[s])
        keys = (*KEYS, "track") if s == "literal" else (*FIELDS, *EXTRA)
        lines(folder/"ledger.jsonl", ({k: r[k] for k in keys} for r in data))
        kept = [r for r in data if r["decision"] == "keep"]
        lines(folder/"terms.jsonl", (r.pop("terms") for r in kept))
        lines(folder/"inputs.jsonl", kept)
        if s != "literal":
            lines(folder/"split.jsonl", (r for r in kept if r["mode"] != "general"))
        print(s, Counter((r["track"], r["decision"]) for r in data))
        print(Counter((r["project"], r.get("mode", "")) for r in kept))
        for name in ("ledger.jsonl", "inputs.jsonl", "terms.jsonl"):
            print(s, name, hashlib.sha256((folder/name).read_bytes()).hexdigest())


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("manifest", "sources", "prior", "output"):
        parser.add_argument(name, type=Path)
    parser.add_argument("--jobs", type=int, default=4)
    extract(parser.parse_args())
