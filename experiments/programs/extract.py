"""Construct the selection ledger without calling any equivalence solver."""
import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import random
import resource
import subprocess

from .fetch import load
from .ir import complete, functions, project_source, slices, clone, Skip, need
from .lower import combined_width, lower, concrete, mutate
from shiftcert.terms import evaluate, parse

CLANG = "-O0 -Xclang -disable-O0-optnone -fwrapv -femit-all-decls -fno-discard-value-names -fno-stack-protector -gline-tables-only -fdebug-compilation-dir=. -std=gnu11 -w -x c -S -emit-llvm".split()
IN_PLACE = "function(early-cse,instcombine<max-iterations=50>,reassociate,aggressive-instcombine,instcombine<max-iterations=50>,simplifycfg)"
ISOLATED = "default<O2>"
KEYS = ("project", "unit", "file", "line", "function", "kind", "block", "root", "removed",
        "left_ops", "right_ops", "width", "input_count", "left_lshr", "right_lshr",
        "source_ashr", "target_ashr", "mixed", "commute", "change", "flags",
        "pair", "id", "decision", "mutant_side")
RANDOM_SEED = "words-llvm18-2026-v1"


def fingerprint(*values):
    return hashlib.sha256(json.dumps(values, separators=(",", ":"), ensure_ascii=True,
                                     sort_keys=True).encode()).hexdigest()


def detail(body, op):
    return sum(z.op == op for _, z in body.ops)


def test_translation(unit, value, conditions, w):
    # Neither equality labels nor cross-side agreement enter selection.
    try:
        term = parse(value, w)
        guards = [parse(exp, w) for _, exp in conditions]
    except (ValueError, RecursionError) as e:
        raise Skip("parser_size") from e
    r = random.Random(29072)
    m = (1 << w)-1
    inputs = [[v]*len(unit.params) for v in (0, 1, m, m >> 1, 1 << (w-1), 0x5555555555555555 & m)]
    inputs += [[r.getrandbits(w) for _ in unit.params] for _ in range(14)]
    for p in inputs:
        env = {f"x{i}": x for i, x in enumerate(p)}
        want = concrete(unit, p)
        got = evaluate(term, env, w), [bool(evaluate(g, env, w)) for g in guards]
        if want != got:
            raise RuntimeError("IR interpreter disagrees with lowering")


def record(info, a, b, counts):
    need(a.signature() == b.signature(), "signature_change")
    w = combined_width(a, b)
    left, ga = lower(a, w)
    right, gb = lower(b, w)
    need("x" in left, "constant_source")
    change = a.canonical() != b.canonical()
    kind = info["kind"]
    if not change or left == right:
        counts[kind+("_collapsed" if change else "_unchanged")] += 1
        return None
    test_translation(a, left, ga, w)
    test_translation(b, right, gb, w)
    alt = mutate(a)
    side = "left" if alt else ""
    if not alt:
        alt = mutate(b)
        side = "right" if alt else ""
    mutant = ""
    if alt:
        try:
            mutant, gm = lower(alt, w)
            test_translation(alt, mutant, gm, w)
        except (Skip, ValueError, RecursionError):
            side = "failed"
            mutant = ""
    all_ops = {z.op for unit in (a, b) for _, z in unit.ops}
    mix = bool(all_ops & {"add", "sub", "mul"}) and bool(all_ops & {"and", "or", "xor", "lshr", "shl", "ashr"})
    guards = [(side_tag+"."+k, term) for side_tag, items in [("lhs", ga), ("rhs", gb)] for k, term in items]
    row = dict(info, width=w, input_count=len(a.params), left_ops=len(a.ops), right_ops=len(b.ops),
               left_lshr=detail(a, "lshr"), right_lshr=detail(b, "lshr"),
               source_ashr=detail(a, "ashr"), target_ashr=detail(b, "ashr"),
               commute=int(a.canonical(True) == b.canonical(True)), mixed=int(mix),
               flags=len(guards), change=1, pair=fingerprint(w, left, right),
               id=fingerprint(info, w, left, right, guards), left=left, right=right,
               guards=guards, mutant_side=side, mutant=mutant)
    counts[kind+"_changed"] += 1
    return row


def command(cmd, src, cwd):
    c = subprocess.run(cmd, cwd=cwd, input=src, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                       timeout=180, check=False)
    if c.returncode:
        raise Skip("compiler:"+c.stderr.decode(errors="replace")[:400])
    return c.stdout


def opt(src, where, passes):
    return command(["opt-18", "-S", "-passes="+passes, "-o", "-", "-"], src, where)


def unit(job):
    entry, source, folder, sysroot = job
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    location = dict(project=entry["id"], unit=source)
    counts = Counter(units=1)
    stats = dict(**location, sha256=hashlib.sha256((folder/source).read_bytes()).hexdigest(),
                 counts=counts, errors=[])
    rows = []
    flags = ["--sysroot="+sysroot] if sysroot else []
    try:
        ir = command(["clang-18", *flags, *CLANG, *entry["args"], source, "-o", "-"], None, folder)
        orig = opt(ir, folder, "mem2reg")
        raw = functions(orig.decode())
        counts["compiled"] += 1
    except (Skip, subprocess.TimeoutExpired) as e:
        stats["errors"].append(str(e)[:400])
        counts["compile_failed"] += 1
        return stats, rows

    clone_jobs = []
    full_jobs = []
    for name, f in raw.items():
        counts["emitted"] += 1
        origin = f[0]
        if not project_source(name, origin, entry["id"] == "pilot"):
            counts["nonproject"] += 1
            continue
        counts["functions"] += 1
        tag = dict(location, file=origin[0], line=origin[1], function=name)
        try:
            a = complete(f)
            need(a.ops, "empty_body")
        except Skip as e:
            counts["whole_source_"+str(e)] += 1
            for block, root, body, removed in slices(f[2], counts):
                meta = dict(tag, kind="slice", root=root, block=block, removed=removed)
                clone_jobs.append((meta, body))
                counts["slice_source"] += 1
        else:
            full_jobs.append((dict(tag, kind="whole", root="", block=0, removed=0), a))
            counts["whole_source"] += 1

    def process(info, a, target, name):
        try:
            need(name in target, "missing")
            b = complete(target[name])
            row = record(info, a, b, counts)
            if row is not None:
                rows.append(row)
        except Skip as e:
            counts[info["kind"]+"_excluded_"+str(e)] += 1

    if full_jobs:
        try:
            target = functions(opt(orig, folder, IN_PLACE).decode())
        except (Skip, subprocess.TimeoutExpired) as e:
            stats["errors"].append(str(e)[:400])
            counts["whole_optimizer_failure"] += len(full_jobs)
        else:
            for meta, a in full_jobs:
                process(meta, a, target, meta["function"])
    for start in range(0, len(clone_jobs), 256):
        part = clone_jobs[start:start+256]
        source_ir = 'target triple = "x86_64-pc-linux-gnu"\n' + "".join(
            clone(a, "slice"+str(i)) for i, (_, a) in enumerate(part))
        try:
            target = functions(opt(source_ir.encode(), folder, ISOLATED).decode())
        except (Skip, subprocess.TimeoutExpired) as e:
            stats["errors"].append(str(e)[:400])
            counts["slice_optimizer_failure"] += len(part)
            continue
        for i, (meta, a) in enumerate(part):
            process(meta, a, target, "slice"+str(i))
    return stats, rows

def lines(path, seq):
    with path.open("x", encoding="utf-8") as f:
        for r in seq:
            print(json.dumps(r, sort_keys=True, separators=(",", ":")), file=f)


def select(data, forbidden):
    seen = set()
    quotas = Counter()
    rank = lambda row: (int(row["kind"] == "slice"), fingerprint(RANDOM_SEED, row["pair"]), row["id"])
    for row in sorted(data, key=rank):
        key = row["pair"]
        group = (row["project"], bool(row["left_lshr"] or row["right_lshr"]))
        if key in forbidden:
            decision = "prior"
        elif key in seen:
            decision = "duplicate"
        elif row["kind"] == "slice" and quotas[group] >= 128:
            decision = "cap"
        else:
            decision = "keep"
            if row["kind"] == "slice":
                quotas[group] += 1
        seen.add(key)
        row["decision"] = decision
    return sorted(data, key=lambda r: r["id"])


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("manifest", type=Path)
    ap.add_argument("root", type=Path)
    ap.add_argument("output", type=Path)
    ap.add_argument("--exclude", type=Path, action="append", default=[], help="Prior ledgers")
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--sysroot", default=os.getenv("SYSROOT"))
    opts = ap.parse_args()
    jobs, missed = [], []
    entries = load(opts.manifest)
    if any(e["id"] != "pilot" for e in entries) and not opts.exclude:
        ap.error("pass --exclude pointing to at least the pilot ledger")
    for exe in ("clang-18", "opt-18"):
        banner = subprocess.check_output([exe, "--version"], text=True).splitlines()[0]
        if "18.1.3" not in banner:
            ap.error("need clang and opt 18.1.3")
    for row in entries:
        directory = (opts.root/row["id"]).resolve()
        sources = set()
        for p in row["files"]:
            hits = [x.relative_to(directory).as_posix() for x in directory.glob(p) if x.is_file()]
            if not hits:
                missed.append(dict(project=row["id"], pattern=p))
            sources.update(hits)
        jobs.extend((row, p, directory, opts.sysroot) for p in sorted(sources))
    opts.output.mkdir(parents=True, exist_ok=False)
    forbidden = {json.loads(l)["pair"] for p in opts.exclude for l in p.read_text().splitlines()}
    stats, rows = [], []
    with ProcessPoolExecutor(max_workers=opts.jobs) as pool:
        for i, (unit_stats, candidates) in enumerate(pool.map(unit, jobs)):
            stats.append(unit_stats)
            rows.extend(candidates)
            if (i+1) % 20 == 0:
                print(i+1, "of", len(jobs), "units", len(rows), "candidates", flush=True)
    data = select(rows, forbidden)
    lines(opts.output/"missing.jsonl", missed)
    lines(opts.output/"units.jsonl", stats)
    lines(opts.output/"ledger.jsonl", ({k: r[k] for k in KEYS} for r in data))
    lines(opts.output/"inputs.jsonl", (r for r in data if r["decision"] == "keep"))
    total = sum((Counter(x["counts"]) for x in stats), Counter())
    print(total)
    print("unmatched file patterns", len(missed))
    print(Counter((r["kind"], r["decision"]) for r in data))
    print(Counter((r["kind"], bool(r["left_lshr"] or r["right_lshr"]))
                  for r in data if r["decision"] == "keep"))
    for p in ("ledger.jsonl", "inputs.jsonl"):
        print(p, hashlib.sha256((opts.output/p).read_bytes()).hexdigest())


if __name__ == "__main__":
    main()
