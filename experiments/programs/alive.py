"""Independent post-hoc Alive2 check on Clang output, including original attributes.

Recompile exactly the selected E and F configurations. Preserve source and target
modules locally. Pass the full modules to alive-tv, selecting one named
definition at a time. The verifier receives no terms from a translator.
"""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from concurrent.futures import ProcessPoolExecutor
from hashlib import sha256
import csv
import json
import os
from pathlib import Path
import re
import resource
import subprocess
import time

from .extract import command, opt, fingerprint, IN_PLACE
from .fetch import load
from .ir import functions, complete, project_source, Skip
from .typed import check, LLVM
from .whole import FLAGS, PASSES, wrapper, count_plan


def read(path):
    return list(map(json.loads, path.read_text("utf8").splitlines()))


def emit(job):
    folder, config, directory, unit, track, selected, raw = job
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    root = directory/config["id"]
    prefix = ["--sysroot="+os.environ["SYSROOT"]] if os.getenv("SYSROOT") else []
    before = ["-Xclang", "-disable-llvm-passes"]

    def build(early, names=None, inventory=False, cleanup=True):
        opts = before if early else []
        opts = [*opts, "-femit-all-decls"] if inventory else opts
        args = ["-include", unit, "-"] if names else [unit]
        data = command(["clang-18", *prefix, *FLAGS, *opts, *config["args"], *args,
                        "-o", "-"], wrapper(names) if names else None, root)
        return opt(data, root, PASSES) if early and cleanup else data

    check(track in ('retained', 'direct', 'passes'), 'unknown target')
    target = build(False) if track != 'passes' else None
    names = []
    if track == "retained":
        symbols = functions(target.decode())
        for name, f in functions(build(True, inventory=True).decode()).items():
            if name in symbols or not project_source(name, f[0]):
                continue
            try:
                a = complete(f, runtime=True)
                count_plan(a)
            except Skip:
                continue
            if a.ops:
                names.append(name)
        names.sort()
        check(names, "missing retention set")
        target = build(False, names)
    uncleaned = build(True, names, cleanup=False)
    original = opt(uncleaned, root, PASSES)
    if track == "passes":
        target = opt(original, root, IN_PLACE)
    if raw == "stack":
        # Alive2 v19 rejects MD_tbaa. Remove this attachment from stack
        # loads/stores in the source only, leaving every instruction present.
        source_ir = re.sub(rb"(?m)^([ \t]+(?:%[-0-9a-zA-Z._]+ = load |store )[^\n\"]*?), !tbaa ![0-9]+(?=,|$)",
                           rb"\1", uncleaned)
    elif raw == "ssa":
        source_ir = opt(uncleaned, root, "function(sroa,mem2reg)")
    else:
        source_ir = uncleaned if raw == "raw" else original
    counts = {}
    lib = LLVM()
    with lib.read(uncleaned) as un, lib.read(target) as dst:
        for case, _ in selected:
            name = case["function"]
            pair = []
            for module in (un, dst):
                f = lib.GetNamedFunction(module, name.encode())
                check(f, "missing function")
                pair.append(lib.CountBasicBlocks(f))
            check(pair[0] > 0 and pair[1] == 1, "empty source or target with control flow")
            counts[case["id"]] = pair
    tasks = []
    key = fingerprint(config["id"], unit, track)
    src, dst = folder/(key+"-left.ll"), folder/(key+"-right.ll")
    for path, data in ((src, source_ir), (dst, target)):
        if path.exists():
            check(path.read_bytes() == data, "recompiled module changed")
        else:
            path.write_bytes(data)
    digest = (sha256(source_ir).hexdigest(), sha256(target).hexdigest())
    with lib.read(original) as a, lib.read(target) as b:
        for case, goal in selected:
            name = case["function"]
            check(all(json.loads(json.dumps(lib.function(module, name, runtime=True))) == goal[side]
                      for module, side in ((a, "lhs"), (b, "rhs"))), "changed typed function")
            tasks.append((case["id"], name, src, dst, *digest))
    return tasks, counts


def validate(task):
    (uid, name, source, target, s, t), executable, folder, libdir, *extension = task
    seconds = extension[0] if extension else 10
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    env = dict(os.environ)
    if libdir:
        env["LD_LIBRARY_PATH"] = str(libdir)+":"+env.get("LD_LIBRARY_PATH", "")
    cmd = [str(executable), "--func="+name, "--fail-src-ub", "--smt-to="+str(1000*seconds),
           *(["--smt-max-mem=4096"] if seconds == 480 else []),
           str(source), str(target)]
    start = time.perf_counter_ns()
    try:
        p = subprocess.run(cmd, text=True, encoding="utf-8", errors="replace", env=env,
                           capture_output=True, timeout={10: 90, 180: 560, 480: 1000}[seconds], cwd=folder)
        report = p.stdout+"\n"+p.stderr
        ok = re.search(r"Summary:\s+1 correct transformations\s+0 incorrect transformations"
                       r"\s+0 failed-to-prove transformations\s+0 Alive2 errors", report)
        status = ("proved" if p.returncode == 0 and ok and
                  report.count("Transformation seems to be correct!") == 1 and
                  report.count("@"+name+"(") >= 2 else
                  "different" if re.search(r"\b1 incorrect transformations", report) else
                  "memout" if "memout" in report else
                  "unknown" if "1 failed-to-prove transformations" in report else "error")
    except subprocess.TimeoutExpired:
        report, status = "process timeout", "timeout"
    us = (time.perf_counter_ns()-start)//1000
    (folder/(uid+".txt")).write_text(report, encoding="utf8")
    return dict(id=uid, src=s, tgt=t, status=status, us=us)


def retry(opts):
    """Repeat only unresolved cases with an explicitly different resource policy."""
    seconds = opts.retry
    folder = opts.output.resolve()
    first = "alive" if seconds == 180 else "alive180"
    with (folder/(first+".csv")).open(encoding="ascii", newline="") as f:
        tasks = [t for t in csv.DictReader(f) if t["status"] != "proved"]
    names = {v["id"]: v["function"] for k in ("literal", "runtime")
             for v in read(opts.selection/k/"inputs.jsonl")}
    files = {sha256(f.read_bytes()).hexdigest(): f for f in (folder/"modules").glob("*.ll")}
    logs = folder/("logs-"+str(seconds))
    logs.mkdir(exist_ok=False)
    jobs = []
    for r in tasks:
        uid, s, t = r["id"], r["src"], r["tgt"]
        q = uid, names[uid], files[s], files[t], s, t
        jobs.append((q, opts.validator.resolve(), logs, opts.library, seconds))
    with (folder/("alive"+str(seconds)+".csv")).open("x", encoding="ascii", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=["id", "src", "tgt", "status", "us"], lineterminator="\n")
        writer.writeheader()
        with ProcessPoolExecutor(opts.jobs) as pool:
            for r in pool.map(validate, jobs):
                writer.writerow(r)
                print(r["id"][:8], seconds, r["status"], flush=True)


def run(opts):
    definitions = {t["id"]: t for t in load(opts.manifest)}
    by_unit = defaultdict(list)
    for k in ("literal", "runtime"):
        terms = {t["id"]: t for t in read(opts.selection/k/"terms.jsonl")}
        for case in read(opts.selection/k/"inputs.jsonl"):
            by_unit[case["project"], case["unit"], case["track"]].append((case, terms.pop(case["id"])))
        check(not terms, "unmatched selection")
    out = opts.output.resolve()
    ir = out/"modules"
    ir.mkdir(exist_ok=True, parents=True)
    logs = out/"logs"
    logs.mkdir(exist_ok=False)
    jobs = [(ir, definitions[p], opts.sources.resolve(), u, t, cases, opts.raw)
            for (p, u, t), cases in sorted(by_unit.items())]
    tasks = []
    blocks = {}
    print(len(jobs), "compilation pairs", flush=True)
    with ProcessPoolExecutor(opts.jobs) as pool:
        for i, (cases, counts) in enumerate(pool.map(emit, jobs), 1):
            blocks.update(counts)
            tasks.extend((case, opts.validator.resolve(), logs, opts.library) for case in cases)
            if i % 20 == 0:
                print("typed and rechecked", i, len(tasks), flush=True)
    print("checks", len(tasks), Counter(x for x, _ in blocks.values()), flush=True)
    if opts.raw:
        with (out/"blocks.csv").open("x", encoding="ascii", newline="") as f:
            writer = csv.writer(f, lineterminator="\n")
            writer.writerow(["id", "raw", "target"])
            writer.writerows((uid, *pair) for uid, pair in sorted(blocks.items()))
    stats = Counter()
    with (out/"alive.csv").open("x", encoding="ascii", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=["id", "src", "tgt", "status", "us"], lineterminator="\n")
        writer.writeheader()
        with ProcessPoolExecutor(opts.jobs) as pool:
            for i, r in enumerate(pool.map(validate, tasks), 1):
                writer.writerow(r)
                stats[r["status"]] += 1
                if i % 50 == 0:
                    f.flush()
                    print(i, stats, flush=True)
    print(stats)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for label in ("manifest", "sources", "selection", "validator", "output"):
        parser.add_argument(label, type=Path)
    parser.add_argument("--library", type=Path, help="Optional shared-library directory for alive-tv")
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--retry", type=int, choices=(180, 480))
    parser.add_argument("--raw", nargs="?", const="raw", choices=("raw", "stack", "ssa"),
                        help="Follow-up sources with control flow before simplifycfg. "
                        "Use raw for the untouched Clang output, stack to omit load/store TBAA, "
                        "or ssa for SROA and promotion.")
    args = parser.parse_args()
    (retry if args.retry else run)(args)
