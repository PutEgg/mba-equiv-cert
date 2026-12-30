"""Changed complete functions containing a source dynamic lshr, with acyclic branches."""
from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import csv
from hashlib import sha256
import json
import os
from pathlib import Path
import resource
import subprocess

from . import cfg
from .alive import validate
from .defined_cfg import lower
from .extract import IN_PLACE, command, fingerprint, lines, opt
from .fetch import HERE, load
from .ir import functions, need, project_source, Skip
from .trace_proof import typed
from .typed import check, LLVM
from .whole import FLAGS

EARLY = "function(sroa,mem2reg,instnamer)"
NAME = "function(instnamer)"
FIELDS = ("id", "pair", "graph", "wave", "project", "unit", "function", "file", "line", "track",
          "blocks", "target_blocks", "dynamic", "target_dynamic", "inputs", "left_ops", "right_ops",
          "left_query", "right_query", "phi", "select", "flags", "src", "tgt", "module", "decision")


def file_digest(s):
    return sha256(s).hexdigest()


def size(flow):
    return sum(len(b.ops)+len(b.phi) for b in flow.blocks)


def run_unit(job, *, translate=lower):
    wave, job_cfg, folder, name, modules = job
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    project = job_cfg["id"]
    cwd = folder/project
    env = ["--sysroot="+os.environ["SYSROOT"]] if os.getenv("SYSROOT") else []
    counts, saved = Counter(units=1), []
    base = dict(wave=wave, project=project, unit=name)
    result = dict(base, sha256=file_digest((cwd/name).read_bytes()), counts=counts)
    key = fingerprint(wave, project, name)
    lib = LLVM()

    def compile_ir(early):
        flags = ["-Xclang", "-disable-llvm-passes"] if early else []
        return command(["clang-18", *env, *FLAGS, *flags, *job_cfg["args"], name, "-o", "-"], None, cwd)

    try:
        raw = compile_ir(True)
        counts["compiled"] = 1
    except (Skip, subprocess.TimeoutExpired):
        counts["failed"] = 1
        return result, []
    if b"lshr " not in raw:
        return result, []
    source = opt(raw, cwd, EARLY)
    defs = functions(source.decode())
    eligible = {}
    with lib.read(source) as mod:
        for fn, t in defs.items():
            if not project_source(fn, t[0]):
                continue
            if not any(" = lshr " in line and ", %" in line for line in t[2]):
                continue
            counts["candidate"] += 1
            try:
                a = cfg.parse(t)
                need(a.dynamic(), "no_count")
                left = translate(a)
            except Skip as e:
                counts["source_"+str(e)] += 1
                continue
            cfg.crosscheck(lib, mod, fn, a)
            counts["eligible"] += 1
            eligible[fn] = a, left
    if not eligible:
        return result, []
    digest = file_digest(source)
    for track in ("direct", "passes"):
        try:
            changed = compile_ir(False) if track == "direct" else opt(source, cwd, IN_PLACE)
            target = opt(changed, cwd, NAME)
        except (Skip, subprocess.TimeoutExpired):
            counts[track+"_failed"] = len(eligible)
            continue
        other = functions(target.decode())
        tg = file_digest(target)
        with lib.read(target) as mod:
            for fn, (a, left) in eligible.items():
                try:
                    need(fn in other, "absent")
                    b = cfg.parse(other[fn])
                    need(a.key()[:2] == b.key()[:2], "signature")
                    need(a.key() != b.key(), "same")
                    right = translate(b)
                    need(left != right, "same_query")
                except Skip as e:
                    counts[track+"_"+str(e)] += 1
                    continue
                cfg.crosscheck(lib, mod, fn, b)
                loc = dict(base, function=fn, file=defs[fn][0][0], line=defs[fn][0][1], track=track)
                pair = fingerprint(left, right)
                graph = fingerprint(a.key(), b.key())
                pair_flows = [a, b]
                blocks = [bb for c in pair_flows for bb in c.blocks]
                operations = [z for block in blocks for _, z in block.ops]
                info = dict(loc, id=fingerprint(loc, graph), graph=graph, pair=pair,
                            blocks=len(a.blocks), target_blocks=len(b.blocks), left_ops=size(a), right_ops=size(b),
                            left_query=len(left["ops"]), right_query=len(right["ops"]),
                            inputs=len(a.inputs), dynamic=a.dynamic(), target_dynamic=b.dynamic(),
                            phi=sum(len(block.phi) for block in blocks),
                            select=sum(z.op == "select" for z in operations), flags=sum(len(z.flags) for z in operations),
                            src=digest, tgt=tg, module=key, left=left, right=right)
                saved.append(info)
                counts[track+"_changed"] += 1
        if counts[track+"_changed"]:
            (modules/(key+"-"+track+".ll")).write_bytes(target)
    if saved:
        (modules/(key+"-src.ll")).write_bytes(source)
    return result, saved


def select(candidates, prior):
    seen = set()
    for x in sorted(candidates, key=lambda r: (r["track"] == "passes", r["id"])):
        u = x["pair"]
        x["decision"] = "prior" if u in prior else "duplicate" if u in seen else "keep"
        seen.add(u)
    return sorted(candidates, key=lambda r: r["id"])


def jobs(root, modules, waves):
    for wave in waves:
        for item in load(HERE/("sources-"+wave+".json")):
            base = root/("sources"+wave)
            folder = base/item["id"]
            check(folder.is_dir(), "missing source root")
            units = sorted({p.relative_to(folder).as_posix() for pattern in item["files"]
                            for p in folder.glob(pattern) if p.is_file() and p.suffix == ".c"})
            for name in units:
                yield wave, item, base, name, modules


def run(opts):
    destination = opts.output.resolve()
    modules = destination/"modules"
    modules.mkdir(parents=True, exist_ok=False)
    for tool in ("clang-18", "opt-18"):
        check("18.1.3" in subprocess.check_output([tool, "--version"], text=True).splitlines()[0], tool)
    inventory = list(jobs(opts.root.resolve(), modules, opts.waves))
    if opts.no_inline:
        inventory = [(w, dict(cfg, args=cfg["args"]+["-fno-inline"]), base, name, mods)
                     for w, cfg, base, name, mods in inventory]
    check(inventory, "no C translation units")
    totals, items, units = Counter(), [], []
    print("C units", len(inventory), flush=True)
    with ProcessPoolExecutor(opts.jobs) as pool:
        for j, (status, results) in enumerate(pool.map(run_unit, inventory), 1):
            units.append(status)
            totals.update(status["counts"])
            items.extend(results)
            if j % 400 == 0:
                print(j, len(items), flush=True)
    prior = set()
    for path in opts.exclude:
        with path.open(encoding="ascii") as fp:
            prior.update(r["pair"] for r in csv.DictReader(fp) if r.get("stratum", "paths") == "paths")
    data = select(items, prior)
    kept = [x for x in data if x["decision"] == "keep"]
    check(len({x["id"] for x in data}) == len(data), "id uniqueness")
    print(totals, flush=True)
    print(Counter((x["track"], x["decision"], x["blocks"] > 1) for x in data), flush=True)
    lines(destination/"units.jsonl", units)
    lines(destination/"ledger.jsonl", ({k: r[k] for k in FIELDS} for r in data))
    lines(destination/"inputs.jsonl", kept)
    lines(destination/"terms.jsonl", (dict(id=t["id"], flags=0, lhs=typed(t["left"]), rhs=typed(t["right"]))
                                     for t in kept))


def alive(options):
    directory = options.output.resolve()
    logs = directory/"logs"
    logs.mkdir(exist_ok=False)
    tasks = []
    for case in map(json.loads, (directory/"inputs.jsonl").read_text().splitlines()):
        prefix = str(directory/"modules"/case["module"])+"-"
        a, b = Path(prefix+"src.ll"), Path(prefix+case["track"]+".ll")
        check(file_digest(a.read_bytes()) == case["src"] and file_digest(b.read_bytes()) == case["tgt"],
              "module changed")
        claim = case["id"], case["function"], a, b, case["src"], case["tgt"]
        tasks.append((claim, options.alive.resolve(), logs, options.library))
    with ProcessPoolExecutor(options.jobs) as pool:
        report = list(pool.map(validate, tasks))
    lines(directory/"alive.jsonl", report)
    print("Alive2", Counter(r["status"] for r in report))


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("root", type=Path, help="containing sourcesA, sourcesB etc.")
    ap.add_argument("output", type=Path)
    ap.add_argument("--waves", default="ABCDEF")
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--exclude", type=Path, nargs="*", default=[])
    ap.add_argument("--no-inline", action="store_true", help="separate inlining sensitivity check")
    ap.add_argument("--alive", type=Path, help="Only check an existing selection with alive-tv.")
    ap.add_argument("--library", type=Path)
    args = ap.parse_args()
    (alive if args.alive else run)(args)
