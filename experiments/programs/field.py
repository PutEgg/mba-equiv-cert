"""Wave F. Unforced complete functions and a separate study of runtime counts.

There is no emit-all, address-taking wrapper or compilation of a cloned
slice. Controls are formed on ordinary optimized output only.
"""
from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import ctypes as C
import gzip
from hashlib import sha256
import json
import os
from pathlib import Path
import resource
import subprocess

from .extract import command, opt, fingerprint, record, KEYS, lines, IN_PLACE
from .fetch import load
from .ir import (ASSIGN, Body, Skip, complete, functions, lit, need,
                 parse_op, project_source, segments)
from .runtime import symbol, FIELDS
from .typed import LLVM, check
from .whole import FLAGS, PASSES, crosscheck, prior_keys
from .whole_counts import EXTRA, count_plan, packaged, signed_variant

SEED = "mba-ordinary-function-v1"
GROUPS = ("literal", "runtime", "sign")
LIMIT = 96
EXTRA_F = ("dependencies", "shifts", "coordinates")


def properties(b):
    deps = {name: {name} for name, _ in b.params}
    coord = set()
    words = set()
    total = 0
    for s, op in b.ops:
        deps[s] = set().union(*(deps.get(v, set()) for v in op.args))
        if symbol(op):
            total += 1
            coord.update(deps[op.args[-1]])
            words.add(op.args[-1])
    return dict(dependencies=len(coord), shifts=total, coordinates=len(words))


def contexts(instructions, stats):
    """Maximal acyclic same-block computations ending at parsed integer roots."""
    for i, segment in enumerate(segments(instructions)):
        pool = {}
        for s in segment:
            m = ASSIGN.fullmatch(s)
            if not m:
                continue
            try:
                z = parse_op(m[2], runtime=True)
            except Skip:
                continue
            pool[m[1]] = z
        relevant = {s for s, z in pool.items() if z.op == "lshr" and symbol(z)}
        stats["dynamic_sites"] += len(relevant)
        if not relevant:
            continue
        consumed = {v for z in pool.values() for v in z.args}
        for root in pool:
            if root in consumed:
                continue
            inside, inputs = set(), {}
            stack = [(root, pool[root].result)]
            while stack:
                v, n = stack.pop()
                if v in inside or not v.startswith("%"):
                    continue
                if v in pool:
                    inside.add(v)
                    u = pool[v]
                    stack.extend(reversed(list(zip(u.args, u.widths(), strict=True))))
                else:
                    check(inputs.setdefault(v, n) == n, "inconsistent external width")
            if not relevant.intersection(inside):
                continue
            stats["roots"] += 1
            if not 2 <= len(inside) <= 40:
                stats["context_size"] += 1
                continue
            if not 1 <= len(inputs) <= 8:
                stats["context_arity"] += 1
                continue
            names = list(inputs)+list(inside)
            if any(x[1:].isdigit() for x in names):
                stats["context_unnamed"] += 1
                continue
            ops = [(s, z) for s, z in pool.items() if s in inside]
            yield i, root, Body(list(inputs.items()), ops, (pool[root].result, root))


def verify_context(lib, module, name, body):
    """Independently check all slice operations against named C API values."""
    following = lib.so.LLVMGetNextBasicBlock
    following.restype, following.argtypes = C.c_void_p, [C.c_void_p]
    fn = lib.GetNamedFunction(module, name.encode())
    check(fn, "missing function in C API")
    bb = lib.GetFirstBasicBlock(fn)
    needed = dict(body.ops)
    code = {8: "add", 10: "sub", 12: "mul", 20: "shl", 21: "lshr", 22: "ashr", 23: "and",
            24: "or", 25: "xor", 30: "trunc", 31: "zext", 32: "sext", 42: "icmp",
            45: "call", 46: "select"}
    order = []

    def label(v):
        size = C.c_size_t()
        word = lib.GetValueName2(v, C.byref(size))
        return word.decode("utf8", "replace") if word else ""

    while bb:
        item = lib.GetFirstInstruction(bb)
        while item:
            inst = item
            item = lib.GetNextInstruction(inst)
            s = "%"+label(inst)
            if s not in needed:
                continue
            z = needed[s]
            order.append(s)
            op = code[lib.GetInstructionOpcode(inst)]
            arity = lib.GetNumArgOperands(inst) if op == "call" else lib.GetNumOperands(inst)
            pre = []
            if op in ("add", "sub", "mul", "shl"):
                if lib.GetNSW(inst):
                    pre.append("nsw")
                if lib.GetNUW(inst):
                    pre.append("nuw")
            if op in ("lshr", "ashr") and lib.GetExact(inst):
                pre.append("exact")
            if op == "or" and lib.GetIsDisjoint(inst):
                pre.append("disjoint")
            if op == "zext" and lib.GetNNeg(inst):
                pre.append("nneg")
            if op == "call":
                check(label(lib.GetCalledValue(inst)) == "llvm."+z.op+".i"+str(z.w), "intrinsic")
            elif op == "icmp":
                pred = lib.GetICmpPredicate(inst)
                check(32 <= pred <= 41, "invalid comparison")
                op = "cmp_"+("eq", "ne", "ugt", "uge", "ult", "ule", "sgt", "sge", "slt", "sle")[pred-32]
                check(op == z.op, "predicate")
            else:
                check(op == z.op, "operation")
            check(arity == len(z.args) and lib.width(inst) == z.result and sorted(pre) == sorted(z.flags),
                  "result type, arity or flag")
            for j, (arg, w) in enumerate(zip(z.args, z.widths(), strict=True)):
                v = lib.GetOperand(inst, j)
                check(lib.width(v) == w, "operand width")
                if arg.startswith("%"):
                    check("%"+label(v) == arg, "operand name")
                else:
                    check(lib.IsAConstantInt(v) and lib.ConstIntGetZExtValue(v) == lit(arg, w),
                          "constant value")
        bb = following(bb)
    check(order == list(needed), "missing named instruction")


def unit(job):
    cfg, file, root, sysroot = job
    loc = dict(project=cfg["id"], unit=file)
    stats, out, errors = Counter(units=1), [], []
    info = dict(loc, sha256=sha256((root/file).read_bytes()).hexdigest(), counts=stats)
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    prefix = ["--sysroot="+sysroot] if sysroot else []

    def compile_ir(early):
        extra = ["-Xclang", "-disable-llvm-passes"] if early else []
        data = command(["clang-18", *prefix, *FLAGS, *extra, *cfg["args"], file, "-o", "-"], None, root)
        return opt(data, root, PASSES) if early else data

    def failed(label, exc):
        errors.append(dict(loc, step=label, message=str(exc)[:320]))
        stats[label+"_failed"] += 1

    def meta(n, source, tag):
        return dict(loc, function=n, file=source[0][0], line=source[0][1], kind="whole",
                    block=0, root="", removed=0, track=tag)

    lib = LLVM()
    try:
        normal = compile_ir(False)
        targets = functions(normal.decode())
    except (Skip, subprocess.TimeoutExpired) as exc:
        failed("ordinary", exc)
        normal, targets = None, {}
    else:
        stats["ordinary"] += 1
        # Typed controls come only from unmodified -O2 output.
        # Give slot-numbered SSA values names so both readers can agree on
        # boundary operands. Keep the ordinary module for the driver pairs.
        named = opt(normal, root, "function(instnamer)")
        named_functions = functions(named.decode())
        check(named_functions.keys() == targets.keys(), "naming changed definitions")
        with lib.read(named) as mod:
            for name, src in named_functions.items():
                if not project_source(name, src[0]):
                    continue
                stats["optimized_definitions"] += 1
                try:
                    body = complete(src, runtime=True)
                    need(any(z.op == "lshr" and symbol(z) for _, z in body.ops), "no_site")
                except Skip:
                    parts = contexts(src[2], stats)
                    whole = False
                else:
                    parts = [(0, "", body)]
                    whole = True
                    stats["dynamic_complete"] += 1
                for block, root_name, a in parts:
                    tag = meta(name, src, "optimized")
                    if whole:
                        crosscheck(a, lib.function(mod, name, runtime=True))
                    else:
                        tag.update(kind="slice", block=block, root=root_name)
                        verify_context(lib, mod, name, a)
                    plan = count_plan(a)
                    b = signed_variant(a, plan["site"])
                    r = packaged(tag, a, b, plan)
                    r.update(properties(a))
                    out.append(("sign", r))
                    stats["contexts"] += 1

    try:
        early = compile_ir(True)
        defs = functions(early.decode())
    except (Skip, subprocess.TimeoutExpired) as exc:
        failed("early", exc)
        return info, out, errors
    stats["early"] += 1
    eligible = {}
    for name, src in defs.items():
        if not project_source(name, src[0]):
            continue
        stats["definitions"] += 1
        try:
            a = complete(src, runtime=True)
            need(a.ops, "empty")
            plan = count_plan(a)
        except Skip as exc:
            stats["excluded_"+str(exc)] += 1
            continue
        eligible[name] = (a, plan)
        stats["source_"+plan["mode"]] += 1
    if not eligible:
        return info, out, errors
    stages = []
    if normal:
        stages.append(("direct", normal, targets))
    try:
        local = opt(early, root, IN_PLACE)
        stages.append(("passes", local, functions(local.decode())))
    except (Skip, subprocess.TimeoutExpired) as exc:
        failed("passes", exc)
    with lib.read(early) as left:
        for tag, result, bodies in stages:
            with lib.read(result) as right:
                for name, (a, plan) in eligible.items():
                    details = meta(name, defs[name], tag)
                    stats[tag+"_pairs"] += 1
                    try:
                        need(name in bodies, "absent")
                        b = complete(bodies[name], runtime=True)
                        need(a.signature() == b.signature(), "signature")
                        need(a.canonical() != b.canonical(), "unchanged")
                        if plan["mode"] == "literal":
                            need(not any(symbol(z) for _, z in b.ops), "new_count")
                            r = record(details, a, b, stats)
                            need(r is not None, "collapsed")
                            group = "literal"
                        else:
                            r = packaged(details, a, b, plan)
                            r.update(properties(a))
                            group = "runtime"
                    except Skip as exc:
                        stats[tag+"_skip_"+str(exc)] += 1
                        continue
                    x, y = lib.function(left, name, runtime=True), lib.function(right, name, runtime=True)
                    crosscheck(a, x)
                    crosscheck(b, y)
                    r["terms"] = dict(id=r["id"], lhs=x, rhs=y, flags=r["flags"])
                    out.append((group, r))
                    stats[tag+"_changed_"+group] += 1
    return info, out, errors

def prior(study, pilot):
    result = prior_keys(study/"results")
    for name in GROUPS:
        with gzip.open(study/"holdout-E"/name/"ledger.jsonl.gz") as z:
            result[name].update(json.loads(t)["pair"] for t in z)
    if not pilot:
        with (study/"prior-F.csv").open(encoding="ascii") as f:
            for row in f:
                group, key = row.strip().split(",")
                if group != "stratum":
                    result[group].add(key)
    return result


def rank(data, before, group):
    seen, used = set(), Counter()

    def order(r):
        return (r["track"] == "passes", r["kind"] == "slice", r.get("dependencies", 0) < 2,
                fingerprint(SEED, r["pair"]), r["id"])

    number = 0
    for r in sorted(data, key=order):
        k = r["pair"]
        if k in before:
            reason = "prior"
        elif k in seen:
            reason = "duplicate"
        elif group == "sign" and (number >= LIMIT or used[r["project"]] >= 12):
            reason = "cap"
        else:
            reason = "keep"
            number += 1
            used[r["project"]] += 1
        seen.add(k)
        r["decision"] = reason
    return sorted(data, key=lambda r: r["id"])


def extract(opts):
    for program in ("clang-18", "opt-18"):
        check("18.1.3" in subprocess.check_output([program, "--version"], text=True).splitlines()[0],
              "incorrect compiler")
    exclude = prior(opts.study, opts.pilot)
    jobs, absent = [], []
    for cfg in load(opts.manifest):
        root = (opts.sources/cfg["id"]).resolve()
        files = set()
        for pattern in cfg["files"]:
            matches = {p.relative_to(root).as_posix() for p in root.glob(pattern) if p.is_file()}
            if not matches:
                absent.append(dict(project=cfg["id"], pattern=pattern))
            files.update(matches)
        for name in sorted(files):
            jobs.append((cfg, name, root, os.getenv("SYSROOT")))
    location = opts.output
    location.mkdir(exist_ok=False, parents=True)
    counts, failures = [], []
    candidates = {t: [] for t in GROUPS}
    with ProcessPoolExecutor(opts.jobs) as pool:
        for i, (metadata, records, logs) in enumerate(pool.map(unit, jobs), 1):
            counts.append(metadata)
            failures.extend(logs)
            for group, row in records:
                candidates[group].append(row)
            if i % 40 == 0:
                print("processed", i, {k: len(v) for k, v in candidates.items()}, flush=True)
    lines(location/"missing.jsonl", absent)
    lines(location/"units.jsonl", counts)
    lines(location/"diagnostics.jsonl", failures)
    print(sum((Counter(x["counts"]) for x in counts), Counter()), flush=True)
    for k in GROUPS:
        folder = location/k
        folder.mkdir()
        data = rank(candidates[k], exclude[k], k)
        check(len(data) == len({r["id"] for r in data}), "id collision")
        keys = (*KEYS, "track") if k == "literal" else (*FIELDS, *EXTRA, *EXTRA_F)
        lines(folder/"ledger.jsonl", ({name: r[name] for name in keys} for r in data))
        kept = [r for r in data if r["decision"] == "keep"]
        if k != "sign":
            lines(folder/"terms.jsonl", (r.pop("terms") for r in kept))
        lines(folder/"inputs.jsonl", kept)
        print(k, Counter((r["track"], r["decision"]) for r in data))
        print(k, Counter((r["project"], r.get("mode", "")) for r in kept))
        print(sha256((folder/"ledger.jsonl").read_bytes()).hexdigest(), flush=True)


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    for label in ("manifest", "sources", "study", "output"):
        ap.add_argument(label, type=Path)
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--pilot", action="store_true", help="Omit additional F pilot exclusions")
    extract(ap.parse_args())
