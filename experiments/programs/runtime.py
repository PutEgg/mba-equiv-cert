"""Select one-count logical-right-shift opportunities before specialization."""
from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from dataclasses import replace
from hashlib import sha256
import json
import os
from pathlib import Path
import resource
import subprocess

from .extract import CLANG, command, opt, fingerprint, lines, select
from .fetch import load
from .ir import (ASSIGN, BINARY, Inst, Body, Skip, need, clone, complete, functions, parse_op,
                 project_source, segments)

SHIFTS = ("shl", "lshr", "ashr")
FUNNEL = ("fshl", "fshr")
FIELDS = ("id", "pair", "project", "unit", "file", "function", "line", "kind", "block", "root",
          "removed", "inputs", "left_ops", "right_ops", "parameter", "counts", "source_dynamic",
          "target_dynamic", "flags", "mixed", "commute", "decision")


def symbol(z):
    return z.op in (*SHIFTS, *FUNNEL) and z.args[-1].startswith("%")


def parameter(a):
    ids = {z.args[-1] for _, z in a.ops if symbol(z)}
    need(any(z.op == "lshr" and symbol(z) for _, z in a.ops), "no_runtime_lshr")
    need(len(ids) == 1, "several_counts")
    x = ids.pop()
    loc = {v: j for j, (v, _) in enumerate(a.params)}
    need(x in loc, "derived_count")
    return loc[x]


def cones(insts, stats):
    """Cut a shifted computation at the SSA word used as its runtime count."""
    for i, block in enumerate(segments(insts)):
        pool = {}
        for line in block:
            m = ASSIGN.fullmatch(line)
            if m and m[2].split()[0] in BINARY:
                try:
                    op = parse_op(m[2], True, runtime=True)
                    if op.w in (8, 16, 32, 64):
                        pool[m[1]] = op
                except Skip:
                    continue
        if not any(z.op == "lshr" and symbol(z) for z in pool.values()):
            continue
        used = {x for z in pool.values() for x in z.args}
        for root, op in pool.items():
            if root in used:
                continue
            # First find the dynamic shifts on data paths (not count paths).
            stack, reached, counts = [root], set(), set()
            while stack:
                p = stack.pop()
                if p not in pool or p in reached:
                    continue
                reached.add(p)
                z = pool[p]
                if symbol(z):
                    counts.add(z.args[1])
                    stack.append(z.args[0])
                else:
                    stack.extend(z.args)
            if not any(pool[p].op == "lshr" and symbol(pool[p]) for p in reached):
                continue
            stats["runtime_roots"] += 1
            if len(counts) != 1:
                stats["several_counts"] += 1
                continue
            # A count reused for arithmetic is cut at every occurrence.
            boundary = counts.pop()
            inputs, deps, stack = {}, set(), [root]
            while stack:
                x = stack.pop()
                if not x.startswith("%") or x in deps:
                    continue
                if x == boundary or x not in pool:
                    inputs[x] = op.w
                else:
                    deps.add(x)
                    stack.extend(reversed(pool[x].args))
            if not 2 <= len(deps) <= 40:
                stats["size"] += 1
                continue
            if not 1 <= len(inputs) <= 8:
                stats["arity"] += 1
                continue
            body = Body(list(inputs.items()), [(v, replace(z, flags=())) for v, z in pool.items()
                                               if v in deps], (op.w, root))
            try:
                parameter(body)
            except Skip:
                stats["no_data_shift"] += 1
                continue
            yield i, root, body, sum(len(pool[v].flags) for v in deps)


def wire(b):
    """Canonical topological coordinates, retaining the flags of both sides."""
    names = {name: "%a"+str(j) for j, (name, _) in enumerate(b.params)}
    ops = []
    for j, (target, z) in enumerate(b.ops):
        args = [names[t] if t.startswith("%") else str(int({"true": 1, "false": 0}.get(t, t)) % (1 << n))
                for t, n in zip(z.args, z.widths(), strict=True)]
        ops.append([z.op, z.w, args, list(z.flags), z.dest])
        names[target] = "%t"+str(j)
    n, x = b.ret
    ret = names[x] if x.startswith("%") else str(int({"true": 1, "false": 0}.get(x, x)) % (1 << n))
    return dict(widths=[w for _, w in b.params], ops=ops, ret=[n, ret])


def read(row):
    return Body([("%a"+str(i), n) for i, n in enumerate(row["widths"])],
                [("%t"+str(i), Inst(op, w, tuple(xs), tuple(fs), d))
                 for i, (op, w, xs, fs, d) in enumerate(row["ops"])], tuple(row["ret"]))


def candidate(info, a, b):
    need(a.signature() == b.signature(), "signature_change")
    need(a.canonical() != b.canonical(), "unchanged")
    j = parameter(a)
    x, y = wire(a), wire(b)
    ops = {z.op for t in (a, b) for _, z in t.ops}
    return dict(info, inputs=len(a.params), left_ops=len(a.ops), right_ops=len(b.ops),
                parameter=j, counts=a.params[j][1], pair=fingerprint(j, x, y),
                id=fingerprint(info, j, x, y), left=x, right=y,
                flags=sum(len(z.flags) for t in (a, b) for _, z in t.ops),
                mixed=int(bool(ops & {"add", "sub", "mul"})),
                commute=int(a.canonical(True) == b.canonical(True)),
                source_dynamic=sum(symbol(z) and z.op == "lshr" for _, z in a.ops),
                target_dynamic=sum(symbol(z) and z.op == "lshr" for _, z in b.ops))


def unit(job):
    entry, source, folder, sysroot = job
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    loc = dict(project=entry["id"], unit=source)
    stats, data = Counter(units=1), []
    evidence = dict(**loc, sha256=sha256((folder/source).read_bytes()).hexdigest(), counts=stats)
    flags = ["--sysroot="+sysroot] if sysroot else []
    try:
        text = command(["clang-18", *flags, *CLANG, *entry["args"], source, "-o", "-"], None, folder)
        before = opt(text, folder, "mem2reg")
        raw = functions(before.decode())
    except (Skip, subprocess.TimeoutExpired):
        stats["compile_failed"] += 1
        return evidence, data
    stats["compiled"] += 1
    whole, slices = [], []
    for name, f in raw.items():
        if not project_source(name, f[0], entry["id"] == "pilot"):
            continue
        stats["functions"] += 1
        tag = dict(loc, function=name, file=f[0][0], line=f[0][1])
        try:
            a = complete(f, runtime=True)
            parameter(a)
        except Skip as e:
            stats["body_"+str(e)] += 1
            for block, root, a, removed in cones(f[2], stats):
                slices.append((dict(tag, kind="slice", root=root, block=block, removed=removed), a))
        else:
            whole.append((dict(tag, kind="whole", root="", block=0, removed=0), a))
    stats.update(whole=len(whole), slice=len(slices))

    def compare(source_ir, batch, full):
        try:
            targets = functions(opt(source_ir, folder, "default<O2>").decode())
        except (Skip, subprocess.TimeoutExpired):
            stats["optimizer_failure"] += len(batch)
            return
        for i, (desc, lhs) in enumerate(batch):
            key = desc["function"] if full else "runtime"+str(i)
            try:
                need(key in targets, "removed")
                rhs = complete(targets[key], runtime=True)
                data.append(candidate(desc, lhs, rhs))
                stats["changed"] += 1
            except Skip as e:
                stats["excluded_"+str(e)] += 1

    if whole:
        if b"@mba_runtime_addresses" in before:
            raise ValueError("global collision")
        items = ", ".join("ptr @"+row["function"] for row, _ in whole)
        line = f"\n@mba_runtime_addresses = constant [{len(whole)} x ptr] [{items}]\n"
        compare(before+line.encode("ascii"), whole, True)
    for start in range(0, len(slices), 256):
        batch = slices[start:start+256]
        defs = [clone(a, "runtime"+str(i)) for i, (_, a) in enumerate(batch)]
        text = 'target triple = "x86_64-pc-linux-gnu"\n'+"".join(defs)
        compare(text.encode("ascii"), batch, False)
    return evidence, data


def extract(args):
    jobs = []
    for e in load(args.manifest):
        root = (args.sources/e["id"]).resolve()
        hits = sorted({p.relative_to(root).as_posix() for g in e["files"] for p in root.glob(g)
                       if p.is_file()})
        jobs.extend((e, x, root, os.getenv("SYSROOT")) for x in hits)
    for tool in ("clang-18", "opt-18"):
        need("18.1.3" in subprocess.check_output([tool, "--version"], text=True).splitlines()[0], "version")
    prior = {json.loads(r)["pair"] for f in args.exclude for r in f.read_text().splitlines()}
    stats, data = [], []
    with ProcessPoolExecutor(max_workers=args.jobs) as pool:
        for j, (u, rows) in enumerate(pool.map(unit, jobs), 1):
            stats.append(u)
            data.extend(rows)
            if j % 100 == 0:
                print(j, "of", len(jobs), len(data), flush=True)
    for r in data:
        r["left_lshr"] = r["source_dynamic"]
    data = select(data, prior)
    for r in data:
        del r["left_lshr"]
    out = args.output
    out.mkdir(parents=True, exist_ok=False)
    lines(out/"units.jsonl", stats)
    lines(out/"ledger.jsonl", ({k: r[k] for k in FIELDS} for r in data))
    lines(out/"inputs.jsonl", (r for r in data if r["decision"] == "keep"))
    print(sum((Counter(x["counts"]) for x in stats), Counter()))
    print(Counter((r["kind"], r["decision"]) for r in data))
    print(Counter(r["project"] for r in data if r["decision"] == "keep"))
    for name in ("ledger.jsonl", "inputs.jsonl"):
        print(name, sha256((out/name).read_bytes()).hexdigest())


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    for name in ("manifest", "sources", "output"):
        p.add_argument(name, type=Path)
    p.add_argument("--exclude", type=Path, action="append", default=[])
    p.add_argument("--jobs", type=int, default=4)
    extract(p.parse_args())
