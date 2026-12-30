"""Independent whole-body signedness controls for the last project sample.

Choose before evaluation. Keep the exact same integer functions and change
one named LLVM opcode in place. Re-read both sides with the C API. Include
acyclic branches. The source may survive unchanged, disappear or change
under optimization. No extracted slice or address-retention wrapper.
"""
from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import csv
from hashlib import sha256
import os
from pathlib import Path
import re
import resource
import subprocess

from . import cfg
from .defined_cfg import lower
from .extract import command, fingerprint, lines, opt
from .fetch import HERE
from .ir import functions, need, project_source, Skip
from .path_study import EARLY, NAME, jobs, size
from .roundtrip import isolate, NAME as SYMBOL
from .typed import check, LLVM
from .whole import FLAGS

PINS = {
    "sources-I.json": "5ae1d3305cce151cbbbdace3a640c513f10bd32480c99151fb0e529666bba4ca",
    "prior-G.csv": "548532a257f01ffa2b364ddbeef4a1a311dcb2b72d1f34e9a1a3dc881f8f447b",
    "prior-H.csv": "1516d3327fe26b190d44b0e71009b05c7232c46b434c42f84a0097745bca3e3b",
    "prior-I.csv": "45fb80e654d8bcf43e797d2cf844a28ada779bd76ad1cbd8e1e6ac319c492aba",
}
UNITS = "d40981876cda40bcef91a8531856a4a8e45acaf5be6dd877bed6b71e48446e51"
FIELDS = ("id pair graph project unit file line function stage blocks instructions flags dynamic "
          "count_width inputs left_ops right_ops site module_digest src tgt decision eligible_trace").split()


def digest(data):
    return sha256(data).hexdigest()


def change(body, flow):
    """Mutate the first nonliteral lshr in the actual printed block order."""
    dst, op = next((name, z) for block in flow.blocks for name, z in block.ops
                   if z.op == "lshr" and z.args[1].startswith("%"))
    old = isolate(body, flow)
    pattern = "^"+re.escape(dst)+r" = lshr "
    new, count = re.subn(pattern, lambda _: dst+" = ashr ", old, flags=re.M)
    check(count == 1, "non-unique substitution")
    other = cfg.parse(functions(new)[SYMBOL])
    check(other.dynamic()+1 == flow.dynamic(), "site lost")
    return old, new, other, op.w


def site(left, right):
    # Totalization can introduce other shifts. Only recognize the actual
    # one-operator change when both lowered DAGs still have identical layout.
    if left["ret"] != right["ret"] or len(left["ops"]) != len(right["ops"]):
        return -1
    diff = [i for i, (a, b) in enumerate(zip(left["ops"], right["ops"], strict=True)) if a != b]
    if len(diff) != 1:
        return -1
    j = diff[0]
    a, b = left["ops"][j], right["ops"][j]
    return j if (a[0] == "lshr" and b == ["ashr", *a[1:]] and a[2][1].startswith("%")) else -1


def process(job):
    _, config, folder, unit, modules = job
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    root = folder/config["id"]
    stats = Counter()
    loc = dict(project=config["id"], unit=unit)
    info = dict(loc, sha256=digest((root/unit).read_bytes()), counts=stats)
    env = ["--sysroot="+os.environ["SYSROOT"]] if os.getenv("SYSROOT") else []
    lib, cases = LLVM(), []
    for stage in ("early", "optimized"):
        flags = ["-Xclang", "-disable-llvm-passes"] if stage == "early" else []
        try:
            ir = command(["clang-18", *env, *FLAGS, *flags, *config["args"], unit, "-o", "-"], None, root)
            if b"lshr " not in ir:
                stats[stage+"_compiled"] += 1
                continue
            ir = opt(ir, root, EARLY if stage == "early" else NAME)
            defs = functions(ir.decode())
        except (Skip, subprocess.TimeoutExpired):
            stats[stage+"_failed"] += 1
            continue
        stats[stage+"_compiled"] += 1
        checksum = digest(ir)
        with lib.read(ir) as mod:
            for name, body in defs.items():
                if not project_source(name, body[0]):
                    continue
                if not any(" = lshr " in s and ", %" in s for s in body[2]):
                    continue
                stats[stage+"_candidate"] += 1
                try:
                    original = cfg.parse(body)
                    need(original.dynamic(), "no_count")
                    left = lower(original)
                    src, tgt, mutant, width = change(body, original)
                    right = lower(mutant)
                except Skip as e:
                    stats[stage+"_excluded_"+str(e)] += 1
                    continue
                cfg.crosscheck(lib, mod, name, original)
                for text, flow in ((src, original), (tgt, mutant)):
                    with lib.read(text.encode()) as isolated:
                        cfg.crosscheck(lib, isolated, SYMBOL, flow)
                stats[stage+"_eligible"] += 1
                attrs = dict(loc, function=name, stage=stage, file=body[0][0], line=body[0][1])
                graph = fingerprint(original.key(), mutant.key())
                uid = fingerprint(attrs, graph)
                j = site(left, right)
                flags_count = sum(len(z.flags) for b in original.blocks for _, z in b.ops)
                for suffix, code in (("src", src), ("direct", tgt)):
                    (modules/(uid+"-"+suffix+".ll")).write_bytes(code.encode())
                cases.append(dict(attrs, id=uid, graph=graph, pair=fingerprint(left, right),
                                  blocks=len(original.blocks), instructions=size(original), flags=flags_count,
                                  dynamic=original.dynamic(), count_width=width, inputs=len(original.inputs),
                                  left_ops=len(left["ops"]), right_ops=len(right["ops"]), site=j,
                                  module_digest=checksum, src=digest(src.encode()), tgt=digest(tgt.encode()),
                                  left=left, right=right, eligible_trace=int(j >= 0 and len(left["ops"]) <= 48)))
    return info, cases


def select(data, prior):
    """One trial per symbol spelling and per ordered query. Prefer the early form."""
    keys, symbols = set(), set()
    def priority(r):
        return r["stage"] != "early", r["blocks"] == 1, fingerprint("body-v1", r["pair"]), r["id"]

    for r in sorted(data, key=priority):
        symbol = r["function"]
        q = r["pair"]
        reason = ("prior" if q in prior else "duplicate" if q in keys else
                  "symbol" if symbol in symbols else "cap" if len(keys) >= 96 else "keep")
        if reason == "keep":
            keys.add(q)
            symbols.add(symbol)
        r["decision"] = reason
    return sorted(data, key=lambda r: r["id"])


def run(args):
    prior = set()
    for name, expected in PINS.items():
        check(digest((HERE/name).read_bytes()) == expected, "protocol drift")
        if name.endswith(".csv"):
            with (HERE/name).open(encoding="ascii") as f:
                prior.update(r["pair"] for r in csv.DictReader(f) if r["stratum"] == "paths")
    for tool in ("clang-18", "opt-18"):
        check("18.1.3" in subprocess.check_output([tool, "--version"], text=True).splitlines()[0], tool)
    out = args.output.resolve()
    modules = out/"modules"
    modules.mkdir(parents=True, exist_ok=False)
    todo = list(jobs(args.root.resolve(), modules, "I"))
    names = "".join(c["id"]+"/"+n+"\n" for _, c, _, n, _ in todo)
    check(len(todo) == 1632 and digest(names.encode()) == UNITS, "prescribed file list")
    stats, units, data = Counter(), [], []
    with ProcessPoolExecutor(args.jobs) as pool:
        for i, (unit, rows) in enumerate(pool.map(process, todo), 1):
            units.append(unit)
            stats.update(unit["counts"])
            data.extend(rows)
            if i % 200 == 0:
                print(i, len(data), flush=True)
    check(len({r["id"] for r in data}) == len(data), "id collision")
    ledger = select(data, prior)
    kept = [dict(r, function=SYMBOL, track="direct", module=r["id"], wave="I")
            for r in ledger if r["decision"] == "keep"]
    sub = out/"minima"/"sign"
    sub.mkdir(parents=True, exist_ok=False)
    lines(out/"units.jsonl", units)
    lines(out/"ledger.jsonl", ({f: r[f] for f in FIELDS} for r in ledger))
    lines(out/"inputs.jsonl", kept)
    lines(sub/"inputs.jsonl", (r for r in kept if r["eligible_trace"]))
    print(stats)
    print(Counter((r["stage"], r["decision"]) for r in ledger))
    print(Counter((r["stage"], r["blocks"] > 1, r["eligible_trace"]) for r in kept))


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("root", type=Path)
    ap.add_argument("output", type=Path)
    ap.add_argument("--jobs", type=int, default=4)
    run(ap.parse_args())
