"""Post-hoc algebraic specifications for the three retained suite comparisons.

Supply an independently written specification directly to Alive2. No
re-emitted operation, validity predicate or sample point occurs on this side.
Also test totalization of each partial specification, in both directions.
"""
from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import csv
from hashlib import sha256
from pathlib import Path

from .alive import read, validate
from .roundtrip import NAME, interface, module
from .typed import check

FIELDS = "id side kind direction src tgt status us".split()
SPECS = {"rotl": "partial", "shr": "total", "gsm_L_asr": "partial"}


def reference(symbol, totalized=False):
    check(symbol in SPECS and not (totalized and SPECS[symbol] == "total"), "unknown specification")
    if symbol in ("rotl", "shr"):
        lines = [interface([("%x", 32), ("%s", 32), ("%unused", 32)], 32), "entry:",
                 "%m = and i32 %s, 63"]
        if symbol == "rotl":
            # A single funnel operation, with a separate domain test.
            if not totalized:
                lines += ["%z = sub i32 %m, 1", "%ok = icmp ult i32 %z, 31",
                          "br i1 %ok, label %good, label %bad", "bad:", "unreachable", "good:"]
            lines += ["%v = call i32 @llvm.fshl.i32(i32 %x, i32 %x, i32 %m)", "ret i32 %v"]
        else:
            # The zero-filled high half handles all counts 32 through 63.
            lines += ["%wide = zext i32 %x to i64", "%k = zext i32 %m to i64",
                      "%q = lshr i64 %wide, %k", "%v = trunc i64 %q to i32", "ret i32 %v"]
    else:
        lines = [interface([("%x", 64), ("%s", 32)], 64), "entry:"]
        if not totalized:
            lines += ["%bottom = icmp eq i64 %x, -9223372036854775808", "%zero = icmp eq i32 %s, 0",
                      "%excluded = and i1 %bottom, %zero",
                      "br i1 %excluded, label %bad, label %good", "bad:", "unreachable", "good:"]
        # Shift toward zero via arithmetic shift with a nonnegative bias.
        # Every intermediate shift count lies in [0,31], even on unused arms.
        lines += ["%r = and i32 %s, 31", "%u = sub i32 0, %s", "%l = and i32 %u, 31",
                  "%rc = zext i32 %r to i64", "%lc = zext i32 %l to i64",
                  "%p = shl i64 1, %rc", "%delta = sub i64 %p, 1",
                  "%sign = ashr i64 %x, 63", "%bias = and i64 %delta, %sign",
                  "%sum = add i64 %x, %bias", "%q = ashr i64 %sum, %rc",
                  "%prod = shl i64 %x, %lc", "%neg = icmp slt i32 %s, 0",
                  "%mid = select i1 %neg, i64 %prod, i64 %q", "%lo = icmp sle i32 %s, -32",
                  "%v = select i1 %lo, i64 0, i64 %mid", "%hi = icmp sge i32 %s, 32",
                  "%out = select i1 %hi, i64 %sign, i64 %v", "ret i64 %out"]
    return module(lines)


def jobs(args, out, logs):
    with (args.bodies/"roundtrip.csv").open(encoding="ascii") as fp:
        pinned = {(t["id"], t["side"]): t["src"] for t in csv.DictReader(fp)
                  if t["kind"] == "forward" and t["wave"] == "H"}
    cases = read(args.paths/"inputs.jsonl")
    check(Counter(t["function"] for t in cases) == Counter(SPECS.keys()), "unexpected suite functions")
    for t in cases:
        uid, symbol = t["id"], t["function"]
        for total in ([False] if SPECS[symbol] == "total" else [False, True]):
            kind = "totalize" if total else "spec"
            data = reference(symbol, total).encode("ascii")
            ref = out/(uid+"-"+kind+".ll")
            ref.write_bytes(data)
            for side in ("left", "right"):
                body = args.bodies.resolve()/(uid+"-"+side+"-body.ll")
                check(sha256(body.read_bytes()).hexdigest() == pinned[uid, side], "isolated body")
                for direct in ("forward", "reverse"):
                    a, b = (body, ref) if direct == "forward" else (ref, body)
                    row = dict(id=uid, side=side, kind=kind, direction=direct)
                    label = "-".join(row.values())
                    task = label, NAME, a, b, sha256(a.read_bytes()).hexdigest(), sha256(b.read_bytes()).hexdigest()
                    yield row, (task, args.alive.resolve(), logs, args.library, 10)


def run(args):
    out = args.output.resolve()
    logs = out/"logs"
    logs.mkdir(parents=True, exist_ok=False)
    work = list(jobs(args, out, logs))
    statuses = Counter()
    with ProcessPoolExecutor(args.jobs) as pool:
        with (out/"spec.csv").open("x", encoding="ascii", newline="") as fp:
            tab = csv.DictWriter(fp, fieldnames=FIELDS, lineterminator="\n")
            tab.writeheader()
            for (row, _), r in zip(work, pool.map(validate, [t for _, t in work]), strict=True):
                print(r.pop("id")[:8], row["side"], row["kind"], row["direction"], r["status"], flush=True)
                tab.writerow(dict(row, **r))
                statuses[row["kind"], row["direction"], r["status"]] += 1
    print(statuses)


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    for key in ("paths", "bodies", "output"):
        ap.add_argument(key, type=Path)
    ap.add_argument("--alive", type=Path, required=True)
    ap.add_argument("--library", type=Path)
    ap.add_argument("--jobs", type=int, default=3)
    run(ap.parse_args())
