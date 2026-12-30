"""After scoring, check each acyclic body against a re-emission of its saved query.

No upstream instruction from the body contributes to the regenerated side.
The isolated side preserves instruction text and block order, removing debug
attachments/comments, imposing the same noundef interface on both directions.
Store IR and diagnostics locally. Only hashes and outcomes leave the run folder.
"""
from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import csv
from hashlib import sha256
from pathlib import Path
import re

from . import cfg
from .alive import read, validate
from .extract import fingerprint
from .ir import BINARY, functions
from .typed import check

FIELDS = "id wave side module query kind src tgt status us".split()
KINDS = ("forward", "reverse", "output", "guard", "erase")
NAME = "roundtrip"


def interface(params, width):
    args = ", ".join(f"i{w} noundef {v}" for v, w in params)
    return f"define noundef i{width} @{NAME}({args}) {{"


def intrinsic_arity(op):
    if op in ("bswap", "bitreverse"):
        return 1
    if op in ("smin", "smax", "umin", "umax"):
        return 2
    check(op in ("fshl", "fshr"), "unexpected intrinsic")
    return 3


def module(lines):
    """Rebuild intrinsic declarations from the emitted calls."""
    text = "\n".join(lines+["}", ""])
    decls = sorted(set(re.findall(r"@(llvm\.[a-z]+\.i([0-9]+))\(", text)))
    for name, n in decls:
        count = intrinsic_arity(name.split(".")[1])
        args = ", ".join(["i"+n]*count)
        text += f"declare i{n} @{name}({args})\n"
    return text


def isolate(body, flow):
    text = module([interface(flow.inputs, flow.width), *body[2]])
    check(cfg.parse(functions(text)[NAME]).key() == flow.key(), "isolated body changed")
    return text


def emit(query, mode="plain"):
    """Encode an invalid return by immediate UB. The synthetic i1 shift is never emitted."""
    check(mode in ("plain", "output", "guard", "erase"), "unknown variant")
    n, val = query["ret"]
    params = [(f"%a{i}", w) for i, w in enumerate(query["widths"])]
    out = [interface(params, n), "entry:"]
    widths = dict(params)

    def typed(v, w):
        if v.startswith("%"):
            check(widths.get(v) == w, "bad operand")
        else:
            check(re.fullmatch(r"-?[0-9]+|true|false", v), "bad literal")
        return f"i{w} {v}"

    for i, (op, w, args, flags, dest) in enumerate(query["ops"][:-1]):
        check(not flags, "unexpected flag in totalization")
        operands = [typed(v, 1 if op == "select" and j == 0 else w) for j, v in enumerate(args)]
        if op in BINARY and len(args) == 2 and not dest:
            expr = f"{op} {operands[0]}, {args[1]}"
        elif op in ("trunc", "zext", "sext") and len(args) == 1 and dest:
            expr = f"{op} {operands[0]} to i{dest}"
        elif op.startswith("cmp_") and len(args) == 2 and dest == 1:
            expr = f"icmp {op[4:]} {operands[0]}, {args[1]}"
        elif op == "select" and len(args) == 3 and not dest:
            expr = "select "+", ".join(operands)
        elif op in ("fshl", "fshr", "bswap", "bitreverse", "smin", "smax", "umin", "umax"):
            check(len(args) == intrinsic_arity(op) and not dest, "intrinsic arity")
            expr = f"call i{w} @llvm.{op}.i{w}("+", ".join(operands)+")"
        else:
            raise ValueError("unhandled query operator")
        out.append(f"  %t{i} = {expr}")
        widths[f"%t{i}"] = dest or w
    marker = query["ops"][-1]
    bad = marker[2][1]
    check(marker == ["lshr", 1, ["0", bad], [], 0], "missing partial-domain marker")
    cond = typed(bad, 1)
    value = typed(val, n)
    if mode != "erase":
        labels = "good, label %bad" if mode == "guard" else "bad, label %good"
        out.extend([f"  br {cond}, label %{labels}", "bad:", "  unreachable", "good:"])
    if mode == "output":
        out.append(f"  %fault = xor {value}, 1")
        value = f"i{n} %fault"
    out.append("  ret "+value)
    return module(out)


def tasks(source, case, out, exe, logs, library):
    uid = case["id"]
    check(re.fullmatch("[0-9a-f]{64}", uid) and re.fullmatch("[0-9a-f]{64}", case["module"])
          and case["track"] in ("passes", "direct"), "bad identifier")
    check(fingerprint(case["left"], case["right"]) == case["pair"], "query drift")
    keys = []
    jobs = []
    for side, suffix, tag in [("left", "src", "src"), ("right", case["track"], "tgt")]:
        data = (source/"modules"/(case["module"]+"-"+suffix+".ll")).read_bytes()
        check(sha256(data).hexdigest() == case[tag], "module digest")
        body = functions(data.decode())[case["function"]]
        flow = cfg.parse(body)
        keys.append(flow.key())
        query = case[side]
        check(flow.key()[:2] == [query["widths"], query["ret"][0]], "different signature")
        base = uid+"-"+side+"-"
        ir = {"body": isolate(body, flow)}
        ir.update({k: emit(query, k) for k in ("plain", "output", "guard", "erase")})
        files = {}
        for k, text in ir.items():
            path = out/(base+k+".ll")
            path.write_bytes(text.encode("ascii"))
            files[k] = (path, sha256(path.read_bytes()).hexdigest())
        for method in KINDS:
            a, b = {"forward": ("body", "plain"), "reverse": ("plain", "body"),
                    "erase": ("erase", "body")}.get(method, ("body", method))
            src, ds = files[a]
            dst, dt = files[b]
            row = dict(id=uid, wave=case["wave"], side=side, module=case[tag],
                       query=case["pair"], kind=method)
            task = (base+method, NAME, src, dst, ds, dt), exe, logs, library, 10
            jobs.append((row, task))
    check(fingerprint(*keys) == case["graph"], "graph drift")
    return jobs


def run(opts):
    directory = opts.output.resolve()
    logs = directory/"logs"
    logs.mkdir(parents=True, exist_ok=False)
    jobs = []
    for d in opts.inputs:
        for entry in read(d/"inputs.jsonl"):
            jobs.extend(tasks(d, entry, directory, opts.alive.resolve(), logs, opts.library))
    check(jobs and len({t[0][0] for _, t in jobs}) == len(jobs), "empty or repeated case")
    with ProcessPoolExecutor(opts.jobs) as pool:
        counts = Counter()
        with (directory/"roundtrip.csv").open("x", encoding="ascii", newline="") as fp:
            w = csv.DictWriter(fp, fieldnames=FIELDS, lineterminator="\n")
            w.writeheader()
            for (row, _), result in zip(jobs, pool.map(validate, [t for _, t in jobs]), strict=True):
                result.pop("id")
                w.writerow(dict(row, **result))
                counts[row["kind"], result["status"]] += 1
                if sum(counts.values()) % 50 == 0:
                    print(sum(counts.values()), counts, flush=True)
        print(counts)


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("output", type=Path)
    ap.add_argument("inputs", type=Path, nargs="+")
    ap.add_argument("--alive", type=Path, required=True)
    ap.add_argument("--library", type=Path)
    ap.add_argument("--jobs", type=int, default=3)
    run(ap.parse_args())
