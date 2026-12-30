"""Export E to a separate, hash-indexed numeric and provenance supplement."""
from argparse import ArgumentParser
import csv
import gzip
import json
from pathlib import Path
import re

from .extract import KEYS, fingerprint
from .fetch import HERE, load
from .publish import (read, write, outcomes, lean, digest, check_sha, integers, require,
                      safe_name, index)
from .runtime import FIELDS
from .whole_counts import EXTRA


def census(root, sources, out, manifest):
    projects = {e["id"]: e["rev"] for e in load(manifest)}
    if sources:
        archives = read(sources/"archives.jsonl")
        require(len(archives) == len(projects) and {a["project"] for a in archives} == set(projects), "archives")
        for a in archives:
            require(a["rev"] == projects[a["project"]], "wrong revision")
            check_sha(a["sha256"])
            integers(a["files"])
        write(out, "archives", ["project", "rev", "files", "sha256"], archives)
    units = read(root/"units.jsonl")
    fields = ("project", "unit", "sha256")
    labels = sorted(set().union(*(r["counts"] for r in units)))
    require(all(re.fullmatch(r"[a-z_0-9]+", x) for x in labels), "invalid count label")
    data = []
    for r in units:
        require(r["project"] in projects, "wrong project")
        safe_name(r["unit"])
        check_sha(r["sha256"])
        integers(*r["counts"].values())
        data.append({k: r[k] for k in fields} | {k: r["counts"].get(k, 0) for k in labels})
    write(out, "units", [*fields, *labels], data)
    missing = [] if manifest.name == "sources-I.json" else read(root/"missing.jsonl")
    for r in missing:
        require(r["project"] in projects, "unrecognized project")
        safe_name(r["pattern"])
    write(out, "missing", ["project", "pattern"], missing)


def skeleton(data):
    """Erase literal values, retain widths and the complete operand graph."""
    def ref(arg):
        t, i, w = arg
        return [t, None if t == "k" else i, w]
    return [data["inputs"], [[op, w, list(map(ref, xs)), sorted(fs)] for op, w, xs, fs in data["ops"]],
            ref(data["result"])]


def ledger(group, src, dst, *, extra=(), controls=False):
    dst.mkdir()
    fields = (*KEYS, "track") if group == "literal" else (*FIELDS, *EXTRA, *extra)
    file = src/"ledger.jsonl"
    rows = read(file)
    text = {"project", "unit", "file", "function", "kind", "root", "pair", "id",
            "decision", "track", "mode", "mutant_side"}
    kinds = {"whole", "slice"} if controls else {"whole"}
    for r in rows:
        require(set(r) == set(fields) and r["kind"] in kinds, "unexpected ledger field")
        for k in fields:
            if k in text:
                safe_name(r[k])
            elif k == "parameter":
                integers(r[k]+2)
            else:
                integers(r[k])
        check_sha(r["id"], r["pair"])
    with (dst/"ledger.jsonl.gz").open("xb") as f:
        with gzip.GzipFile(filename="", fileobj=f, mode="wb", mtime=0) as z:
            z.write(file.read_bytes())
    kept = [r for r in rows if r["decision"] == "keep"]
    write(dst, "cases", fields, kept)
    inputs = read(src/"inputs.jsonl")
    if controls:
        from .trace_proof import typed
        goals = [dict(id=t["id"], flags=sum(len(z[3]) for side in ("left", "right") for z in t[side]["ops"]),
                      lhs=typed(t["left"]), rhs=typed(t["right"])) for t in inputs]
    else:
        goals = read(src/"terms.jsonl")
    for r, t, q in zip(kept, inputs, goals, strict=True):
        require(r == {k: t[k] for k in fields}, "ledger mismatch")
        require(r["id"] == q["id"] and r["flags"] == q["flags"], "goal mismatch")
        key = r["width" if group == "literal" else "parameter"]
        require(r["pair"] == fingerprint(key, t["left"], t["right"]), "directed pair")
    shapes = [dict(id=t["id"], shape=fingerprint(skeleton(t["lhs"]), skeleton(t["rhs"])))
              for t in goals]
    write(dst, "shapes", ["id", "shape"], shapes)
    return dict(candidates=len(rows), selected=len(kept), ledger=digest(file),
                inputs=digest(src/"inputs.jsonl"), goals="" if controls else digest(src/"terms.jsonl"))


def clean_row(row, columns):
    clean = {}
    for name in columns:
        value = row[name]
        if name in ("src", "tgt", "id", "sha256", "payload", "query", "hash"):
            check_sha(value)
        elif name == "proof":
            if value:
                check_sha(value)
        elif name in ("kind", "rule", "reason", "mutant_reason", "group", "method", "status") and \
                type(value) is str:
            require(re.fullmatch(r"[a-z0-9_-]*", value), "unrecognized label")
        else:
            require(type(value) in (str, int) and re.fullmatch(r"-?[0-9]+", str(value)), name)
        clean[name] = value
    return clean


def numeric(folder, tag, cols, rows):
    fields = cols.split()
    write(folder, tag, fields, (clean_row(r, fields) for r in rows))


def follow(folder, tag, cols, path):
    with path.open("r", encoding="ascii", newline="") as f:
        numeric(folder, tag, cols, csv.DictReader(f))


def dynamic(src, dst, runtime):
    numeric(dst, "full", "id status reason us nodes order split proof python js", read(src/"full/status.jsonl"))
    numeric(dst, "solver", "id status live live_us unequal unequal_us unsafe unsafe_us",
            read(src/"full/z3.jsonl"))
    cols = "id value value_us guard guard_us"+(" mutant mutant_us" if runtime else "")
    numeric(dst, "bounded", cols+" joint reason mutant_reason", read(src/"split/status.jsonl"))
    numeric(dst, "bounded_solver", cols, read(src/"split/z3.jsonl"))
    numeric(dst, "branches", "id kind k n query status rule proof", read(src/"split/checks.jsonl"))


def main():
    ap = ArgumentParser(description=__doc__)
    for name in ("sources", "selection", "assisted", "domain", "alive", "output"):
        ap.add_argument(name, type=Path)
    args = ap.parse_args()
    root, out = args.selection, args.output
    out.mkdir(parents=True, exist_ok=False)
    census(root, args.sources, out, HERE/"sources-E.json")
    report = {}
    for name in ("literal", "runtime", "sign"):
        report[name] = ledger(name, root/name, out/name)
        if name != "literal":
            dynamic(root/name, out/name, name == "runtime")
    report["literal"]["tasks"] = outcomes(out/"literal", root/"literal", root/"measure",
                                           root/"window", root/"projection", root/"links.jsonl")
    lean(out/"literal", (root/"typed", root/"typed/second"))
    lean(out/"runtime", (root/"typed-runtime",))
    follow(out, "values", "id method nodes hash us", args.assisted/"values.csv")
    follow(out, "typed", "id method native hash", args.assisted/"typed.csv")
    follow(out, "domain", "group id size split site proof payload us python_us node_us",
           args.domain/"domain.csv")
    for tag in ("alive", "alive180", "alive480"):
        if (args.alive/(tag+".csv")).is_file():
            with (args.alive/(tag+".csv")).open(encoding="ascii", newline="") as f:
                rows = list(csv.DictReader(f))
            for r in rows:
                if r["status"] == "check":
                    log = (args.alive/(r["id"]+"-180.txt")).read_text()
                    require("memout" in log and "1 failed-to-prove" in log, "inspect validator error")
                    r["status"] = "memout"
            numeric(out, tag, "id src tgt status us", rows)
    (out/"summary.json").write_bytes((json.dumps(report, sort_keys=True, indent=2)+"\n").encode())
    index(out)
    print("recorded", {k: d["selected"] for k, d in report.items()}, digest(out/"SHA256SUMS"))


if __name__ == "__main__":
    main()
