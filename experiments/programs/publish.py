"""Export source coordinates, hashes and numeric results. No expressions or build logs."""
from argparse import ArgumentParser
import csv
import gzip
from hashlib import sha256
import json
from pathlib import Path, PurePosixPath
import re

from .extract import KEYS, fingerprint
from .fetch import HERE, load
from .run import METHODS, NEW, tasks

ALL = (*METHODS, "extended", "precision")
CERTIFIED = (*NEW, "extended", "precision")
WAVES = ("pilot", "A", "recovery", "B", "recovery-B", "C", "D", "recovery-D")
PRIMARY = dict(pilot="", A="shift", B="extended", C="precision", D="precision")


def require(ok, cause):
    if not ok:
        raise ValueError(cause)


def read(file):
    return list(map(json.loads, file.read_text("utf8").splitlines()))


def digest(file):
    return sha256(file.read_bytes()).hexdigest()


def check_sha(*values):
    require(all(re.fullmatch("[a-f0-9]{64}", x) for x in values), "SHA-256")


def safe_name(s):
    require(re.fullmatch(r"[a-zA-Z0-9_./%$*+-]*", s) and not PurePosixPath(s).is_absolute()
            and ".." not in PurePosixPath(s).parts, "not a public coordinate")


def integers(*items):
    require(all(type(x) is int and x >= 0 for x in items), "numeric field")


def write(folder, name, fields, rows):
    with (folder/(name+".csv")).open("x", encoding="ascii", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=fields, lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)


def sources(dest, directory, archive, label):
    base = {"recovery": "A", "recovery-B": "B", "recovery-D": "D"}.get(label, label)
    projects = {e["id"]: e["rev"] for e in load(HERE/("sources-"+base+".json"))}
    if label in PRIMARY:
        records = []
        for a in read(archive):
            if a["project"] not in projects:
                continue
            require(a["rev"] == projects[a["project"]], "wrong archive version")
            check_sha(a["sha256"])
            integers(a["files"])
            records.append(a)
        require(sorted(projects) == sorted(a["project"] for a in records), "archives")
        write(dest, "archives", ["project", "rev", "files", "sha256"], records)
    units = read(directory/"units.jsonl")
    labels = ["project", "unit", "sha256"]
    counters = sorted({k for u in units for k in u["counts"]})
    require(all(re.fullmatch("[a-z0-9_]+", k) for k in counters), "counter name")
    rows = []
    for row in units:
        require(row["project"] in projects, "unknown project")
        safe_name(row["unit"])
        check_sha(row["sha256"])
        integers(*row["counts"].values())
        rows.append({k: row[k] for k in labels} | {k: row["counts"].get(k, 0) for k in counters})
    write(dest, "units", labels+counters, rows)
    gone = directory/"missing.jsonl"
    missing = read(gone) if gone.exists() else []
    for r in missing:
        require(r["project"] in projects, "project")
        safe_name(r["pattern"])
    write(dest, "missing", ["project", "pattern"], missing)
    meta = directory/"ledger.jsonl"
    candidates = read(meta)
    text = {"project", "unit", "file", "function", "kind", "root", "pair", "id", "mutant_side", "decision"}
    for c in candidates:
        require(set(c) == set(KEYS) and c["project"] in projects, "candidate columns")
        check_sha(c["id"], c["pair"])
        for name in text:
            safe_name(c[name])
        integers(*(c[k] for k in set(KEYS)-text))
    # Store the exact ledger bytes so a local rebuild can be compared before solving.
    with (dest/"ledger.jsonl.gz").open("xb") as out:
        with gzip.GzipFile(filename="", fileobj=out, mode="wb", mtime=0) as z:
            z.write(meta.read_bytes())
    saved = [c for c in candidates if c["decision"] == "keep"]
    write(dest, "cases", list(KEYS), saved)
    for r, private in zip(saved, read(directory/"inputs.jsonl"), strict=True):
        require(r == {k: private[k] for k in KEYS}, "binding error")
        require(r["pair"] == fingerprint(r["width"], private["left"], private["right"]), "pair")
        require(r["flags"] == len(private["guards"]), "flag count")
    return dict(label=label, primary=PRIMARY.get(label, ""), candidates=len(candidates), kept=len(saved),
                ledger=digest(meta), inputs=digest(directory/"inputs.jsonl"))


def outcomes(dest, select, raw, plus, final, links):
    queries = list(tasks(select/"inputs.jsonl"))
    compact, notes, times, evidence = [], [], [], []
    for i, (uid, n, kind, w, a, b) in enumerate(queries):
        safe_name(kind)
        compact.append(dict(id=uid, n=n, kind=kind))
        times.append(dict(index=i))
    for arm in ALL:
        folder = {"extended": plus, "precision": final}.get(arm, raw)
        for idx, (task, r) in enumerate(zip(queries, read(folder/(arm+".jsonl")), strict=True)):
            uid, n, kind, w, a, b = task
            require((uid, n, kind, arm) == (r["id"], r["n"], r["kind"], r["method"]), "result join")
            s = r["status"]
            require(type(s) is int and -1 <= s <= 4, "status")
            compact[idx][arm] = s
            integers(r["us"])
            times[idx][arm] = r["us"]
            if arm in CERTIFIED and s in (-1, 1, 4):
                row = dict(index=idx, method=arm, python=r["python"], js=r["js"], size=r.get("size", 0),
                           rule=r.get("rule", "point"), digest=r.get("digest", ""),
                           mode=r.get("mode", ""), links=r.get("links", 0), active=r.get("active", 0),
                           precision=r.get("precision", 0))
                integers(row["python"], row["js"], row["size"], row["links"], row["active"], row["precision"])
                if s == 1:
                    check_sha(row["digest"])
                require(row["rule"] in ("point", "cover", "scaled", "factor", "diagram", "bound",
                                        "window", "domain", "projection") and row["mode"] in ("", "word", "bits"),
                        "evidence type")
                require((s == 4) == (row["python"]*row["js"] == 0), "replay")
                evidence.append(row)
    write(dest, "outcomes", ["id", "n", "kind", *ALL], compact)
    write(dest, "durations_us", ["index", *ALL], times)
    write(dest, "checks", ["index", "method", "python", "js", "size", "rule", "digest", "mode",
                           "links", "active", "precision"], evidence)
    for row in read(links):
        check_sha(row["id"])
        integers(row["n"]+1, *(row[k] for k in ("links", "offset", "full", "same", "fresh")))
        notes.append(row)
    write(dest, "links", ["id", "n", "links", "offset", "full", "same", "fresh"], notes)
    return len(queries)


def lean(dest, folders):
    data = []
    for i, folder in enumerate(folders, 1):
        for r in read(folder/"lean.jsonl"):
            check_sha(r["id"], r["sha256"])
            integers(r["flags"], r["ok"], r["native"])
            kind = r.get("strategy", "direct" if i == 1 else "algebraic")
            require(kind in ("direct", "algebraic", "exhaustive", "linear"), "tactic")
            data.append(dict(id=r["id"], flags=r["flags"], attempt=i, strategy=kind,
                             ok=r["ok"], native=r["native"], sha256=r["sha256"]))
    write(dest, "lean", ["id", "flags", "attempt", "strategy", "ok", "native", "sha256"], data)


def export(label, dest, selection, archives=None, raw=None, plus=None, final=None, links=None,
           direct=()):
    require(label in WAVES, "wave")
    folder = dest/label
    folder.mkdir(parents=True, exist_ok=False)
    report = sources(folder, selection, archives, label)
    if label != "pilot":
        report["queries"] = outcomes(folder, selection, raw, plus, final, links)
        lean(folder, direct)
    (folder/"summary.json").write_bytes((json.dumps(report, sort_keys=True, indent=2)+"\n").encode())
    print(label, report["kept"], report.get("queries", ""))


def index(folder):
    files = sorted(p for p in folder.rglob("*") if p.is_file() and p.name != "SHA256SUMS")
    rows = [digest(f)+"  "+f.relative_to(folder).as_posix()+"\n" for f in files]
    (folder/"SHA256SUMS").write_bytes("".join(rows).encode("ascii"))


def supplement(folder, label, original, retained, additional):
    fields = ["id", "status", "changed", "original_goal", "lshr", "flags", "width", "pair", "query",
              "value", "rule", "guards_ok", "joint"]
    for name, path in [("driver", original), ("anchor", retained), ("additional", additional)]:
        with path.open("r", encoding="ascii", newline="") as f:
            rows = list(csv.DictReader(f))
        for r in rows:
            check_sha(r["id"])
            for key, value in r.items():
                if key in ("pair", "query", "sha256") and value:
                    check_sha(value)
                elif key in ("status", "rule", "strategy"):
                    require(re.fullmatch("[a-z0-9_]*", value), "diagnostic fields")
                elif key != "id" and value:
                    require(re.fullmatch("-?[0-9]+", value), "invalid numeric summary")
        keys = fields if name != "additional" else ["id", "flags", "strategy", "ok", "native", "sha256"]
        write(folder/label, name, keys, rows)


def dictionaries(folder, name, path):
    header = ["wave", "id", "width", "status", "dictionary", "atoms"]
    if name == "dictionaries":
        header += ["negative", "candidates", "minimum", "binary", "checks", "witness"]
    else:
        header += ["arithmetic", "seeds", "refinements", "calls", "first", "last",
                   "minimum", "binary", "checks", "witness"]
        if name in ("affine-gates", "full-D"):
            header += ["solver", "mix", "gate", "parity", "divided"]
    with path.open(encoding="ascii", newline="") as f:
        table = csv.DictReader(f)
        require(table.fieldnames == header, "minimum-set columns")
        rows = list(table)
    for r in rows:
        require(r["wave"] in ("A", "B", "C", "D"), "label")
        require(r["status"] in ("size", "proved", "unknown", "timeout", "limit", "whole",
                                "arithmetic_shift", "no_dictionary"), "minimum status")
        for key, value in r.items():
            if key in ("wave", "status") or not value:
                continue
            if key in ("id", "dictionary", "witness"):
                check_sha(value)
            else:
                require(re.fullmatch("[0-9]+", value), "minimum metric")
        check_sha(r["id"])
        if r["status"] == "proved":
            check_sha(r["dictionary"], r["witness"])
            require(0 < int(r["binary"]) <= int(r["minimum"]) <= int(r["atoms"])+1, "cardinalities")
    write(folder, name, header, rows)


def runtime(dest, label, source, results):
    from .runtime import FIELDS
    folder = dest/"runtime"/label
    folder.mkdir(parents=True, exist_ok=False)
    meta = ("project", "unit", "file", "function", "kind", "root", "pair", "id", "decision")
    ledger = read(source/"ledger.jsonl")
    for row in ledger:
        require(set(row) == set(FIELDS), "runtime keys")
        check_sha(row["id"], row["pair"])
        for key in meta:
            safe_name(row[key])
        integers(*(row[k] for k in set(row)-set(meta)))
    write(folder, "ledger", FIELDS, ledger)
    units = read(source/"units.jsonl")
    keys = sorted({k for a in units for k in a["counts"]})
    require(all(re.fullmatch("[a-z0-9_]+", k) for k in keys), "runtime stages")
    coords = ["project", "unit", "sha256"]
    compact = []
    for u in units:
        safe_name(u["project"])
        safe_name(u["unit"])
        check_sha(u["sha256"])
        integers(*u["counts"].values())
        compact.append({k: u[k] for k in coords} | {k: u["counts"].get(k, 0) for k in keys})
    write(folder, "units", coords+keys, compact)
    report = dict(ledger=digest(source/"ledger.jsonl"), inputs=digest(source/"inputs.jsonl"))
    (folder/"summary.json").write_bytes((json.dumps(report, indent=2, sort_keys=True)+"\n").encode())
    if label == "pilot":
        require(not ledger, "pilot mismatch")
        return
    keys = ["id", "kind", "k", "n", "query", "status", "rule", "proof"]
    checks = read(results/"checks.jsonl")
    for row in checks:
        check_sha(row["id"], row["query"])
        require(row["status"] in (-1, 0, 1), "invalid result")
        if row["status"]:
            check_sha(row["proof"])
        else:
            require(row["proof"] == "", "unexpected proof")
        safe_name(row["kind"])
        safe_name(row["rule"])
        integers(row["k"], row["n"])
    write(folder, "checks", keys, checks)
    labels = ["value", "guard", "mutant"]
    for name, path in [("split", results/"status.jsonl"), ("symbolic", source/"z3.jsonl")]:
        keys = ["id", *labels, *(k+"_us" for k in labels)]
        if name == "split":
            keys += ["joint", "reason"]
        rows = []
        for row in read(path):
            check_sha(row["id"])
            integers(*(row[k+"_us"] for k in labels))
            require(all(row[k] in (-1, 0, 1, 2) for k in labels), "runtime result")
            if name == "split":
                safe_name(row["reason"])
                integers(row["joint"])
            rows.append({k: row[k] for k in keys})
        write(folder, name, keys, rows)


def residual(folder, path):
    keys = ["id", "n", "rule", "digest", "minimum", "binary"]
    with path.open(encoding="ascii", newline="") as f:
        table = csv.DictReader(f)
        require(table.fieldnames == keys, "unrecognized post-D schema")
        rows = list(table)
    for r in rows:
        check_sha(r["id"], r["digest"])
        require(r["rule"] in ("substitute", "eliminate", "minimum", "range", "point"), "follow-up")
        require(re.fullmatch("-?[0-9]+", r["n"]), "follow-up index")
        require(all(re.fullmatch("[0-9]*", r[z]) for z in ("binary", "minimum")), "post-D ranks")
    write(folder, "post-D", keys, rows)


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("experiment", type=Path, help="Local directory from the protocol commands")
    ap.add_argument("output", type=Path)
    opts = ap.parse_args()
    p = opts.experiment
    for label in WAVES:
        extra = {}
        if label != "pilot":
            passes = [p/(s+"-"+label) for s in ("direct", "algebraic", "third")]
            extra = dict(raw=p/("measure" if label == "A" else "measure-"+label),
                         plus=p/("plus-"+label), final=p/("precision-"+label),
                         links=p/("links-"+label+".jsonl"),
                         direct=[d for d in passes if d.is_dir()])
        archive = p/("sources-D" if label == "D" else "sources")/"archives.jsonl"
        export(label, opts.output, p/label, archive, **extra)
        if label in ("A", "B", "C"):
            supplement(opts.output, label, p/("driver-"+label+".csv"), p/("anchor-"+label+".csv"),
                       p/("extra-"+label)/"additional.csv")
    # The 136 restricted rows are independent of the public acquisition steps.
    # Reuse the released numeric outcomes unless a private rerun was supplied.
    source = p/"legacy.csv"
    if not source.is_file():
        source = HERE/"results/legacy.csv"
    with source.open(encoding="ascii", newline="") as f:
        data = list(csv.DictReader(f))
    for r in data:
        require(all(re.fullmatch("-?[0-9]+", v) for v in r.values()), "legacy numeric fields")
    write(opts.output, "legacy", ["index", "rightshift", "status", "rule", "size", "python", "js"], data)
    for name in ("dictionaries", "affine", "affine-more", "affine-gates", "initial-D", "full-D"):
        dictionaries(opts.output, name, p/(name+".csv"))
    for label in ("pilot", "A", "B", "C", "D"):
        runtime(opts.output, label, p/("runtime-"+label), p/("split-"+label))
    residual(opts.output, p/"post-D.csv")
    index(opts.output)


if __name__ == "__main__":
    main()
