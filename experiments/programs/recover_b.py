"""Separate B follow-up. Revisit every failed unit, without replacing primary rows."""
from argparse import ArgumentParser
from collections import Counter
import json
import os
from pathlib import Path
import tarfile

from . import extract, typed
from .fetch import HERE, load


def configure(sources, folder):
    specs = load(HERE/"sources-B.json")
    for row in specs:
        name = row["id"]
        if name == "lept":
            with tarfile.open(sources/"lept.tar.gz", "r:gz") as archive:
                item, = [f for f in archive if f.name.endswith("/src/endianness.h.in")]
                with archive.extractfile(item) as f:
                    template = f.read().decode("ascii")
            cfg = template.replace("@APPLE_UNIVERSAL_BUILD@", "0").replace("@ENDIANNESS@", "L_LITTLE_ENDIAN")
            if "@" in cfg:
                raise ValueError("unexpected header template")
            (folder/"endianness.h").write_text(cfg, "ascii")
            row["args"] = [v for v in row["args"] if v != "-DL_LITTLE_ENDIAN"]+["-I"+str(folder)]
        if name == "flac":
            row["args"] += ["-DHAVE_STDINT_H", "-DHAVE_INTTYPES_H", "-include", "inttypes.h", '-DPACKAGE_VERSION="unconfigured"']
        if name == "avif":
            row["args"].append("-Ithird_party/libyuv/include")
    path = folder/"local-manifest.json"
    path.write_text(json.dumps(specs, indent=2)+"\n")
    return path


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("sources", type=Path)
    ap.add_argument("output", type=Path)
    ap.add_argument("--earlier", type=Path, nargs="+", required=True,
                    help="The pilot, A and A recovery directories, followed by the B directory")
    ap.add_argument("--direct", type=Path, help="Run typed.py on the completed recovery data only")
    ap.add_argument("--jobs", type=int, default=3)
    args = ap.parse_args()
    output = args.output.resolve()
    if len(args.earlier) != 4:
        ap.error("expected four directories")
    flags = [s for s in extract.CLANG if s != "-femit-all-decls"]
    if args.direct:
        args.manifest, args.recovery = output/"local-manifest.json", False
        args.ledger = output/"ledger.jsonl"
        typed.CLANG = flags
        args.direct.mkdir(parents=True, exist_ok=False)
        queries = typed.compile_selected(args, args.direct)
        with typed.ThreadPoolExecutor(args.jobs) as pool:
            answers = list(pool.map(typed.audit, ((r, args.direct, False) for r in queries)))
        extract.lines(args.direct/"lean.jsonl", answers)
        print(Counter((r["ok"], r["native"]) for r in answers))
        return
    original = args.earlier[-1]
    jobs = [(r["project"], r["unit"]) for r in map(
        json.loads, (original/"units.jsonl").read_text().splitlines()) if r["counts"].get("compile_failed")]
    if Counter(k for k, _ in jobs) != {"lept": 37, "sdl": 15, "brotli": 8, "flac": 2, "avif": 1}:
        raise ValueError("not the recorded failures")
    blocked = {json.loads(l)["pair"] for p in args.earlier
               for l in (p/"ledger.jsonl").read_text().splitlines()}
    output.mkdir(parents=True, exist_ok=False)
    entries = {row["id"]: row for row in load(configure(args.sources, output))}
    stats, data = [], []
    original_flags = extract.CLANG
    try:
        extract.CLANG = flags
        for project, unit in jobs:
            path = (args.sources/project).resolve()
            record, rows = extract.unit((entries[project], unit, path, os.getenv("SYSROOT")))
            stats.append(record)
            data.extend(rows)
    finally:
        extract.CLANG = original_flags
    rows = extract.select(data, blocked)
    extract.lines(output/"units.jsonl", stats)
    extract.lines(output/"ledger.jsonl", ({k: r[k] for k in extract.KEYS} for r in rows))
    extract.lines(output/"inputs.jsonl", (r for r in rows if r["decision"] == "keep"))
    print(sum((Counter(r["counts"]) for r in stats), Counter()))
    print(Counter((r["project"], r["kind"], r["decision"]) for r in rows))


if __name__ == "__main__":
    main()
