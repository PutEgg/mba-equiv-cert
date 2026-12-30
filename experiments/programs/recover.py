"""Follow-up only. Recover the 17 failed units and the one moved source in wave A."""
import argparse
from collections import Counter
from pathlib import Path
import json
import os

from . import extract
from .fetch import HERE, load


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sources", type=Path)
    parser.add_argument("pilot", type=Path)
    parser.add_argument("original", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    data = {r["id"]: r for r in load(HERE/"sources-A.json")}
    sources = [json.loads(s) for s in (args.original/"units.jsonl").read_text().splitlines()]
    jobs = [(r["project"], r["unit"]) for r in sources if r["counts"].get("compile_failed")]
    if Counter(n for n, _ in jobs) != {"png": 14, "deflate": 2, "minimp3": 1}:
        raise ValueError("this script is for the recorded wave A failures")
    jobs.append(("lvgl", "src/font/fmt_txt/lv_font_fmt_txt.c"))
    blocked = {json.loads(l)["pair"] for p in (args.pilot, args.original)
               for l in (p/"ledger.jsonl").read_text().splitlines()}
    out, stats = [], []
    clang = extract.CLANG
    for project, unit in jobs:
        entry = dict(data[project])
        if project == "png":
            entry["args"] = [*entry["args"], "-I../zlib"]
        extract.CLANG = [s for s in clang if not (
            project in ("deflate", "minimp3") and s == "-femit-all-decls")]
        try:
            record, rows = extract.unit((entry, unit, (args.sources/project).resolve(), os.getenv("SYSROOT")))
        finally:
            extract.CLANG = clang
        stats.append(record)
        out.extend(rows)
    args.output.mkdir(parents=True, exist_ok=False)
    rows = extract.select(out, blocked)
    extract.lines(args.output/"units.jsonl", stats)
    extract.lines(args.output/"ledger.jsonl", ({k: r[k] for k in extract.KEYS} for r in rows))
    extract.lines(args.output/"inputs.jsonl", (r for r in rows if r["decision"] == "keep"))
    print(sum((Counter(x["counts"]) for x in stats), Counter()))
    print(Counter((r["project"], r["kind"], r["decision"]) for r in rows))


if __name__ == "__main__":
    main()
