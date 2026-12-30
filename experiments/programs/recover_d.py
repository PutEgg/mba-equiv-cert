"""Recompile every failed D unit separately. This is a post hoc sensitivity study."""
from argparse import ArgumentParser
import json
from pathlib import Path
import sys
from . import extract, typed, retain
from .fetch import load, HERE


def list_failed(source):
    jobs = []
    failures = [r for r in map(json.loads, (source/"units.jsonl").read_text().splitlines())
                if r["counts"].get("compile_failed")]
    for e in load(HERE/"sources-D.json"):
        e["files"] = [r["unit"] for r in failures if r["project"] == e["id"]]
        if not e["files"]:
            continue
        if e["id"] == "speexdsp":
            e["args"].append("-I../config/speex")
        if e["id"] == "ffmpeg":
            e["args"].extend(["-DHAVE_FAST_64BIT=1", "-DSUINT=unsigned"])
        if e["id"] == "openjpeg":
            e["args"].append("-DUSE_JPIP")
        if e["id"] == "softfloat":
            # The library's x86-64 platform.h forces a uint128 intrinsic.
            # Use its alternative SSE2 settings without changing the host target.
            e["args"].remove("-DSOFTFLOAT_FAST_INT64")
            e["args"][0] = "-Ibuild/Linux-386-SSE2-GCC"
        jobs.append(e)
    if sum(len(r["files"]) for r in jobs) != len(failures):
        raise ValueError("every failed translation unit must be included")
    return jobs


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("sources", type=Path)
    ap.add_argument("original", type=Path)
    ap.add_argument("directory", type=Path)
    ap.add_argument("--earlier", type=Path, nargs="+")
    ap.add_argument("--audit", type=Path)
    ap.add_argument("--retry", type=Path)
    opts = ap.parse_args()
    flags = [s for s in extract.CLANG if s != "-femit-all-decls"]
    manifest = opts.directory.with_suffix(".json")
    if opts.audit:
        typed.CLANG = flags
        sys.argv = [sys.argv[0], "typed", str(manifest), str(opts.sources),
                    str(opts.directory/"ledger.jsonl"), str(opts.audit)]
        if opts.retry:
            sys.argv.extend(["--retry", str(opts.retry)])
    else:
        extract.CLANG = flags
        with manifest.open("x", encoding="utf8") as f:
            json.dump(list_failed(opts.original), f)
        sys.argv = [sys.argv[0], "extract", str(manifest), str(opts.sources), str(opts.directory)]
        for folder in [*(opts.earlier or []), opts.original]:
            sys.argv.extend(["--exclude", str(folder/"ledger.jsonl")])
    retain.main()


if __name__ == "__main__":
    main()
