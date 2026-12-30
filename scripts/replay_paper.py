#!/usr/bin/env python3
"""Re-run one method on the public E2 set, a pinned public subset or local files.

Results contain numeric outcomes in input order. No input strings, targets,
counterexamples, or certificates are exported. Run under Linux with Python
3.11 and Node 22. See docs/REPRODUCIBILITY.md for the counting contract.
"""
import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import gzip
import hashlib
import json
import os
from pathlib import Path
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
for name in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ[name] = "1"

from scripts.run_08b_exam import (dual_verify_and_measure_certs, run_cli_batch_pass,
                                  run_smt_opponents, compute_obf_hash)
from src.joint.rule1 import prove_rule1_atom_simp, prove_rule1_syntactic
from src.parser import parse_pair
from tools.verify_cert_standalone import verify_cert_or_tree

E2 = ROOT / "data/third_party/mba_obfuscator/e2_64.jsonl"
E2_HASH = "0a8b48d96a551c3703b3fa7f6c4765edd3a15b54a3706c339382e43f4ba20d9c"
BENCH_HASH = "c991ef63f1bebf07178619f89fdd6be7afdbb07e617560a405e92e72e33b08f1"
LABELS = {-1: "refuted", 0: "unknown", 1: "proved", 2: "parent kill", 3: "over budget"}


def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def inputs(args):
    if args.bench is not None:
        p = args.bench / "MANIFEST.json"
        if digest(p) != BENCH_HASH:
            raise ValueError("Benchmark manifest mismatch. Use the pinned data revision.")
        files = []
        for entry in json.loads(p.read_bytes())["included_files"]:
            if entry["suite"] == args.suite:
                f = args.bench / entry["relative_file"]
                if digest(f) != entry["sha256"]:
                    raise ValueError(f"Digest mismatch for {f.name}")
                files.append(f)
    elif args.input:
        files = args.input
    else:
        if digest(E2) != E2_HASH:
            raise ValueError("E2 digest mismatch")
        files = [E2]
    rows = []
    for f in files:
        with f.open(encoding="utf-8") as source:
            for line in source:
                e = json.loads(line)
                if e.get("width") != 64 or not all(isinstance(e[k], str) for k in ("obf", "out")):
                    raise ValueError("Expected two 64-bit expression strings")
                rows.append(dict(qid=str(len(rows)), obf=e["obf"], out=e["out"],
                                 obf_hash=compute_obf_hash(e["obf"]), width=64))
    if not rows:
        raise ValueError("Empty input")
    if args.bench and len(rows) != {"suite_a": 5228, "suite_b": 8983}[args.suite]:
        raise ValueError("Wrong public subset size")
    return rows


def direct(job):
    """Independent single-rule diagnostic. No use of dispatcher or other fallbacks."""
    method, row = job
    prove = {"syntactic": prove_rule1_syntactic, "atoms": prove_rule1_atom_simp}[method]
    start = time.perf_counter()
    d1, d2, _ = parse_pair(row["obf"], row["out"])
    result = prove(d1, d2, w=64, timeout_s=10.0, emit_cert=True)
    if result.verdict == "UNKNOWN":
        return 0, None
    if result.verdict != "PROVED_EQUAL" or result.cert_obj is None:
        raise ValueError(f"Unexpected outcome in direct positive control {row['qid']}")
    if not verify_cert_or_tree(row["obf"], row["out"], 64, result.cert_obj).ok:
        raise ValueError("Generated certificate rejected by inline checker")
    code = 1 if time.perf_counter() - start <= 10 else 3
    return code, json.dumps(result.cert_obj, separators=(",", ":"))


def check_batch(rows, records, bundle):
    expected = {r["qid"] for r in rows}
    if set(records) != expected:
        raise ValueError("Missing or extra producer outputs")
    n = sum(r.get("certified") is True for r in records.values())
    # Check every raw certificate against its actual input, including slow rows.
    slots = {}
    for q, r in records.items():
        if r.get("certified") is True:
            pos = int(r["cert_path"].rsplit("#", 1)[1])
            slots[pos] = r["cert_sha256"]
    if set(slots) != set(range(1, n + 1)):
        raise ValueError("Invalid certificate index")
    with gzip.open(bundle, "rb") as f:
        for i, line in enumerate(f, 1):
            if slots.pop(i) != hashlib.sha256(line.rstrip(b"\r\n")).hexdigest():
                raise ValueError("Serialized certificate digest mismatch")
    if slots:
        raise ValueError("Missing certificate")
    if n:
        report = dual_verify_and_measure_certs(rows, records, bundle)
        for k in ("total_emitted", "py_accepted", "py_opt_accepted", "mjs_accepted"):
            if report[k] != n:
                raise ValueError(f"External check failed for {k}")
    return n


def cert_batch(rows, args, temp):
    bundle = temp / "certs.jsonl.gz"
    codes = []
    if args.method == "default":
        records, _ = run_cli_batch_pass(rows, temp / "results.jsonl", bundle,
                                        args.workers, 10., allow_uncertified=False)
        for row in rows:
            record = records[row["qid"]]
            if record["verdict"] == "PROVED_EQUAL":
                if record.get("certified") is not True:
                    raise ValueError("Uncertified equality in default mode")
                codes.append(1 if record["total_wall_ms"] <= 10000 else 3)
            elif record["verdict"] == "REFUTED":
                codes.append(-1)
            elif record["verdict"] == "UNKNOWN":
                if str(record.get("reason")).startswith(("prover_internal_error", "cert_verification_failed", "worker_died")):
                    raise ValueError("Internal failure while replaying input " + row["qid"])
                codes.append(2 if record.get("reason") == "parent_hard_killed" else 0)
            else:
                raise ValueError("Unrecognized producer verdict")
    else:
        records = {}
        pos = 0
        jobs = ((args.method, r) for r in rows)
        with gzip.open(bundle, "wb", compresslevel=1) as stream, ProcessPoolExecutor(args.workers) as pool:
            for r, (code, data) in zip(rows, pool.map(direct, jobs, chunksize=4), strict=True):
                codes.append(code)
                rec = {"verdict": "UNKNOWN", "certified": False}
                if data is not None:
                    pos += 1
                    payload = data.encode()
                    stream.write(payload + b"\n")
                    rec.update(verdict="PROVED_EQUAL", certified=True, cert_path=f"proof#{pos}",
                               cert_sha256=hashlib.sha256(payload).hexdigest())
                records[r["qid"]] = rec
    checked = check_batch(rows, records, bundle)
    if checked != sum(c in (1, 3) for c in codes):
        raise ValueError("Unmatched certificate count")
    return codes


def solver_batch(rows, args, temp):
    report = run_smt_opponents(rows, [args.method], 10., args.workers, temp / "solver.jsonl")
    flags = []
    for r, ans in zip(rows, report["results"], strict=True):
        if ans["qid"] != r["qid"]:
            raise ValueError("Output order mismatch")
        if ans["verdict"] == "PROVED_EQUAL":
            flags.append(1)
        elif ans["verdict"] == "REFUTED":
            flags.append(-1)
        elif ans.get("reason") == "parent_hard_killed":
            flags.append(2)
        elif ans.get("reason") in ("timeout", "timeout_exceeded", "unknown", "solver_unknown"):
            flags.append(0)
        else:
            raise RuntimeError(f"Inspect solver error on row {r['qid']}: {str(ans.get('reason'))[:60]}")
    return flags


def main():
    if not __debug__:
        raise SystemExit("Run this driver without -O. It invokes both Python checker modes separately.")
    ap = argparse.ArgumentParser(description=__doc__)
    sources = ap.add_mutually_exclusive_group()
    sources.add_argument("--input", type=Path, nargs="+", help="64-bit JSONL files with obf, out and width")
    sources.add_argument("--bench", type=Path, help="Path to the pinned data-only repository")
    ap.add_argument("--suite", choices=("suite_a", "suite_b"), default="suite_a")
    ap.add_argument("--method", choices=("default", "syntactic", "atoms", "bitwuzla", "z3", "cvc5"),
                    default="default")
    ap.add_argument("--workers", type=int, choices=range(1, 9), default=8)
    ap.add_argument("--output", type=Path, help="New JSON file with numeric results in input order")
    args = ap.parse_args()
    if args.output and args.output.exists():
        ap.error("Choose a new output path")
    rows = inputs(args)
    solver = args.method in ("bitwuzla", "z3", "cvc5")
    run = solver_batch if solver else cert_batch
    outcomes = []
    chunk = 256 if solver else 1000
    for i in range(0, len(rows), chunk):
        with tempfile.TemporaryDirectory(prefix="mba-review-") as td:
            outcomes.extend(run(rows[i:i+chunk], args, Path(td)))
        print(f"{len(outcomes)}/{len(rows)} completed", file=sys.stderr, flush=True)
    report = {"method": args.method, "workers": args.workers, "total": len(rows),
              "counts": {LABELS[k]: n for k, n in sorted(Counter(outcomes).items())}}
    print(json.dumps(report, sort_keys=True))
    if args.output:
        with args.output.open("x", encoding="ascii") as out:
            json.dump(dict(report, outcomes=outcomes), out)
            out.write("\n")


if __name__ == "__main__":
    main()
