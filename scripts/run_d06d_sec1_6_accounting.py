#!/usr/bin/env python3
"""Reconcile the exact upstream simplifier run accounting between the 38,668 audited
simplifier runs (20,000 four-simplifier matrix runs + 18,668 hard-instance runs) and
primary-evaluation Suites A and B1.
"""

from __future__ import annotations

import argparse
import datetime
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import time
from typing import Any, Dict, Set

ROOT = Path(__file__).resolve().parent.parent
OUT_JSON = ROOT / "results" / "d06" / "d06d_sec1_6_run_accounting.json"
TOOLS = ("gamba", "simba", "cobra", "symbolic_v3")


def _sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        while True:
            b = f.read(1 << 20)
            if not b:
                break
            h.update(b)
    return h.hexdigest()


def _track2_root() -> Path:
    env_p = os.environ.get("MBA_TRACK2_ROOT")
    return Path(env_p) if env_p else (ROOT.parent / "mba_neurosym_lab")


def main() -> int:
    ap = argparse.ArgumentParser(description="Reconcile 38,668 simplifier runs against Suites A and B1.")
    ap.add_argument("--require-clean-git", action="store_true")
    ap.add_argument("--out-json", type=str, default=str(OUT_JSON))
    args = ap.parse_args()

    head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    dirty = bool(subprocess.check_output(["git", "status", "--porcelain"], cwd=ROOT, text=True).strip())
    if args.require_clean_git and dirty:
        raise RuntimeError("Working tree is dirty; commit before running with --require-clean-git.")

    t0 = time.perf_counter()
    t2 = _track2_root()
    sec3 = json.loads((ROOT / "results" / "d06" / "sec3_unsound_audit.json").read_text(encoding="utf-8"))
    up = sec3["upstream_pre_query_non_ok_audit"]

    # 1. Read all 20,000 raw matrix_v1 runs and collect status == "ok" qids
    matrix_total_runs = 0
    ok_qids: Set[str] = set()
    for tool in TOOLS:
        mp = t2 / "results" / "matrix_v1" / f"verified_{tool}_5000.jsonl"
        with mp.open(encoding="utf-8") as f:
            for ln in f:
                r = json.loads(ln)
                matrix_total_runs += 1
                if r.get("status") == "ok":
                    qid = f"{r['dataset']}:{r['row_idx']}:{tool}"
                    ok_qids.add(qid)

    matrix_ok_runs = len(ok_qids)
    matrix_non_ok_runs = matrix_total_runs - matrix_ok_runs

    # 2. Match against deploy_queries_v1_split_global.jsonl
    deploy_ok_seen: Set[str] = set()
    orig_dev_ok = 0
    reassigned_test_to_dev_ok = 0
    final_test_ok = 0

    dep_path = t2 / "results" / "deploy_queries_v1_split_global.jsonl"
    with dep_path.open(encoding="utf-8") as f:
        for ln in f:
            r = json.loads(ln)
            qid = r["qid"]
            if qid not in ok_qids:
                continue
            deploy_ok_seen.add(qid)
            orig_sp = r.get("split")
            glob_sp = r.get("split_global")
            if orig_sp == "dev":
                assert glob_sp == "dev"
                orig_dev_ok += 1
            elif orig_sp == "test" and glob_sp == "dev":
                reassigned_test_to_dev_ok += 1
            elif glob_sp == "test":
                final_test_ok += 1
            else:
                raise RuntimeError(f"Unexpected split transition on {qid}: {orig_sp} -> {glob_sp}")

    filtered_unchanged_ok = len(ok_qids - deploy_ok_seen)
    excluded_from_suite_a_ok_total = filtered_unchanged_ok + orig_dev_ok + reassigned_test_to_dev_ok

    # 3. Inspect results/j2/j2_suite_a.jsonl and j2_suite_b.jsonl
    sa_total_lines = 0
    sa_ok_lines = 0
    sa_unsupported_unchanged_lines = 0
    sa_dedup_ok_lines = 0
    with (ROOT / "results" / "j2" / "j2_suite_a.jsonl").open(encoding="utf-8") as f:
        for ln in f:
            r = json.loads(ln)
            sa_total_lines += 1
            st = r.get("simplifier_status")
            if st == "ok":
                sa_ok_lines += 1
                if r.get("in_dedup"):
                    sa_dedup_ok_lines += 1
            elif st == "unsupported_unchanged":
                sa_unsupported_unchanged_lines += 1
            else:
                raise RuntimeError(f"Unexpected simplifier_status in j2_suite_a.jsonl: {st}")

    sb1_lines = sum(1 for _ in (ROOT / "results" / "j2" / "j2_suite_b.jsonl").open(encoding="utf-8"))

    # Strict verification against expected reconciliation numbers (stop if any count differs)
    expected_checks = {
        "combined_total_runs": (up["combined_total_runs"], 38668),
        "combined_non_ok_runs": (up["combined_non_ok_excluded_runs"], 10873),
        "matrix_total_runs": (matrix_total_runs, 20000),
        "matrix_ok_runs": (matrix_ok_runs, 15784),
        "filtered_unchanged_out_eq_obf": (filtered_unchanged_ok, 24),
        "original_dev_split_ok": (orig_dev_ok, 3168),
        "reassigned_test_to_dev_global_ok": (reassigned_test_to_dev_ok, 100),
        "excluded_from_suite_a_ok_total": (excluded_from_suite_a_ok_total, 3292),
        "suite_a_ok_rows": (sa_ok_lines, 12492),
        "final_test_ok_matches_suite_a_ok": (final_test_ok, 12492),
        "suite_a_unsupported_unchanged_rows": (sa_unsupported_unchanged_lines, 14),
        "suite_a_total_jsonl_rows": (sa_total_lines, 12506),
        "suite_a_deduplicated_ok_rows": (sa_dedup_ok_lines, 11926),
        "hardsets_total_runs": (up["hardsets_v1_4667x4"]["total_simplifier_runs"], 18668),
        "hardsets_ok_suite_b1_rows": (sb1_lines, 12011),
    }
    mismatches = {k: {"got": got, "expected": exp} for k, (got, exp) in expected_checks.items() if got != exp}
    if mismatches:
        raise RuntimeError(f"Run accounting mismatch: {mismatches}")

    out_doc: Dict[str, Any] = {
        "provenance": {
            "git_head": head,
            "git_dirty": dirty,
            "elapsed_s": round(time.perf_counter() - t0, 2),
            "generated_at_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(timespec="seconds"),
            "script_sha256": _sha256_file(Path(__file__).resolve()),
        },
        "combined_runs": {
            "total_simplifier_runs": 38668,
            "ok_runs_total": matrix_ok_runs + sb1_lines,
            "non_ok_excluded_runs_total": matrix_non_ok_runs + (18668 - sb1_lines),
        },
        "matrix_suite_a_accounting": {
            "matrix_total_runs": matrix_total_runs,
            "matrix_ok_runs": matrix_ok_runs,
            "matrix_non_ok_runs": matrix_non_ok_runs,
            "filtered_unchanged_out_eq_obf": filtered_unchanged_ok,
            "original_dev_split_ok": orig_dev_ok,
            "reassigned_test_to_dev_global_ok": reassigned_test_to_dev_ok,
            "excluded_from_suite_a_ok_total": excluded_from_suite_a_ok_total,
            "suite_a_raw_ok_rows": sa_ok_lines,
            "suite_a_unsupported_unchanged_rows": sa_unsupported_unchanged_lines,
            "suite_a_total_jsonl_rows": sa_total_lines,
            "suite_a_deduplicated_ok_rows": sa_dedup_ok_lines,
        },
        "hardsets_suite_b_accounting": {
            "hardsets_total_runs": 18668,
            "hardsets_ok_parseable_suite_b1_rows": sb1_lines,
            "hardsets_non_ok_or_unparseable_runs": 18668 - sb1_lines,
        },
    }

    out_p = Path(args.out_json)
    out_p.parent.mkdir(parents=True, exist_ok=True)
    out_p.write_text(json.dumps(out_doc, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(
        f"Run accounting verified: 15,784 - ({filtered_unchanged_ok} + {orig_dev_ok} + {reassigned_test_to_dev_ok} = "
        f"{excluded_from_suite_a_ok_total}) = {sa_ok_lines} ok (+ {sa_unsupported_unchanged_lines} unsupported_unchanged = "
        f"{sa_total_lines} raw rows; {sa_dedup_ok_lines} dedup Suite A rows)."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
