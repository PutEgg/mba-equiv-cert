#!/usr/bin/env python3
"""DIRECTIVE_06B §2.1 — Standalone Subset & Suite C Reproduction Harness.

Runs inside a clean Release Candidate copy (no `.git` directory required, without touching or
bypassing `scripts/run_j2_eval.py`'s full-J2 hash lock) using the exact frozen prover (`src/`)
and the exact `HardKillWorkerPool` (`4 GiB` `RLIMIT_AS`, process-group `SIGKILL` hard-kill,
single-threaded env vars, `10.0s` per-pair budget, online `verify_certificate` check) from
`scripts/run_j2_eval.py`.

Supports:
  1. `--bench-data-dir <path/to/mba-equiv-cert-benchmarks>` (defaults to `../mba-equiv-cert-benchmarks` when omitted without `--suite-c`):
       Verifies every redistributable dataset file against `MANIFEST.json` SHA-256, evaluates
       all Suite A (`5,228` rows) and Suite B (`8,983` B1 / `8,523` B2 rows) pairs, and compares
       row-by-row against frozen J2 verdicts recorded in the manifest/files.
  2. `--suite-c`:
       Verifies rebuilt `data/third_party/splits.jsonl` (SHA-256 prefix `5e7e855275f96200`),
       evaluates all `69,872` held-out `test` split pairs (`63,757` `IN` + `6,115` `OUT`), and
       compares row-by-row against `benchmarks/j2_suite_c_verdicts_redacted.jsonl.gz`.
"""

from __future__ import annotations

import argparse
import datetime
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import time
from typing import Any, Dict, List, Optional, Tuple

os.environ["RAYON_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"
os.environ["NUMEXPR_NUM_THREADS"] = "1"

ROOT = Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from scripts.build_splits_and_classify import iter_dataset_rows
from scripts.run_j2_eval import EXPECTED_PREFIX_SPLITS, HardKillWorkerPool


def _sha256_file(p: Path) -> str:
    h = hashlib.sha256()
    with p.open("rb") as f:
        while True:
            b = f.read(1 << 20)
            if not b:
                break
            h.update(b)
    return h.hexdigest()


def _pct(num: int, den: int) -> float:
    return round(100.0 * num / den, 2) if den > 0 else 0.0


def _git_info_optional() -> Dict[str, Any]:
    if not (ROOT / ".git").exists():
        return {"in_git_repo": False, "git_head": None, "git_dirty": False}
    try:
        head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
        dirty = bool(subprocess.check_output(["git", "status", "--porcelain"], cwd=ROOT, text=True).strip())
        return {"in_git_repo": True, "git_head": head, "git_dirty": dirty}
    except Exception:
        return {"in_git_repo": False, "git_head": None, "git_dirty": False}


def _compare_cohort(
    label: str,
    rows_meta: List[Dict[str, Any]],
    results: List[Dict[str, Any]],
) -> Dict[str, Any]:
    assert len(rows_meta) == len(results)
    n = len(results)
    cert_proved = 0
    tot_nosmt_proved = 0
    refuted = 0
    unknown = 0
    cert_verify_failures = 0
    semantic_contradictions = 0

    j2_cert_proved = 0
    j2_tot_nosmt_proved = 0

    verdict_flips: List[Dict[str, Any]] = []
    certified_flips: List[Dict[str, Any]] = []

    for meta, res in zip(rows_meta, results):
        v_new = res["verdict"]
        c_new = bool(res["j1_certified_nosmt"])
        t_new = bool(res["j1_total_nosmt"])
        if c_new:
            cert_proved += 1
        if t_new:
            tot_nosmt_proved += 1
        if v_new == "REFUTED":
            refuted += 1
        elif v_new == "UNKNOWN":
            unknown += 1
        if res.get("cert_verified_ok") is False:
            cert_verify_failures += 1

        v_old = meta["j2_verdict"]
        c_old = bool(meta["j2_j1_certified_nosmt"])
        t_old = bool(meta["j2_j1_total_nosmt"])
        if c_old:
            j2_cert_proved += 1
        if t_old:
            j2_tot_nosmt_proved += 1

        if (v_old == "PROVED_EQUAL" and v_new == "REFUTED") or (v_old == "REFUTED" and v_new == "PROVED_EQUAL"):
            semantic_contradictions += 1

        if v_old != v_new or c_old != c_new:
            rec_flip = {
                "qid": meta["qid"],
                "j2_verdict": v_old,
                "new_verdict": v_new,
                "j2_certified": c_old,
                "new_certified": c_new,
                "j2_stage": meta.get("j2_stage"),
                "new_stage": res.get("stage"),
                "new_reason": res.get("reason"),
                "j2_ms": meta.get("j2_ms"),
                "new_ms": res.get("ms"),
                "near_timeout_boundary_ge_7s": bool(
                    (meta.get("j2_ms") or 0.0) >= 7000.0 or (res.get("ms") or 0.0) >= 7000.0
                ),
            }
            if v_old != v_new:
                verdict_flips.append(rec_flip)
            if c_old != c_new:
                certified_flips.append(rec_flip)

    return {
        "cohort": label,
        "n_rows": n,
        "repro_certified_proved": cert_proved,
        "repro_certified_pct": _pct(cert_proved, n),
        "j2_frozen_certified_proved": j2_cert_proved,
        "j2_frozen_certified_pct": _pct(j2_cert_proved, n),
        "repro_total_nosmt_proved": tot_nosmt_proved,
        "repro_total_nosmt_pct": _pct(tot_nosmt_proved, n),
        "j2_frozen_total_nosmt_proved": j2_tot_nosmt_proved,
        "j2_frozen_total_nosmt_pct": _pct(j2_tot_nosmt_proved, n),
        "repro_refuted": refuted,
        "repro_unknown": unknown,
        "cert_verify_failures": cert_verify_failures,
        "semantic_contradictions_vs_j2": semantic_contradictions,
        "verdict_flip_count": len(verdict_flips),
        "certified_flip_count": len(certified_flips),
        "all_flips_near_timeout_ge_7s": all(f["near_timeout_boundary_ge_7s"] for f in (verdict_flips + certified_flips)),
        "verdict_flips_detail": verdict_flips[:50],
        "certified_flips_detail": certified_flips[:50],
    }


def eval_bench_data_subset(bench_dir: Path, workers: int, timeout_s: float) -> Dict[str, Any]:
    mf_path = bench_dir / "MANIFEST.json"
    if not mf_path.exists():
        raise FileNotFoundError(f"Missing MANIFEST.json in {bench_dir.name}")
    mf = json.loads(mf_path.read_text(encoding="utf-8"))

    sa_tasks: List[Tuple[str, str, str, int, float]] = []
    sa_meta: List[Dict[str, Any]] = []
    sb_tasks: List[Tuple[str, str, str, int, float]] = []
    sb_meta: List[Dict[str, Any]] = []

    for fentry in mf["included_files"]:
        fp = bench_dir / fentry["relative_file"]
        act_sha = _sha256_file(fp)
        if act_sha != fentry["sha256"]:
            raise RuntimeError(f"SHA-256 mismatch on {fentry['relative_file']}: {act_sha} != {fentry['sha256']}")
        with fp.open(encoding="utf-8") as f:
            for ln in f:
                r = json.loads(ln)
                tsk = (r["qid"], r["obf"], r["out"], int(r["width"]), timeout_s)
                if fentry["suite"] == "suite_a":
                    sa_tasks.append(tsk)
                    sa_meta.append(r)
                else:
                    sb_tasks.append(tsk)
                    sb_meta.append(r)

    t0 = time.perf_counter()
    print(f"[subset_repro] Running Suite A redistributable subset ({len(sa_tasks)} rows) on {workers} workers...", flush=True)
    with HardKillWorkerPool(workers=workers, label="repro_sa") as pool_a:
        sa_res = list(pool_a.imap_cert_pairs(sa_tasks))
        sa_iso = pool_a.stats()
    sa_elapsed = round(time.perf_counter() - t0, 2)

    t1 = time.perf_counter()
    print(f"[subset_repro] Running Suite B redistributable subset ({len(sb_tasks)} rows) on {workers} workers...", flush=True)
    with HardKillWorkerPool(workers=workers, label="repro_sb") as pool_b:
        sb_res = list(pool_b.imap_cert_pairs(sb_tasks))
        sb_iso = pool_b.stats()
    sb_elapsed = round(time.perf_counter() - t1, 2)

    sb2_meta = [m for m in sb_meta if m.get("out_differs_from_obf")]
    sb2_res = [r for m, r in zip(sb_meta, sb_res) if m.get("out_differs_from_obf")]

    comp_a = _compare_cohort("suite_a_redistributable_5228", sa_meta, sa_res)
    comp_b1 = _compare_cohort("suite_b1_redistributable_8983", sb_meta, sb_res)
    comp_b2 = _compare_cohort("suite_b2_redistributable_8523", sb2_meta, sb2_res)

    print(
        f"[subset_repro] Suite A: {comp_a['repro_certified_proved']}/{comp_a['n_rows']} ({comp_a['repro_certified_pct']}%) "
        f"[J2: {comp_a['j2_frozen_certified_proved']}, cert_flips={comp_a['certified_flip_count']}, "
        f"verdict_flips={comp_a['verdict_flip_count']}] in {sa_elapsed}s",
        flush=True,
    )
    print(
        f"[subset_repro] Suite B1: {comp_b1['repro_certified_proved']}/{comp_b1['n_rows']} ({comp_b1['repro_certified_pct']}%) "
        f"[J2: {comp_b1['j2_frozen_certified_proved']}, cert_flips={comp_b1['certified_flip_count']}, "
        f"verdict_flips={comp_b1['verdict_flip_count']}] in {sb_elapsed}s",
        flush=True,
    )
    return {
        "bench_manifest_sha256": _sha256_file(mf_path),
        "suite_a_elapsed_s": sa_elapsed,
        "suite_b_elapsed_s": sb_elapsed,
        "suite_a_isolation": sa_iso,
        "suite_b_isolation": sb_iso,
        "suite_a": comp_a,
        "suite_b1": comp_b1,
        "suite_b2": comp_b2,
    }


def eval_suite_c_rebuilt(workers: int, timeout_s: float) -> Dict[str, Any]:
    splits_p = ROOT / "data" / "third_party" / "splits.jsonl"
    mf_p = ROOT / "data" / "third_party" / "MANIFEST.json"
    j2_idx_p = ROOT / "benchmarks" / "j2_suite_c_verdicts_redacted.jsonl.gz"

    if not splits_p.exists():
        raise FileNotFoundError("Missing data/third_party/splits.jsonl (run fetch_third_party_datasets.py & rebuild_redacted_benchmarks.py first).")
    sp_sha = _sha256_file(splits_p)
    if not sp_sha.startswith(EXPECTED_PREFIX_SPLITS):
        raise RuntimeError(f"splits.jsonl SHA-256 {sp_sha} != expected prefix {EXPECTED_PREFIX_SPLITS}")

    # Load frozen J2 Suite C verdicts indexed by qid
    j2_by_qid: Dict[str, Dict[str, Any]] = {}
    with gzip.open(j2_idx_p, "rt", encoding="utf-8") as gf:
        for ln in gf:
            r = json.loads(ln)
            j2_by_qid[r["qid"]] = r

    # Load raw expression pairs from fetched datasets
    mf = json.loads(mf_p.read_text(encoding="utf-8"))
    raw_by_ds_idx: Dict[Tuple[str, int], Tuple[str, str, int]] = {}
    for ds in mf["datasets"]:
        did = ds["dataset_id"]
        bw = int(ds["bitwidth"])
        for ridx, obf_s, gt_s in iter_dataset_rows(ds):
            raw_by_ds_idx[(did, ridx)] = (obf_s, gt_s, bw)

    tasks: List[Tuple[str, str, str, int, float]] = []
    metas: List[Dict[str, Any]] = []
    with splits_p.open(encoding="utf-8") as sf:
        for ln in sf:
            rec = json.loads(ln)
            if rec["split"] != "test":
                continue
            did = rec["dataset_id"]
            ridx = int(rec["row_idx"])
            qid = f"test:{did}#{ridx}"
            obf_s, gt_s, bw = raw_by_ds_idx[(did, ridx)]
            j2r = j2_by_qid[qid]
            tasks.append((qid, obf_s, gt_s, bw, timeout_s))
            metas.append(
                {
                    "qid": qid,
                    "row_class": rec["row_class"],
                    "j2_verdict": j2r["verdict"],
                    "j2_j1_certified_nosmt": j2r["j1_certified_nosmt"],
                    "j2_j1_total_nosmt": j2r["j1_total_nosmt"],
                    "j2_stage": j2r["stage"],
                    "j2_ms": j2r["ms"],
                }
            )

    t0 = time.perf_counter()
    print(f"[subset_repro] Running rebuilt Suite C ({len(tasks)} test rows) on {workers} workers...", flush=True)
    with HardKillWorkerPool(workers=workers, label="repro_sc") as pool_c:
        sc_res = list(pool_c.imap_cert_pairs(tasks))
        sc_iso = pool_c.stats()
    sc_elapsed = round(time.perf_counter() - t0, 2)

    in_meta = [m for m in metas if m["row_class"] == "IN"]
    in_res = [r for m, r in zip(metas, sc_res) if m["row_class"] == "IN"]
    out_meta = [m for m in metas if m["row_class"] == "OUT"]
    out_res = [r for m, r in zip(metas, sc_res) if m["row_class"] == "OUT"]

    comp_all = _compare_cohort("suite_c_all_69872", metas, sc_res)
    comp_in = _compare_cohort("suite_c_test_IN_63757", in_meta, in_res)
    comp_out = _compare_cohort("suite_c_test_OUT_6115", out_meta, out_res)

    print(
        f"[subset_repro] Suite C: all={comp_all['repro_certified_proved']}/{comp_all['n_rows']} "
        f"(IN={comp_in['repro_certified_proved']}/{comp_in['n_rows']}, OUT={comp_out['repro_certified_proved']}/{comp_out['n_rows']}), "
        f"cert_flips={comp_all['certified_flip_count']}, verdict_flips={comp_all['verdict_flip_count']} in {sc_elapsed}s",
        flush=True,
    )
    return {
        "splits_jsonl_sha256": sp_sha,
        "suite_c_elapsed_s": sc_elapsed,
        "suite_c_isolation": sc_iso,
        "suite_c_all": comp_all,
        "suite_c_in": comp_in,
        "suite_c_out": comp_out,
    }


def main() -> int:
    ap = argparse.ArgumentParser(description="Standalone Subset & Suite C Reproduction Harness (DIRECTIVE_06B §2.1).")
    ap.add_argument(
        "--bench-data-dir",
        type=str,
        default=None,
        help="Path to mba-equiv-cert-benchmarks (defaults to ../mba-equiv-cert-benchmarks when --suite-c is not set)",
    )
    ap.add_argument("--suite-c", action="store_true", help="Evaluate rebuilt Suite C (splits.jsonl test split)")
    ap.add_argument("--workers", type=int, default=8)
    ap.add_argument("--timeout-s", type=float, default=10.0)
    ap.add_argument("--out-json", type=str, default=None, help="Optional summary JSON output path")
    args = ap.parse_args()

    if not args.bench_data_dir and not args.suite_c:
        args.bench_data_dir = str(ROOT.parent / "mba-equiv-cert-benchmarks")

    load_start = [round(x, 3) for x in os.getloadavg()]
    t_start = time.perf_counter()
    summary: Dict[str, Any] = {
        "section": "DIRECTIVE_06B_Section_2_1_Clean_Copy_Isolated_Reproduction",
        "provenance": {
            **_git_info_optional(),
            "workers": args.workers,
            "timeout_s": args.timeout_s,
            "load_avg_start": load_start,
            "started_at_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(timespec="seconds"),
        },
    }

    contradictions_total = 0
    cert_failures_total = 0

    if args.bench_data_dir:
        b_res = eval_bench_data_subset(Path(args.bench_data_dir).resolve(), args.workers, args.timeout_s)
        summary["redistributable_subset"] = b_res
        contradictions_total += (
            b_res["suite_a"]["semantic_contradictions_vs_j2"]
            + b_res["suite_b1"]["semantic_contradictions_vs_j2"]
        )
        cert_failures_total += (
            b_res["suite_a"]["cert_verify_failures"]
            + b_res["suite_b1"]["cert_verify_failures"]
        )

    if args.suite_c:
        c_res = eval_suite_c_rebuilt(args.workers, args.timeout_s)
        summary["suite_c_rebuilt"] = c_res
        contradictions_total += c_res["suite_c_all"]["semantic_contradictions_vs_j2"]
        cert_failures_total += c_res["suite_c_all"]["cert_verify_failures"]

    summary["provenance"]["load_avg_end"] = [round(x, 3) for x in os.getloadavg()]
    summary["provenance"]["total_elapsed_s"] = round(time.perf_counter() - t_start, 2)
    summary["semantic_contradictions_total"] = contradictions_total
    summary["cert_verify_failures_total"] = cert_failures_total

    if args.out_json:
        out_p = Path(args.out_json)
        out_p.parent.mkdir(parents=True, exist_ok=True)
        out_p.write_text(json.dumps(summary, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")

    return 0 if (contradictions_total == 0 and cert_failures_total == 0) else 1


if __name__ == "__main__":
    raise SystemExit(main())
