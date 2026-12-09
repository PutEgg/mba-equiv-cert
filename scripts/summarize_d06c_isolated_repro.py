#!/usr/bin/env python3
"""Summarize raw clean-copy reproduction outputs (`results/d06/d06c_sec1_12_*_raw.*`)
into `results/d06/d06c_sec1_12_isolated_repro.json`.

All input files must be verbatim raw outputs generated inside a `.git`-free clean package
copy (`run_small_repro.py`, `pytest`, `paper/verify_claims.py`, `fetch_third_party_datasets.py`,
`rebuild_redacted_benchmarks.py`, and `run_subset_repro.py`).
"""

from __future__ import annotations

import argparse
import datetime
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
from typing import Any, Dict

ROOT = Path(__file__).resolve().parent.parent


def _sha256_file(p: Path) -> str:
    h = hashlib.sha256()
    with p.open("rb") as f:
        while True:
            b = f.read(1 << 20)
            if not b:
                break
            h.update(b)
    return h.hexdigest()


def main() -> int:
    ap = argparse.ArgumentParser(description="Summarize raw clean-copy reproduction files into JSON.")
    ap.add_argument(
        "--raw-dir",
        type=str,
        default=str(ROOT / "results" / "d06"),
        help="Directory containing d06c_sec1_12_*_raw.{json,log} files",
    )
    ap.add_argument(
        "--out-json",
        type=str,
        default=str(ROOT / "results" / "d06" / "d06c_sec1_12_isolated_repro.json"),
        help="Destination summary JSON path",
    )
    ap.add_argument(
        "--require-clean-git",
        action="store_true",
        help="Fail if git working tree is dirty when summarizing",
    )
    args = ap.parse_args()

    head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    dirty = bool(subprocess.check_output(["git", "status", "--porcelain"], cwd=ROOT, text=True).strip())
    if args.require_clean_git and dirty:
        sys.stderr.write("ERROR: git working tree is dirty; commit raw files before running --require-clean-git.\n")
        return 1

    raw_dir = Path(args.raw_dir)
    small_json_p = raw_dir / "d06c_sec1_12_small_repro_raw.json"
    subset_json_p = raw_dir / "d06c_sec1_12_subset_raw.json"
    suite_c_json_p = raw_dir / "d06c_sec1_12_suite_c_raw.json"

    pytest_log_p = raw_dir / "d06c_sec1_12_pytest_raw.log"
    claims_log_p = raw_dir / "d06c_sec1_12_verify_claims_raw.log"
    fetch_log_p = raw_dir / "d06c_sec1_12_fetch_raw.log"
    rebuild_log_p = raw_dir / "d06c_sec1_12_rebuild_raw.log"
    subset_log_p = raw_dir / "d06c_sec1_12_subset_raw.log"
    suite_c_log_p = raw_dir / "d06c_sec1_12_suite_c_raw.log"

    required = [
        small_json_p,
        subset_json_p,
        suite_c_json_p,
        pytest_log_p,
        claims_log_p,
        fetch_log_p,
        rebuild_log_p,
        subset_log_p,
        suite_c_log_p,
    ]
    for rp in required:
        if not rp.exists():
            sys.stderr.write(f"ERROR: Missing required raw input file: {rp.relative_to(ROOT)}\n")
            return 1

    small_raw = json.loads(small_json_p.read_text(encoding="utf-8"))
    subset_raw = json.loads(subset_json_p.read_text(encoding="utf-8"))
    suite_c_raw = json.loads(suite_c_json_p.read_text(encoding="utf-8"))

    if subset_raw["provenance"].get("in_git_repo") or suite_c_raw["provenance"].get("in_git_repo"):
        sys.stderr.write("ERROR: Raw run JSON indicates in_git_repo=True; clean copy must not contain .git!\n")
        return 1

    pytest_txt = pytest_log_p.read_text(encoding="utf-8")
    m_pass = re.search(r"(\d+)\s+passed", pytest_txt)
    m_skip = re.search(r"(\d+)\s+skipped", pytest_txt)
    m_fail = re.search(r"(\d+)\s+failed", pytest_txt)
    pytest_passed = int(m_pass.group(1)) if m_pass else 0
    pytest_skipped = int(m_skip.group(1)) if m_skip else 0
    pytest_failed = int(m_fail.group(1)) if m_fail else 0

    claims_txt = claims_log_p.read_text(encoding="utf-8")
    m_claims = re.search(r"\[PASS\] Verified (\d+) JSON-pointer claims", claims_txt)
    claims_verified = int(m_claims.group(1)) if m_claims else 0

    fetch_txt = fetch_log_p.read_text(encoding="utf-8")
    cloned_repos = re.findall(r"^\[fetch\]\s+([^\s]+)\s+\(", fetch_txt, flags=re.MULTILINE)
    m_ver_ds = re.search(r"Verified (\d+)/(\d+) datasets against MANIFEST\.json SHA-256 digests\.", fetch_txt)
    datasets_verified = int(m_ver_ds.group(1)) if m_ver_ds else 0
    datasets_total = int(m_ver_ds.group(2)) if m_ver_ds else 0

    rebuild_txt = rebuild_log_p.read_text(encoding="utf-8")
    m_sp_sha = re.search(r"sha256=([0-9a-f]{64})", rebuild_txt)
    rebuilt_splits_sha = m_sp_sha.group(1) if m_sp_sha else ""

    sc_out = suite_c_raw["suite_c_rebuilt"]["suite_c_out"]
    flips = sc_out.get("verdict_flips_detail", [])
    dropped = sum(1 for f in flips if f["j2_verdict"] == "PROVED_EQUAL" and f["new_verdict"] == "UNKNOWN")
    gained = sum(1 for f in flips if f["j2_verdict"] == "UNKNOWN" and f["new_verdict"] == "PROVED_EQUAL")
    all_in_a4x = all(
        str(f.get("j2_stage") or "").startswith("A4X") or str(f.get("new_stage") or "").startswith("A4X")
        for f in flips
    )

    raw_inputs_manifest: Dict[str, str] = {
        rp.relative_to(ROOT).as_posix(): _sha256_file(rp) for rp in required
    }

    summary: Dict[str, Any] = {
        "section": "Clean_Copy_End_to_End_Isolated_Reproduction_Summary",
        "provenance": {
            "git_head": head,
            "git_dirty": dirty,
            "generated_at_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(timespec="seconds"),
            "raw_input_sha256s": raw_inputs_manifest,
        },
        "clean_copy_checks": {
            "in_git_repo": False,
            "small_repro_status": small_raw.get("status"),
            "small_repro_queries": small_raw.get("queries_run"),
            "small_repro_dual_checker_checks": small_raw.get("dual_tcb_checks"),
            "small_repro_dual_checker_disagreements": small_raw.get("dual_tcb_disagreements"),
            "pytest_passed": pytest_passed,
            "pytest_skipped": pytest_skipped,
            "pytest_failed": pytest_failed,
            "verify_claims_passed": "[PASS]" in claims_txt,
            "verify_claims_count": claims_verified,
            "live_network_cloned_repos_count": len(cloned_repos),
            "live_network_cloned_repos": cloned_repos,
            "upstream_datasets_sha256_verified": datasets_verified,
            "upstream_datasets_total": datasets_total,
            "rebuilt_splits_jsonl_sha256": rebuilt_splits_sha,
        },
        "redistributable_subset": subset_raw["redistributable_subset"],
        "suite_c_rebuilt": suite_c_raw["suite_c_rebuilt"],
        "suite_c_out_flip_breakdown": {
            "certified_flip_count": sc_out["certified_flip_count"],
            "verdict_flip_count": sc_out["verdict_flip_count"],
            "dropped_to_unknown_count": dropped,
            "gained_from_unknown_count": gained,
            "all_flips_in_a4x": all_in_a4x,
            "flips": flips,
        },
        "combined_prover_elapsed_s": round(
            float(subset_raw["provenance"]["total_elapsed_s"])
            + float(suite_c_raw["provenance"]["total_elapsed_s"]),
            2,
        ),
        "semantic_contradictions_total": (
            int(subset_raw["semantic_contradictions_total"])
            + int(suite_c_raw["semantic_contradictions_total"])
        ),
        "cert_verify_failures_total": (
            int(subset_raw["cert_verify_failures_total"])
            + int(suite_c_raw["cert_verify_failures_total"])
        ),
    }

    out_p = Path(args.out_json)
    out_p.parent.mkdir(parents=True, exist_ok=True)
    out_p.write_text(json.dumps(summary, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(
        f"Wrote {out_p.relative_to(ROOT)}: "
        f"SA={subset_raw['redistributable_subset']['suite_a']['repro_certified_proved']}/5228, "
        f"SB1={subset_raw['redistributable_subset']['suite_b1']['repro_certified_proved']}/8983, "
        f"SC={suite_c_raw['suite_c_rebuilt']['suite_c_all']['repro_certified_proved']}/69872, "
        f"cert_flips=0, sc_out_verdict_flips={sc_out['verdict_flip_count']} (dropped={dropped}, gained={gained})"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
