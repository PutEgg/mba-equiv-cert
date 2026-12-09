#!/usr/bin/env python3
"""Summarize benchmark dataset license counts directly from `data/third_party/MANIFEST.json`
into `results/d06/d06c_sec1_17_manifest_license_counts.json`.

This script ships in the exported package and requires only `data/third_party/MANIFEST.json`.
"""

from __future__ import annotations

import argparse
from collections import Counter
import datetime
import json
from pathlib import Path
import subprocess
from typing import Any, Dict

ROOT = Path(__file__).resolve().parent.parent


def _git_provenance(require_clean: bool) -> Dict[str, Any]:
    git_dir = ROOT / ".git"
    if not git_dir.exists():
        return {
            "git_head": "exported_clean_tree_no_git",
            "git_dirty": False,
            "generated_at_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(timespec="seconds"),
        }
    head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    dirty_str = subprocess.check_output(["git", "status", "--porcelain"], cwd=ROOT, text=True).strip()
    dirty = bool(dirty_str)
    if require_clean and dirty:
        raise RuntimeError(f"Git working tree is dirty:\n{dirty_str}")
    return {
        "git_head": head,
        "git_dirty": dirty,
        "generated_at_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(timespec="seconds"),
    }


def main() -> int:
    ap = argparse.ArgumentParser(description="Summarize dataset license counts from data/third_party/MANIFEST.json.")
    ap.add_argument(
        "--manifest",
        type=str,
        default=str(ROOT / "data" / "third_party" / "MANIFEST.json"),
    )
    ap.add_argument(
        "--out-json",
        type=str,
        default=str(ROOT / "results" / "d06" / "d06c_sec1_17_manifest_license_counts.json"),
    )
    ap.add_argument("--require-clean-git", action="store_true")
    args = ap.parse_args()

    prov = _git_provenance(args.require_clean_git)
    mf = json.loads(Path(args.manifest).read_text(encoding="utf-8"))
    datasets = mf["datasets"]

    total = len(datasets)
    permissive = sum(1 for d in datasets if bool(d.get("redistributable_raw")))
    non_permissive = total - permissive
    by_lic = Counter(str(d.get("license", "UNKNOWN")) for d in datasets)

    out_obj = {
        "section": "Manifest_Dataset_License_Summary",
        "provenance": prov,
        "manifest_path": "data/third_party/MANIFEST.json",
        "total_datasets": total,
        "permissive_redistributable_datasets": permissive,
        "non_permissive_datasets": non_permissive,
        "datasets_by_effective_license": dict(sorted(by_lic.items())),
    }

    out_p = Path(args.out_json)
    out_p.parent.mkdir(parents=True, exist_ok=True)
    out_p.write_text(json.dumps(out_obj, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(
        f"Summarized MANIFEST.json: total={total}, permissive={permissive}, non_permissive={non_permissive}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
