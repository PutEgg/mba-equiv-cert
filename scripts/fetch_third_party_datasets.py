#!/usr/bin/env python3
"""Download non-bundled third-party MBA benchmark datasets from their upstream repositories
and verify exact SHA-256 digests against `data/third_party/MANIFEST.json`.

This script does NOT run during offline tests; run it explicitly when reconstructing the full
55-dataset ground-truth benchmark (`87,525` rows) from upstream sources.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from typing import Dict, Tuple

ROOT = Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from scripts.upstream_repos import DATASET_FETCH_REPO_NAMES, UPSTREAM_REPOS_ALL

MANIFEST_PATH = ROOT / "data" / "third_party" / "MANIFEST.json"

UPSTREAM_REPOS: Dict[str, Tuple[str, str]] = {
    name: (UPSTREAM_REPOS_ALL[name]["url"], UPSTREAM_REPOS_ALL[name]["commit"])
    for name in DATASET_FETCH_REPO_NAMES
}


def _sha256_file(p: Path) -> str:
    h = hashlib.sha256()
    with p.open("rb") as f:
        while True:
            blk = f.read(1 << 20)
            if not blk:
                break
            h.update(blk)
    return h.hexdigest()


def _clone_at(name: str, url: str, commit: str, dst: Path, timeout_s: int = 300) -> None:
    env = dict(os.environ)
    env["GIT_TERMINAL_PROMPT"] = "0"
    rel_dst = str(dst.relative_to(ROOT)) if dst.is_relative_to(ROOT) else str(dst)
    if not dst.exists():
        try:
            subprocess.run(
                ["git", "clone", url, rel_dst],
                cwd=str(ROOT),
                check=True,
                env=env,
                timeout=timeout_s,
            )
        except (subprocess.CalledProcessError, subprocess.TimeoutExpired) as exc:
            if dst.exists():
                shutil.rmtree(dst, ignore_errors=True)
            sys.stderr.write(
                f"ERROR: failed to clone upstream repository '{name}' from '{url}': {exc}\n"
            )
            raise SystemExit(1) from exc
    if commit != "HEAD":
        try:
            subprocess.run(
                ["git", "-C", rel_dst, "checkout", commit],
                cwd=str(ROOT),
                check=True,
                env=env,
                timeout=timeout_s,
            )
        except (subprocess.CalledProcessError, subprocess.TimeoutExpired) as exc:
            sys.stderr.write(
                f"ERROR: failed to checkout commit '{commit}' for repository '{name}' ({url}): {exc}\n"
            )
            raise SystemExit(1) from exc


def main() -> int:
    ap = argparse.ArgumentParser(description="Fetch upstream third-party MBA datasets and verify SHA-256 hashes.")
    ap.add_argument(
        "--cache-dir",
        type=str,
        default=str(ROOT / "third_party" / "_upstream_clones"),
        help="Directory to clone upstream benchmark repositories into",
    )
    ap.add_argument(
        "--timeout-s",
        type=int,
        default=300,
        help="Timeout in seconds for each git clone / checkout operation",
    )
    ap.add_argument("--verify-only", action="store_true", help="Only verify already-present dataset files")
    args = ap.parse_args()

    mf = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
    cache_dir = Path(args.cache_dir)

    if not args.verify_only:
        cache_dir.mkdir(parents=True, exist_ok=True)
        for name, (url, commit) in UPSTREAM_REPOS.items():
            print(f"[fetch] {name} ({url} @ {commit})...", flush=True)
            _clone_at(name, url, commit, cache_dir / name, timeout_s=args.timeout_s)

        # Map each MANIFEST dataset from the cloned upstream repositories
        for ds in mf["datasets"]:
            dst = ROOT / ds["path"]
            if dst.exists() and _sha256_file(dst) == ds["sha256"]:
                continue
            ds_id = ds["dataset_id"]
            fname = Path(ds["path"]).name
            cand = None
            if ds_id.startswith("gamba__"):
                c1 = cache_dir / "GAMBA" / "experiments" / "datasets" / fname
                c2 = cache_dir / "GAMBA" / "experiments" / "datasets" / "bonus" / fname
                c3 = cache_dir / "CoBRA" / "test" / "datasets" / "gamba" / fname
                cand = c1 if c1.exists() else (c2 if c2.exists() else c3)
            elif ds_id.startswith("pldi__"):
                c_full = cache_dir / "MBA-Solver" / "full-dataset" / fname
                if c_full.exists():
                    cand = c_full
                else:
                    for p in sorted((cache_dir / "MBA-Solver").rglob(fname)):
                        cand = p
                        break
            elif ds_id == "mba_blast__dataset2_64bit":
                cand = cache_dir / "MBA-Blast" / "dataset" / "dataset2_64bit.txt"
            elif ds_id.startswith("mba_obfuscator__"):
                cand = cache_dir / "MBA-Obfuscator" / "samples" / fname
            elif ds_id == "samba__results_gamba":
                cand = cache_dir / "SaMBA" / "complexity analysis" / "results_gamba.csv"
            elif ds_id == "cobra__obfuscatorx":
                cand = cache_dir / "CoBRA" / "test" / "datasets" / "obfuscatorx.txt"
            elif ds_id == "cobra__blast_dataset1":
                cand = cache_dir / "CoBRA" / "test" / "datasets" / "simba" / "blast_dataset1.txt"
            elif ds_id.startswith("cobra__simba_"):
                sub = ds_id[len("cobra__simba_") :] + ".txt"
                cand = cache_dir / "CoBRA" / "test" / "datasets" / "simba" / sub
            elif ds_id.startswith("msimba__"):
                cand = cache_dir / "MSiMBA" / "MSiMBA" / "Datasets" / fname
            elif ds_id.startswith("simplifier__"):
                cand = cache_dir / "Simplifier" / "Simplifier" / "Datasets" / fname

            if cand is not None and cand.exists():
                dst.parent.mkdir(parents=True, exist_ok=True)
                shutil.copy2(cand, dst)

    ok_cnt = 0
    missing = []
    bad_hash = []
    for ds in mf["datasets"]:
        dst = ROOT / ds["path"]
        if not dst.exists():
            missing.append(ds["dataset_id"])
            continue
        act = _sha256_file(dst)
        if act != ds["sha256"]:
            bad_hash.append((ds["dataset_id"], act, ds["sha256"]))
        else:
            ok_cnt += 1

    print(f"Verified {ok_cnt}/{len(mf['datasets'])} datasets against MANIFEST.json SHA-256 digests.")
    if bad_hash:
        for did, act, exp in bad_hash:
            sys.stderr.write(f"SHA-256 MISMATCH on {did}: {act} != {exp}\n")
        return 1
    if missing:
        print(f"Missing {len(missing)} non-bundled datasets (run without --verify-only to fetch).")
        return 2 if args.verify_only else 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
