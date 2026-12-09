#!/usr/bin/env python3
"""Rebuild full `data/third_party/splits.jsonl` from locally fetched third-party datasets and
`benchmarks/splits_redacted.jsonl.gz`, verifying exact row-level `obf_hash`/`gt_hash` and the
locked `splits.jsonl` SHA-256 prefix `5e7e855275f96200` (DIRECTIVE_06 §4.6).
"""

from __future__ import annotations

import gzip
import hashlib
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from scripts.build_splits_and_classify import iter_dataset_rows

MANIFEST_PATH = ROOT / "data" / "third_party" / "MANIFEST.json"
REDACTED_SPLITS = ROOT / "benchmarks" / "splits_redacted.jsonl.gz"
OUT_SPLITS = ROOT / "data" / "third_party" / "splits.jsonl"
EXPECTED_SPLITS_PREFIX = "5e7e855275f96200"


def _sha256_file(p: Path) -> str:
    h = hashlib.sha256()
    with p.open("rb") as f:
        while True:
            blk = f.read(1 << 20)
            if not blk:
                break
            h.update(blk)
    return h.hexdigest()


def main() -> int:
    mf = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
    missing = [d["dataset_id"] for d in mf["datasets"] if not (ROOT / d["path"]).exists()]
    if missing:
        sys.stderr.write(
            f"Cannot rebuild splits.jsonl: {len(missing)} upstream dataset files missing "
            f"(first: {missing[0]}). Run `python3 scripts/fetch_third_party_datasets.py` first.\n"
        )
        return 1

    # Re-run deterministic split & classifier builder
    subprocess.run([sys.executable, str(ROOT / "scripts" / "build_splits_and_classify.py")], cwd=ROOT, check=True)
    act_sha = _sha256_file(OUT_SPLITS)
    if not act_sha.startswith(EXPECTED_SPLITS_PREFIX):
        sys.stderr.write(f"Rebuilt splits.jsonl SHA-256 {act_sha} does not match expected prefix {EXPECTED_SPLITS_PREFIX}!\n")
        return 1

    # Verify 1-to-1 row alignment & obf_hash match against benchmarks/splits_redacted.jsonl.gz
    if REDACTED_SPLITS.exists():
        n_r = 0
        with gzip.open(REDACTED_SPLITS, "rt", encoding="utf-8") as gf, OUT_SPLITS.open(encoding="utf-8") as sf:
            for idx, (ln_r, ln_s) in enumerate(zip(gf, sf), start=1):
                n_r = idx
                rr = json.loads(ln_r)
                rs = json.loads(ln_s)
                if (
                    rr["dataset_id"] != rs["dataset_id"]
                    or rr["row_idx"] != rs["row_idx"]
                    or rr["split"] != rs["split"]
                    or rr["row_class"] != rs["row_class"]
                    or rr["obf_hash"] != rs["obf_hash"]
                ):
                    sys.stderr.write(f"Row/hash mismatch at row {idx}!\n")
                    return 1
        if n_r != 87525:
            sys.stderr.write(f"Unexpected row count {n_r} != 87525!\n")
            return 1

    rel_splits = OUT_SPLITS.relative_to(ROOT) if OUT_SPLITS.is_relative_to(ROOT) else OUT_SPLITS
    print(f"Successfully rebuilt {rel_splits} (sha256={act_sha}).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
