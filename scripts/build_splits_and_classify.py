#!/usr/bin/env python3
"""Pre-evaluation dataset loader, syntactic IN/OUT classifier, and deduplicated dev/test splitter.

Implements:
  - BRIEF Section 5 split: row_idx % 5 == 0 -> dev, else test
  - DIRECTIVE_01 Revision B: syntactic IN/OUT classification (neither side has nonconst*nonconst,
    nonconst shift-left, right shift, rotate, div, mod -> IN; else OUT)
  - DIRECTIVE_01 Revision C: cross-dataset dedup on whitespace-normalized obfuscated expr hash;
    if ANY row with that hash lands in dev, ALL rows with that hash are assigned to dev.

Must be committed BEFORE any evaluation touches third-party datasets.
"""

from __future__ import annotations

import csv
import hashlib
import json
import sys
from collections import Counter, defaultdict
from pathlib import Path
from typing import Dict, Iterator, List, Tuple

csv.field_size_limit(sys.maxsize)

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))

from src.ir import classify_pair
from src.parser import ParseError, normalize_whitespace, parse_pair

MANIFEST_PATH = ROOT / "data" / "third_party" / "MANIFEST.json"
SPLITS_JSONL = ROOT / "data" / "third_party" / "splits.jsonl"
SPLITS_SUMMARY = ROOT / "data" / "third_party" / "splits_summary.json"


def iter_dataset_rows(ds_meta: dict) -> Iterator[Tuple[int, str, str]]:
    """Yield (0-based data row index, obf_str, gt_str) for every data row of a dataset."""
    p = ROOT / ds_meta["path"]
    fmt = ds_meta["format"]
    oc = ds_meta["obf_col"]
    gc = ds_meta["gt_col"]

    if fmt == "csv_samba":
        with p.open(newline="", encoding="utf-8", errors="replace") as f:
            r = csv.reader(f)
            next(r, None)
            idx = 0
            for row in r:
                if len(row) > max(oc, gc) and row[oc].strip():
                    yield idx, row[oc].strip(), row[gc].strip()
                    idx += 1
        return

    sep = "\t" if fmt == "tab_pair" else ","
    idx = 0
    with p.open(encoding="utf-8", errors="replace") as f:
        for line in f:
            s = line.strip()
            if not s or s.startswith("#"):
                continue
            parts = s.split(sep)
            obf = parts[oc].strip() if len(parts) > oc else ""
            gt = parts[gc].strip() if len(parts) > gc else ""
            yield idx, obf, gt
            idx += 1


def main() -> int:
    manifest = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
    records: List[dict] = []
    dev_hashes: set[str] = set()
    hash_counts: Counter[str] = Counter()

    # Pass 1: parse, classify IN/OUT, compute whitespace-normalized obf hash & initial mod-5 split
    for ds in manifest["datasets"]:
        ds_id = ds["dataset_id"]
        bw = ds["bitwidth"]
        for row_idx, obf, gt in iter_dataset_rows(ds):
            norm = normalize_whitespace(obf)
            obf_hash = hashlib.sha256(norm.encode("utf-8")).hexdigest()
            hash_counts[obf_hash] += 1
            init_split = "dev" if (row_idx % 5 == 0) else "test"
            if init_split == "dev":
                dev_hashes.add(obf_hash)

            parse_ok = True
            parse_err = None
            row_class = "PARSE_ERROR"
            out_reasons: List[str] = []
            n_vars = 0
            obf_nodes = 0
            gt_nodes = 0
            try:
                d1, d2, names = parse_pair(obf, gt)
                row_class, out_reasons = classify_pair(d1, d2)
                n_vars = len(names)
                obf_nodes = d1.size()
                gt_nodes = d2.size()
            except ParseError as exc:
                parse_ok = False
                parse_err = str(exc)[:120]

            records.append(
                {
                    "dataset_id": ds_id,
                    "row_idx": row_idx,
                    "bitwidth": bw,
                    "obf_hash": obf_hash,
                    "init_split": init_split,
                    "parse_ok": parse_ok,
                    "parse_error": parse_err,
                    "row_class": row_class,
                    "out_reasons": out_reasons,
                    "n_vars": n_vars,
                    "obf_nodes": obf_nodes,
                    "gt_nodes": gt_nodes,
                }
            )

    # Pass 2: Revision C cross-dataset dedup promotion to dev
    promoted_to_dev = 0
    per_ds_stats: Dict[str, Counter] = defaultdict(Counter)
    overall = Counter()
    reason_counts = Counter()

    with SPLITS_JSONL.open("w", encoding="utf-8") as fout:
        for rec in records:
            final_split = "dev" if rec["obf_hash"] in dev_hashes else "test"
            if rec["init_split"] == "test" and final_split == "dev":
                promoted_to_dev += 1
            rec["split"] = final_split
            fout.write(json.dumps(rec, separators=(",", ":")) + "\n")

            ds_id = rec["dataset_id"]
            c = per_ds_stats[ds_id]
            c["total"] += 1
            c[f"split_{final_split}"] += 1
            c[f"class_{rec['row_class']}"] += 1
            c[f"{final_split}_{rec['row_class']}"] += 1

            overall["total"] += 1
            overall[f"split_{final_split}"] += 1
            overall[f"class_{rec['row_class']}"] += 1
            overall[f"{final_split}_{rec['row_class']}"] += 1
            for r in rec["out_reasons"]:
                reason_counts[r] += 1

    splits_sha = hashlib.sha256(SPLITS_JSONL.read_bytes()).hexdigest()
    summary = {
        "schema_version": "1.0",
        "manifest_sha256": hashlib.sha256(MANIFEST_PATH.read_bytes()).hexdigest(),
        "splits_jsonl_path": "data/third_party/splits.jsonl",
        "splits_jsonl_sha256": splits_sha,
        "unique_obf_hashes": len(hash_counts),
        "duplicate_rows_promoted_to_dev": promoted_to_dev,
        "overall": dict(sorted(overall.items())),
        "out_of_class_reason_counts": dict(sorted(reason_counts.items())),
        "per_dataset": {k: dict(sorted(v.items())) for k, v in sorted(per_ds_stats.items())},
    }
    SPLITS_SUMMARY.write_text(json.dumps(summary, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(f"Classified {overall['total']} rows across {len(per_ds_stats)} datasets.")
    print(f"Overall: {dict(sorted(overall.items()))}")
    print(f"Promoted to dev by cross-dataset dedup: {promoted_to_dev}")
    print(f"Out-of-class reasons: {dict(sorted(reason_counts.items()))}")
    print(f"splits.jsonl SHA-256: {splits_sha}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
