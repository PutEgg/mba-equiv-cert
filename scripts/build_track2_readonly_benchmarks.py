#!/usr/bin/env python3
"""Build read-only Track-2 manifests + SHA-256 indices in `benchmarks/track2_readonly/`,
redacted split index `data/third_party/splits_redacted.jsonl.gz`, and permissive small-repro
benchmark `benchmarks/permissive_repro_sample.jsonl` (DIRECTIVE_06 §§4.5–4.6).

Strictly read-only on `../mba_neurosym_lab` (zero modifications to Track-2 repo).
Retains raw third-party expressions ONLY from permissive `MIT`-licensed `MBA-Obfuscator`
(`mba_obfuscator__ground.linear.{nonpoly,poly}`).
"""

from __future__ import annotations

import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import sys
from typing import Any, Dict, List

ROOT = Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from scripts.build_splits_and_classify import iter_dataset_rows

PERMISSIVE_DATASET_IDS = frozenset(
    {
        "mba_obfuscator__ground.linear.nonpoly",
        "mba_obfuscator__ground.linear.poly",
    }
)
PERMISSIVE_TRACK2_DATASETS = frozenset(
    {
        "MBA-Obf-NonPoly",
        "MBA-Obf-Poly",
    }
)


def _sha256_bytes(b: bytes) -> str:
    return hashlib.sha256(b).hexdigest()


def _sha256_str(s: str) -> str:
    return hashlib.sha256(s.encode("utf-8")).hexdigest()


def _sha256_file(p: Path) -> str:
    h = hashlib.sha256()
    with p.open("rb") as f:
        while True:
            blk = f.read(1 << 20)
            if not blk:
                break
            h.update(blk)
    return h.hexdigest()


def _write_det_gzip_lines(dst: Path, lines: List[str]) -> None:
    dst.parent.mkdir(parents=True, exist_ok=True)
    with dst.open("wb") as rf:
        with gzip.GzipFile(filename="", mode="wb", fileobj=rf, compresslevel=6, mtime=0) as gf:
            for ln in lines:
                gf.write((ln + "\n").encode("utf-8"))


def main() -> int:
    t2_root = Path(os.environ.get("MBA_TRACK2_ROOT", str(ROOT.parent / "mba_neurosym_lab")))
    t2_res = t2_root / "results"
    out_dir = ROOT / "benchmarks" / "track2_readonly"
    if out_dir.exists():
        shutil.rmtree(out_dir)
    (out_dir / "hardsets_v1_manifests").mkdir(parents=True, exist_ok=True)
    (out_dir / "matrix_v1_manifests").mkdir(parents=True, exist_ok=True)

    # 1. Copy read-only manifest & summary JSONs (verified zero raw non-permissive expressions)
    hs_manifests: Dict[str, dict] = {}
    for mp in sorted((t2_res / "hardsets_v1").glob("*.manifest.json")):
        dst = out_dir / "hardsets_v1_manifests" / mp.name
        shutil.copy2(mp, dst)
        mf_obj = json.loads(mp.read_text(encoding="utf-8"))
        jp = t2_res / "hardsets_v1" / f"{mf_obj['dataset']}.jsonl"
        hs_manifests[mf_obj["dataset"]] = {
            "manifest_file": f"benchmarks/track2_readonly/hardsets_v1_manifests/{mp.name}",
            "manifest_sha256": _sha256_file(dst),
            "jsonl_sha256": _sha256_file(jp),
            "n_rows": int(mf_obj["n_rows"]),
            "n_input_expressions": int(mf_obj["n_input_expressions"]),
            "license": mf_obj.get("license", "UNSPECIFIED"),
            "redistributable_raw": False,
        }

    mx_manifests: Dict[str, dict] = {}
    for mp in sorted((t2_res / "matrix_v1").glob("*.manifest.json")):
        dst = out_dir / "matrix_v1_manifests" / mp.name
        shutil.copy2(mp, dst)
        mf_obj = json.loads(mp.read_text(encoding="utf-8"))
        stem = mp.name[: -len(".manifest.json")]
        jp = t2_res / "matrix_v1" / f"{stem}.jsonl"
        mx_manifests[stem] = {
            "manifest_file": f"benchmarks/track2_readonly/matrix_v1_manifests/{mp.name}",
            "manifest_sha256": _sha256_file(dst),
            "jsonl_sha256": _sha256_file(jp),
            "n_rows": int(mf_obj["n_rows"]),
            "redistributable_raw": False,
        }

    for summary_name in ("summary_hardsets_v1.json", "opB_neural_makeorbreak.json"):
        sp = t2_res / summary_name
        if sp.exists():
            shutil.copy2(sp, out_dir / summary_name)

    # 2. Build redacted row-hash index for deploy_queries_v1_split_global.jsonl
    dep_full = t2_res / "deploy_queries_v1_split_global.jsonl"
    dep_dedup = t2_res / "deploy_queries_v1_split_global_dedup.jsonl"
    dedup_qids = set()
    with dep_dedup.open(encoding="utf-8") as f:
        for ln in f:
            dedup_qids.add(json.loads(ln)["qid"])

    dep_redacted_lines: List[str] = []
    dep_permissive_kept = 0
    dep_redacted_cnt = 0
    with dep_full.open(encoding="utf-8") as f:
        for ln in f:
            r = json.loads(ln)
            ds = r["dataset"]
            # Keep raw `obf` ONLY if sourced directly from MIT MBA-Obfuscator AND tool is first-party symbolic_v3
            keep_raw = (ds in PERMISSIVE_TRACK2_DATASETS) and (r["tool"] == "symbolic_v3")
            rec: Dict[str, Any] = {
                "qid": r["qid"],
                "dataset": ds,
                "row_idx": r["row_idx"],
                "tool": r["tool"],
                "split": r["split"],
                "in_dedup": r["qid"] in dedup_qids,
                "simplifier_status": r["simplifier_status"],
                "width": int(r.get("width", 64)),
                "obf_sha256": _sha256_str(r["obf"]),
                "out_sha256": _sha256_str(r["out"]),
                "verifiers": {k: v["verdict"] for k, v in r.get("verifiers", {}).items()},
                "redistributable_raw": keep_raw,
            }
            if keep_raw:
                rec["obf"] = r["obf"]
                rec["out"] = r["out"]
                dep_permissive_kept += 1
            else:
                dep_redacted_cnt += 1
            dep_redacted_lines.append(json.dumps(rec, separators=(",", ":"), ensure_ascii=False))

    _write_det_gzip_lines(out_dir / "deploy_queries_v1_split_global_redacted.jsonl.gz", dep_redacted_lines)

    # 3. Build redacted row-hash index for all 10 hardsets_v1 JSONLs (all 10 are non-permissive)
    hs_redacted_lines: List[str] = []
    for ds_name in sorted(hs_manifests.keys()):
        jp = t2_res / "hardsets_v1" / f"{ds_name}.jsonl"
        with jp.open(encoding="utf-8") as f:
            for ln in f:
                r = json.loads(ln)
                rec = {
                    "qid": r["qid"],
                    "dataset": r["dataset"],
                    "row_idx": r["row_idx"],
                    "tool": r["tool"],
                    "status": r["status"],
                    "out_parseable": r["out_parseable"],
                    "out_differs_from_obf": r.get("out_differs_from_obf"),
                    "in_size": r.get("in_size"),
                    "out_size": r.get("out_size"),
                    "tgt_size": r.get("tgt_size"),
                    "track4_bucket": r.get("track4_bucket"),
                    "obf_sha256": _sha256_str(r["obf"]) if isinstance(r.get("obf"), str) else None,
                    "out_sha256": _sha256_str(r["out"]) if isinstance(r.get("out"), str) else None,
                    "tgt_sha256": _sha256_str(r["tgt"]) if isinstance(r.get("tgt"), str) else None,
                    "verifiers": (
                        {k: v["verdict"] for k, v in r["verifiers"].items()}
                        if isinstance(r.get("verifiers"), dict)
                        else None
                    ),
                    "redistributable_raw": False,
                }
                hs_redacted_lines.append(json.dumps(rec, separators=(",", ":"), ensure_ascii=False))

    _write_det_gzip_lines(out_dir / "hardsets_v1_redacted.jsonl.gz", hs_redacted_lines)

    track2_hashes = {
        "schema_version": "1.0",
        "description": "Read-only SHA-256 registry and license-compliant redacted indices for Track-2 benchmarks (DIRECTIVE_06 §4.6).",
        "deploy_queries_v1_split_global": {
            "original_sha256": _sha256_file(dep_full),
            "dedup_original_sha256": _sha256_file(dep_dedup),
            "total_rows": len(dep_redacted_lines),
            "permissive_raw_rows_kept": dep_permissive_kept,
            "non_permissive_rows_redacted": dep_redacted_cnt,
            "redacted_index_file": "benchmarks/track2_readonly/deploy_queries_v1_split_global_redacted.jsonl.gz",
            "redacted_index_sha256": _sha256_file(out_dir / "deploy_queries_v1_split_global_redacted.jsonl.gz"),
        },
        "hardsets_v1": hs_manifests,
        "hardsets_v1_redacted_index": {
            "file": "benchmarks/track2_readonly/hardsets_v1_redacted.jsonl.gz",
            "sha256": _sha256_file(out_dir / "hardsets_v1_redacted.jsonl.gz"),
            "total_rows": len(hs_redacted_lines),
        },
        "matrix_v1": mx_manifests,
    }
    (out_dir / "TRACK2_HASHES.json").write_text(json.dumps(track2_hashes, indent=2) + "\n", encoding="utf-8")

    # 4. Build redacted splits index for `data/third_party/splits.jsonl`
    splits_p = ROOT / "data" / "third_party" / "splits.jsonl"
    mf_repo = json.loads((ROOT / "data" / "third_party" / "MANIFEST.json").read_text(encoding="utf-8"))
    permissive_gt_lookup: Dict[tuple, tuple] = {}
    for ds_entry in mf_repo["datasets"]:
        if ds_entry["dataset_id"] in PERMISSIVE_DATASET_IDS:
            for ridx, obf, gt in iter_dataset_rows(ds_entry):
                permissive_gt_lookup[(ds_entry["dataset_id"], ridx)] = (obf, gt)

    splits_red_lines: List[str] = []
    with splits_p.open(encoding="utf-8") as f:
        for ln in f:
            r = json.loads(ln)
            ds_id = r["dataset_id"]
            ridx = int(r["row_idx"])
            is_perm = ds_id in PERMISSIVE_DATASET_IDS
            rec = {
                "dataset_id": ds_id,
                "row_idx": ridx,
                "split": r["split"],
                "row_class": r["row_class"],
                "out_reasons": r.get("out_reasons", []),
                "tags": r.get("tags", []),
                "obf_hash": r["obf_hash"],
                "gt_hash": r.get("gt_hash"),
                "redistributable_raw": is_perm,
            }
            if is_perm and (ds_id, ridx) in permissive_gt_lookup:
                obf_s, gt_s = permissive_gt_lookup[(ds_id, ridx)]
                rec["obf"] = obf_s
                rec["gt"] = gt_s
            splits_red_lines.append(json.dumps(rec, separators=(",", ":"), ensure_ascii=False))

    splits_red_p = ROOT / "benchmarks" / "splits_redacted.jsonl.gz"
    _write_det_gzip_lines(splits_red_p, splits_red_lines)

    # 5. Build bundled permissive small-repro benchmark (`benchmarks/permissive_repro_sample.jsonl`)
    # Uses ONLY MIT-licensed MBA-Obfuscator rows + first-party `symbolic_v3` MIT rows + synthetic cases
    # covering all 4 certificate types, REFUTED counterexamples, and UNKNOWN cases!
    sample_rows: List[dict] = []

    # 5a. 40 MIT Suite-A queries (`MBA-Obf-Poly` + `MBA-Obf-NonPoly` with first-party `symbolic_v3`)
    mit_a_rows = [json.loads(ln) for ln in dep_redacted_lines if '"redistributable_raw":true' in ln]
    for r in mit_a_rows[:40]:
        sample_rows.append(
            {
                "qid": f"suiteA_mit:{r['qid']}",
                "suite": "SuiteA_MIT_symbolic_v3",
                "license": "MIT",
                "obf": r["obf"],
                "out": r["out"],
                "width": 64,
                "expected_verdict": "PROVED_EQUAL",
            }
        )

    # 5b. 60 MIT Suite-C ground-truth rows (`30` linear.poly + `30` linear.nonpoly, IN + OUT)
    for ds_id in sorted(PERMISSIVE_DATASET_IDS):
        ds_entry = next(d for d in mf_repo["datasets"] if d["dataset_id"] == ds_id)
        cnt = 0
        for ridx, obf_s, gt_s in iter_dataset_rows(ds_entry):
            sample_rows.append(
                {
                    "qid": f"suiteC_mit:{ds_id}#{ridx}",
                    "suite": f"SuiteC_MIT_{ds_id}",
                    "license": "MIT",
                    "obf": obf_s,
                    "out": gt_s,
                    "width": 64,
                    "expected_verdict": "PROVED_EQUAL",
                }
            )
            cnt += 1
            if cnt >= 30:
                break

    # 5c. 20 first-party synthetic test cases explicitly exercising all 4 cert_types + REFUTED + UNKNOWN
    synthetic_cases = [
        ("syn:a6_carry_shl", "(((x ^ y) + 2 * (x & y)) << 4) ^ z", "((x + y) << 4) ^ z", 64, "PROVED_EQUAL"),
        ("syn:a6_factor2_addk", "((((a ^ b) + 2 * (a & b)) << 3) + 9) & c", "(((a + b) << 3) + 9) & c", 64, "PROVED_EQUAL"),
        ("syn:a6_factor2_zero", "((((x ^ y) + 2 * (x & y) - (x + y)) << 2) + 11) | z", "11 | z", 64, "PROVED_EQUAL"),
        ("syn:a6_7vars", "(v0 & v1) ^ (v2 | v3) ^ (v4 & v5) ^ v6", "v6 ^ ((v0 & v1) ^ (v2 | v3) ^ (v4 & v5))", 64, "PROVED_EQUAL"),
        ("syn:r1_syn_mul", "(x & y) * (x | y) + (x & (~y)) * ((~x) & y)", "x * y", 64, "PROVED_EQUAL"),
        ("syn:r1_syn_opaque", "((x + y) & z) * (a | b) + ((x + y) & z) * ((~a) & (~b))", "((x + y) & z) * ((a | b) + ((~a) & (~b)))", 64, "PROVED_EQUAL"),
        ("syn:r1_syn_sq", "((x | y) + (x & y)) ** 2", "(x + y) * (x + y)", 64, "PROVED_EQUAL"),
        ("syn:r1_atom_1state", "(((x ^ y) + 2 * (x & y) - x - y) | x) * z", "x * z", 64, "PROVED_EQUAL"),
        ("syn:r1_atom_const", "(((x ^ y) + 2 * (x & y) - x - y) & z) + a * b", "a * b", 64, "PROVED_EQUAL"),
        ("syn:r1_atom_stateful", "(((x ^ y) + 2 * (x & y)) & z) * (u + v) - ((x + y) & z) * u", "((x + y) & z) * v", 64, "PROVED_EQUAL"),
        ("syn:r2_ff_deg2", "(1 << 63) * x * (x - 1) + y * z", "y * z", 64, "PROVED_EQUAL"),
        ("syn:r2_ff_deg4_mv", "(1 << 60) * x * (x - 1) * (x - 2) * (x - 3) * y * (y - 1) + (~z)", "-z - 1", 64, "PROVED_EQUAL"),
        ("syn:r2_ff_w8", "x * (x - 1) * (x - 2) * (x - 3) * (x - 4) * (x - 5) * (x - 6) * (x - 7) * (x - 8) * (x - 9) + 5 * x ** 3", "5 * x * x * x", 8, "PROVED_EQUAL"),
        ("syn:r2_ff_bin4", "(1 << 61) * x * (x - 1) * (x - 2) * (x - 3)", "0", 64, "PROVED_EQUAL"),
        ("syn:refuted_highbit", "(x ^ y) + 2 * (x & y) + (1 << 63)", "x + y", 64, "REFUTED"),
        ("syn:refuted_poly", "(1 << 62) * x * (x - 1) + y", "y", 64, "REFUTED"),
        ("syn:refuted_bool", "(x & (~y)) + y", "x & y", 64, "REFUTED"),
        ("syn:unk_rshift", "(x >> 5) ^ y", "y ^ (x >> 5)", 64, "UNKNOWN"),
        ("syn:unk_neg_shl", "x << (-2)", "0", 64, "UNKNOWN"),
        ("syn:unk_mul_in_bw", "((x * y * z) & (x + y + 3)) ^ x", "((z * y * x) & (3 + y + x)) ^ x", 64, "UNKNOWN"),
    ]
    for qid, obf_s, out_s, w_i, exp_v in synthetic_cases:
        sample_rows.append(
            {
                "qid": qid,
                "suite": "Synthetic_Coverage",
                "license": "FIRST_PARTY_SYNTHETIC",
                "obf": obf_s,
                "out": out_s,
                "width": w_i,
                "expected_verdict": exp_v,
            }
        )

    perm_sample_p = ROOT / "benchmarks" / "permissive_repro_sample.jsonl"
    perm_sample_p.write_text(
        "\n".join(json.dumps(r, separators=(",", ":"), ensure_ascii=False) for r in sample_rows) + "\n",
        encoding="utf-8",
    )
    print(
        f"Built Track-2 read-only benchmarks ({len(dep_redacted_lines)} deploy rows, {dep_permissive_kept} MIT raw kept; "
        f"{len(hs_redacted_lines)} hardset rows redacted; {len(splits_red_lines)} split rows; "
        f"{len(sample_rows)} permissive repro sample rows)."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
