#!/usr/bin/env python3
r"""Stage S2 frozen test evaluation script (BRIEF Sec. 5-6, DIRECTIVE_01 Rev. A-E, DIRECTIVE_02 Sec. 3-6).

Stages:
  --stage full_test:
      Run A3, A4, A5, A6, A4x (10s timeout, single-threaded per query, timing includes parse)
      on ALL 69,872 test rows from data/third_party/splits.jsonl.
      Mechanically defines H = {test rows where A4 != PROVED_EQUAL and A4x != PROVED_EQUAL},
      H_in = H & IN, H_out = H & OUT, non_H = test \ H.

  --stage sampled_competitors:
      Draw pre-committed seeded samples from full_test outputs:
        - H_in: min(count_d, floor(1500 / K)) per dataset d with H_in rows (no redistribution; DIRECTIVE_02 Sec. 3)
        - H_out: stratified 500 rows (DIRECTIVE_01 Rev. B)
        - non_H: stratified 500 rows (DIRECTIVE_01 Rev. B)
      Run A0 (default, no_abstraction), A1 (default, intblast), A2 (default, intblast_iand),
      A7b (msb_desc fixed [primary], lsb_asc fixed, lsb_asc dynamic; node_cap=200,000),
      and A7a (separate on OUT rows; provably identical to A7b on IN rows).
      Compute macro-average & micro-average primary endpoints, secondary endpoints 1 & 2,
      virtual-best SMT gap, per-dataset breakdown, outer |c| > 2^16 comparison, and gate verdict.

Enforces clean frozen git state (`git_head == s2-frozen` and `git_dirty == False`) by default.
"""

from __future__ import annotations

import argparse
import csv
import datetime
import hashlib
import json
import multiprocessing as mp
import os
import random
import subprocess
import sys
import time
from collections import Counter, defaultdict
from pathlib import Path
from typing import Dict, List, Optional, Tuple

csv.field_size_limit(sys.maxsize)

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))

from scripts.build_splits_and_classify import iter_dataset_rows
from src.a4x_wrapper import prove_a4x
from src.automata import make_arm_config, prove_equiv
from src.bdd_prover import BDDConfig, prove_bdd
from src.eval_ref import eval_dag_scalar
from src.ir import classify_pair, compute_tags, has_outer_large_coeff
from src.parser import ParseError, parse_pair
from src.smt import prove_bitwuzla, prove_cvc5, prove_z3


def _git_provenance(require_frozen: bool = True) -> dict:
    head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    porcelain_all = subprocess.check_output(["git", "status", "--porcelain"], cwd=ROOT, text=True).splitlines()
    tracked_dirty = subprocess.check_output(
        ["git", "status", "--porcelain", "--untracked-files=no"], cwd=ROOT, text=True
    ).strip()
    non_result_untracked = [
        ln for ln in porcelain_all
        if ln.startswith("?? ") and not ln.startswith("?? results/") and not ln.startswith("?? data/exploratory/")
    ]
    dirty = bool(tracked_dirty) or bool(non_result_untracked)
    try:
        frozen = subprocess.check_output(["git", "rev-parse", "s2-frozen^{commit}"], cwd=ROOT, text=True).strip()
    except subprocess.CalledProcessError:
        frozen = None
    if require_frozen:
        if frozen is None:
            raise RuntimeError("Tag 's2-frozen' does not exist; freeze before running S2 on test split.")
        if head != frozen:
            raise RuntimeError(f"HEAD ({head}) != s2-frozen ({frozen}); refuse to run S2.")
        if dirty:
            raise RuntimeError(f"Working tree is dirty; refuse to run S2:\n{tracked_dirty}\n{non_result_untracked}")

    def sha(rel: str) -> str:
        return hashlib.sha256((ROOT / rel).read_bytes()).hexdigest()

    return {
        "git_head": head,
        "git_dirty": dirty,
        "s2_frozen_commit": frozen,
        "script_sha256": sha("scripts/run_s2_eval.py"),
        "automata_sha256": sha("src/automata.py"),
        "bdd_sha256": sha("src/bdd_prover.py"),
        "smt_sha256": sha("src/smt.py"),
        "a4x_sha256": sha("src/a4x_wrapper.py"),
        "ir_sha256": sha("src/ir.py"),
        "manifest_sha256": sha("data/third_party/MANIFEST.json"),
        "splits_jsonl_sha256": sha("data/third_party/splits.jsonl"),
    }


def _pct(vals: List[float], q: float) -> float:
    if not vals:
        return 0.0
    s = sorted(vals)
    idx = min(len(s) - 1, max(0, int(round(q * (len(s) - 1)))))
    return round(s[idx], 3)


def _capture_load_avg() -> dict:
    la = os.getloadavg()
    return {
        "timestamp_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(timespec="seconds"),
        "load_1m": round(la[0], 3),
        "load_5m": round(la[1], 3),
        "load_15m": round(la[2], 3),
        "cpu_count": os.cpu_count(),
    }


def _load_split_rows_with_exprs(split_name: str = "test") -> List[dict]:
    """Load rows of the requested split ('test' or 'dev') with their expression strings."""
    manifest = json.loads((ROOT / "data/third_party/MANIFEST.json").read_text(encoding="utf-8"))
    ds_meta = {d["dataset_id"]: d for d in manifest["datasets"]}

    want_by_ds: Dict[str, Dict[int, dict]] = defaultdict(dict)
    with (ROOT / "data/third_party/splits.jsonl").open(encoding="utf-8") as f:
        for line in f:
            rec = json.loads(line)
            if rec["split"] == split_name:
                want_by_ds[rec["dataset_id"]][rec["row_idx"]] = rec

    rows: List[dict] = []
    for ds_id in sorted(want_by_ds.keys()):
        d = ds_meta[ds_id]
        want = want_by_ds[ds_id]
        for row_idx, obf, gt in iter_dataset_rows(d):
            if row_idx in want:
                rec = dict(want[row_idx])
                rec["obf"] = obf
                rec["gt"] = gt
                rows.append(rec)
    return rows


def _load_test_rows_with_exprs() -> List[dict]:
    return _load_split_rows_with_exprs("test")


def _eval_full_test_row(args: Tuple[dict, float]) -> dict:
    row, timeout_s = args
    t_p0 = time.perf_counter()
    try:
        d1, d2, names = parse_pair(row["obf"], row["gt"])
        parse_ms = (time.perf_counter() - t_p0) * 1000.0
    except ParseError as exc:
        return {
            "dataset_id": row["dataset_id"],
            "row_idx": row["row_idx"],
            "row_class": "PARSE_ERROR",
            "parse_error": str(exc)[:120],
        }

    cls, out_reasons = classify_pair(d1, d2)
    tags = compute_tags(d1, d2, w=64)
    large_c = has_outer_large_coeff(d1, d2, w=64)

    arms: Dict[str, dict] = {}
    refuted_cex: Optional[Dict[str, int]] = None
    refuted_cex_ok: Optional[bool] = None

    for arm in ("A3", "A4", "A5", "A6"):
        r = prove_equiv(d1, d2, make_arm_config(arm, w=64, state_cap=4096, alphabet_cap=12, timeout_s=timeout_s))
        info = {
            "verdict": r.verdict,
            "reason": r.reason,
            "ms": round(parse_ms + r.elapsed_ms, 3),
            "max_q": r.max_node_states,
            "prod_q": r.product_max_states,
            "n_abs": r.n_abstract_streams,
        }
        if r.verdict == "REFUTED" and r.counterexample is not None:
            env = [r.counterexample.get(nm, 0) for nm in names]
            ok = eval_dag_scalar(d1, env, 64) != eval_dag_scalar(d2, env, 64)
            info["cex_ok"] = ok
            if arm == "A6":
                refuted_cex = r.counterexample
                refuted_cex_ok = ok
        arms[arm] = info

    rx = prove_a4x(d1, d2, timeout_s=timeout_s)
    arms["A4x"] = {
        "verdict": rx.verdict,
        "reason": rx.reason,
        "cert_rule": rx.cert_rule,
        "ms": round(parse_ms + rx.elapsed_ms, 3),
    }

    rec = {
        "dataset_id": row["dataset_id"],
        "row_idx": row["row_idx"],
        "row_class": cls,
        "out_reasons": out_reasons,
        "tags": tags,
        "has_outer_large_coeff_gt_2p16": large_c,
        "n_vars": len(names),
        "obf_nodes": d1.size(),
        "gt_nodes": d2.size(),
        "parse_ms": round(parse_ms, 3),
        "arms": arms,
    }
    if refuted_cex is not None:
        rec["a6_cex"] = refuted_cex
        rec["a6_cex_ok"] = refuted_cex_ok
    return rec


def run_stage_full_test(args: argparse.Namespace, prov: dict) -> int:
    load_avg_start = _capture_load_avg()
    t0 = time.perf_counter()
    test_rows = _load_test_rows_with_exprs()
    out_jsonl = ROOT / "results" / "s2_test_full_a3_a6_a4x.jsonl"
    out_summary = ROOT / "results" / "s2_test_full_a3_a6_a4x_summary.json"

    done_keys: set[Tuple[str, int]] = set()
    if args.resume and out_jsonl.exists():
        with out_jsonl.open(encoding="utf-8") as f:
            for line in f:
                if line.strip():
                    r = json.loads(line)
                    done_keys.add((r["dataset_id"], r["row_idx"]))
        print(f"[full_test] Resuming: {len(done_keys)} rows already completed")

    pending = [(r, args.timeout_s) for r in test_rows if (r["dataset_id"], r["row_idx"]) not in done_keys]
    mode = "a" if (args.resume and out_jsonl.exists()) else "w"
    with out_jsonl.open(mode, encoding="utf-8") as fout:
        if pending:
            with mp.Pool(processes=args.workers) as pool:
                for rec in pool.imap(_eval_full_test_row, pending, chunksize=16):
                    fout.write(json.dumps(rec, separators=(",", ":")) + "\n")
                    fout.flush()

    # Aggregate deterministically from the complete JSONL
    total = 0
    class_counts = Counter()
    out_reason_counts = Counter()
    tag_counts = Counter()
    tag_in_mismatches = 0
    large_c_counts = Counter()
    per_ds_full: Dict[str, Dict[str, Counter]] = defaultdict(lambda: defaultdict(Counter))
    arm_verdicts: Dict[str, Counter] = defaultdict(Counter)
    arm_in_verdicts: Dict[str, Counter] = defaultdict(Counter)
    arm_out_verdicts: Dict[str, Counter] = defaultdict(Counter)
    arm_unk_reasons: Dict[str, Counter] = defaultdict(Counter)
    arm_times: Dict[str, List[float]] = defaultdict(list)
    a6_max_q_dist: List[int] = []
    a6_n_abs_dist: Counter = Counter()
    h_in_by_ds = Counter()
    h_out_by_ds = Counter()
    non_h_by_ds = Counter()
    a6_h_in_proved_by_ds = Counter()
    a6_h_out_proved_by_ds = Counter()
    a4x_gt_a4_by_class = Counter()
    a6_gt_a4_by_class = Counter()
    refuted_rows: List[dict] = []
    contradictions = 0

    with out_jsonl.open(encoding="utf-8") as f:
        for line in f:
            r = json.loads(line)
            total += 1
            cls = r["row_class"]
            class_counts[cls] += 1
            if cls == "PARSE_ERROR":
                continue
            for oreason in r.get("out_reasons", []):
                out_reason_counts[oreason] += 1
            tags = r["tags"]
            for tg in tags:
                tag_counts[tg] += 1
            if (cls == "IN") != (("P" not in tags) and ("S" not in tags)):
                tag_in_mismatches += 1
            if r["has_outer_large_coeff_gt_2p16"]:
                large_c_counts[cls] += 1

            arms = r["arms"]
            ds_id = r["dataset_id"]
            per_ds_full[ds_id]["_meta"][cls] += 1
            verdicts_decided = set()
            for arm, info in arms.items():
                v = info["verdict"]
                arm_verdicts[arm][v] += 1
                per_ds_full[ds_id][arm][v] += 1
                if cls == "IN":
                    arm_in_verdicts[arm][v] += 1
                else:
                    arm_out_verdicts[arm][v] += 1
                if v == "UNKNOWN":
                    arm_unk_reasons[arm][str(info.get("reason"))] += 1
                arm_times[arm].append(info["ms"])
                if v in ("PROVED_EQUAL", "REFUTED"):
                    verdicts_decided.add(v)
            if len(verdicts_decided) > 1:
                contradictions += 1

            a6 = arms["A6"]
            a4 = arms["A4"]
            a4x = arms["A4x"]
            a6_max_q_dist.append(a6["max_q"])
            a6_n_abs_dist[str(a6["n_abs"])] += 1

            if a6["verdict"] == "REFUTED":
                refuted_rows.append(
                    {
                        "dataset_id": r["dataset_id"],
                        "row_idx": r["row_idx"],
                        "row_class": cls,
                        "cex": r.get("a6_cex"),
                        "cex_ok": r.get("a6_cex_ok"),
                    }
                )
            if a4x["verdict"] == "PROVED_EQUAL" and a4["verdict"] != "PROVED_EQUAL":
                a4x_gt_a4_by_class[cls] += 1
            if a6["verdict"] == "PROVED_EQUAL" and a4["verdict"] != "PROVED_EQUAL":
                a6_gt_a4_by_class[cls] += 1

            is_h = (a4["verdict"] != "PROVED_EQUAL") and (a4x["verdict"] != "PROVED_EQUAL")
            ds = r["dataset_id"]
            if is_h:
                if cls == "IN":
                    h_in_by_ds[ds] += 1
                    if a6["verdict"] == "PROVED_EQUAL":
                        a6_h_in_proved_by_ds[ds] += 1
                else:
                    h_out_by_ds[ds] += 1
                    if a6["verdict"] == "PROVED_EQUAL":
                        a6_h_out_proved_by_ds[ds] += 1
            else:
                non_h_by_ds[ds] += 1

    elapsed_s = time.perf_counter() - t0
    load_avg_end = _capture_load_avg()
    h_in_total = sum(h_in_by_ds.values())
    h_out_total = sum(h_out_by_ds.values())
    non_h_total = sum(non_h_by_ds.values())
    a6_max_q_sorted = sorted(a6_max_q_dist)

    def _q_int(arr: List[int], q: float) -> int:
        if not arr:
            return 0
        return arr[min(len(arr) - 1, max(0, int(round(q * (len(arr) - 1)))))]

    summary = {
        "stage": "S2_full_test_A3_A6_A4x",
        "provenance": prov,
        "load_avg_start": load_avg_start,
        "load_avg_end": load_avg_end,
        "timeout_s": args.timeout_s,
        "elapsed_s": round(elapsed_s, 2),
        "total_test_rows": total,
        "jsonl_path": "results/s2_test_full_a3_a6_a4x.jsonl",
        "jsonl_sha256": hashlib.sha256(out_jsonl.read_bytes()).hexdigest(),
        "contradictions": contradictions,
        "class_counts": dict(sorted(class_counts.items())),
        "out_reason_counts": dict(sorted(out_reason_counts.items())),
        "tag_counts": dict(sorted(tag_counts.items())),
        "tag_in_mismatches": tag_in_mismatches,
        "outer_large_coeff_counts": dict(sorted(large_c_counts.items())),
        "per_dataset_full_test": {
            ds: {k: dict(sorted(c.items())) for k, c in sorted(d.items())}
            for ds, d in sorted(per_ds_full.items())
        },
        "H_counts": {
            "H_total": h_in_total + h_out_total,
            "H_in": h_in_total,
            "H_out": h_out_total,
            "non_H": non_h_total,
            "K_datasets_with_H_in": len(h_in_by_ds),
            "per_dataset_quota_H_in": (1500 // len(h_in_by_ds)) if h_in_by_ds else 0,
        },
        "H_in_by_dataset": dict(h_in_by_ds.most_common()),
        "H_out_by_dataset": dict(h_out_by_ds.most_common()),
        "A6_H_in_proved_by_dataset": dict(sorted(a6_h_in_proved_by_ds.items())),
        "A6_H_out_proved_by_dataset": dict(sorted(a6_h_out_proved_by_ds.items())),
        "A4x_gt_A4_by_class": dict(sorted(a4x_gt_a4_by_class.items())),
        "A6_gt_A4_by_class": dict(sorted(a6_gt_a4_by_class.items())),
        "arm_verdicts_all": {k: dict(sorted(v.items())) for k, v in sorted(arm_verdicts.items())},
        "arm_verdicts_in": {k: dict(sorted(v.items())) for k, v in sorted(arm_in_verdicts.items())},
        "arm_verdicts_out": {k: dict(sorted(v.items())) for k, v in sorted(arm_out_verdicts.items())},
        "arm_unknown_reasons": {k: dict(sorted(v.items())) for k, v in sorted(arm_unk_reasons.items())},
        "arm_timings_ms": {
            k: {"median": _pct(v, 0.5), "p90": _pct(v, 0.9), "p99": _pct(v, 0.99)}
            for k, v in sorted(arm_times.items())
        },
        "A6_max_node_states_dist": {
            "median": _q_int(a6_max_q_sorted, 0.5),
            "p90": _q_int(a6_max_q_sorted, 0.9),
            "p99": _q_int(a6_max_q_sorted, 0.99),
            "max": a6_max_q_sorted[-1] if a6_max_q_sorted else 0,
        },
        "A6_n_abstract_streams_dist": dict(sorted(a6_n_abs_dist.items(), key=lambda kv: int(kv[0]))),
        "refuted_dataset_rows_count": len(refuted_rows),
        "refuted_dataset_rows": refuted_rows[:50],
    }
    out_summary.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(
        f"S2 FULL TEST ({total} rows) DONE in {elapsed_s:.1f}s: contradictions={contradictions}, "
        f"H_in={h_in_total} (K={len(h_in_by_ds)} datasets), H_out={h_out_total}, non_H={non_h_total}, "
        f"A6_IN={arm_in_verdicts['A6']['PROVED_EQUAL']}/{class_counts['IN']}, "
        f"A6_OUT={arm_out_verdicts['A6']['PROVED_EQUAL']}/{class_counts['OUT']}, "
        f"A4x_OUT={arm_out_verdicts['A4x']['PROVED_EQUAL']}/{class_counts['OUT']}, "
        f"refuted_rows={len(refuted_rows)}"
    )
    return 1 if contradictions else 0


def _stratified_rr(rows: List[dict], k: int, rng: random.Random) -> List[dict]:
    by_ds: Dict[str, List[dict]] = defaultdict(list)
    for r in rows:
        by_ds[r["dataset_id"]].append(r)
    for ds in by_ds:
        by_ds[ds].sort(key=lambda x: x["row_idx"])
        rng.shuffle(by_ds[ds])
    ds_ids = sorted(by_ds.keys())
    out: List[dict] = []
    idx = 0
    while len(out) < min(k, len(rows)):
        added = False
        for ds in ds_ids:
            if idx < len(by_ds[ds]) and len(out) < k:
                out.append(by_ds[ds][idx])
                added = True
        if not added:
            break
        idx += 1
    return out


def _eval_competitor_row(args: Tuple[dict, float, int]) -> dict:
    row, timeout_s, bdd_node_cap = args
    timeout_ms = int(timeout_s * 1000)
    t_p0 = time.perf_counter()
    d1, d2, names = parse_pair(row["obf"], row["gt"])
    parse_ms = (time.perf_counter() - t_p0) * 1000.0

    arms: Dict[str, dict] = {}
    # Copy frozen Stage 1 A3-A6 & A4x verdicts from row metadata
    for arm_name, info in row["stage1_arms"].items():
        arms[arm_name] = info

    # SMT competitors: A0 (default, no_abstraction), A1 (default, intblast), A2 (default, intblast_iand)
    for tag, fn, cfg in [
        ("A0_default", prove_bitwuzla, "default"),
        ("A0_no_abstr", prove_bitwuzla, "no_abstraction"),
        ("A1_default", prove_z3, "default"),
        ("A1_intblast", prove_z3, "intblast"),
        ("A2_default", prove_cvc5, "default"),
        ("A2_intblast", prove_cvc5, "intblast_iand"),
    ]:
        rs = fn(d1, d2, w=64, timeout_ms=timeout_ms, config=cfg)
        info = {"verdict": rs.verdict, "reason": rs.reason, "ms": round(parse_ms + rs.elapsed_ms, 3)}
        if rs.verdict == "REFUTED" and rs.counterexample is not None:
            env = [rs.counterexample.get(nm, 0) for nm in names]
            info["cex_ok"] = eval_dag_scalar(d1, env, 64) != eval_dag_scalar(d2, env, 64)
        arms[tag] = info

    # BDD competitors (DIRECTIVE_02 Sec. 3 Q2): primary msb_desc fixed; secondary lsb_asc fixed & dyn.
    # On row_class == 'IN', enable_abstraction is provably unreachable in src/bdd_prover.py so A7a == A7b.
    bdd_specs = [
        ("A7b_msb_fix", "msb_desc", False, True),
        ("A7b_lsb_fix", "lsb_asc", False, True),
        ("A7b_lsb_dyn", "lsb_asc", True, True),
    ]
    if row["row_class"] == "OUT":
        bdd_specs.extend(
            [
                ("A7a_msb_fix", "msb_desc", False, False),
                ("A7a_lsb_fix", "lsb_asc", False, False),
                ("A7a_lsb_dyn", "lsb_asc", True, False),
            ]
        )

    for tag, border, reord, abstr in bdd_specs:
        rb = prove_bdd(
            d1,
            d2,
            BDDConfig(
                w=64,
                node_cap=bdd_node_cap,
                alphabet_cap=12,
                enable_abstraction=abstr,
                reordering=reord,
                bit_order=border,
                timeout_s=timeout_s,
            ),
        )
        info = {
            "verdict": rb.verdict,
            "reason": rb.reason,
            "ms": round(parse_ms + rb.elapsed_ms, 3),
            "peak_nodes": rb.peak_nodes,
            "n_abs": rb.n_abstract_streams,
        }
        if rb.verdict == "REFUTED" and rb.counterexample is not None:
            env = [rb.counterexample.get(nm, 0) for nm in names]
            info["cex_ok"] = eval_dag_scalar(d1, env, 64) != eval_dag_scalar(d2, env, 64)
        arms[tag] = info

    if row["row_class"] == "IN":
        arms["A7a_msb_fix"] = dict(arms["A7b_msb_fix"])
        arms["A7a_lsb_fix"] = dict(arms["A7b_lsb_fix"])
        arms["A7a_lsb_dyn"] = dict(arms["A7b_lsb_dyn"])

    return {
        "dataset_id": row["dataset_id"],
        "row_idx": row["row_idx"],
        "stratum": row["stratum"],  # "H_in", "H_out", "non_H"
        "row_class": row["row_class"],
        "tags": row["tags"],
        "has_outer_large_coeff_gt_2p16": row["has_outer_large_coeff_gt_2p16"],
        "n_vars": row["n_vars"],
        "arms": arms,
    }


def run_stage_sampled_competitors(args: argparse.Namespace, prov: dict) -> int:
    load_avg_start = _capture_load_avg()
    t0 = time.perf_counter()
    full_jsonl = ROOT / "results" / "s2_test_full_a3_a6_a4x.jsonl"
    if not full_jsonl.exists():
        raise FileNotFoundError(f"Run --stage full_test first: missing {full_jsonl}")

    # Load full test Stage 1 verdicts & partition mechanically into H_in, H_out, non_H
    h_in_pool: List[dict] = []
    h_out_pool: List[dict] = []
    non_h_pool: List[dict] = []
    full_h_in_counts_by_ds: Counter = Counter()

    with full_jsonl.open(encoding="utf-8") as f:
        for line in f:
            r = json.loads(line)
            if r["row_class"] == "PARSE_ERROR":
                continue
            a4 = r["arms"]["A4"]["verdict"]
            a4x = r["arms"]["A4x"]["verdict"]
            is_h = (a4 != "PROVED_EQUAL") and (a4x != "PROVED_EQUAL")
            meta = {
                "dataset_id": r["dataset_id"],
                "row_idx": r["row_idx"],
                "row_class": r["row_class"],
                "tags": r["tags"],
                "has_outer_large_coeff_gt_2p16": r["has_outer_large_coeff_gt_2p16"],
                "n_vars": r["n_vars"],
                "stage1_arms": r["arms"],
            }
            if is_h:
                if r["row_class"] == "IN":
                    h_in_pool.append(meta)
                    full_h_in_counts_by_ds[r["dataset_id"]] += 1
                else:
                    h_out_pool.append(meta)
            else:
                non_h_pool.append(meta)

    # Pre-committed deterministic sampling (DIRECTIVE_02 Sec. 3 Q3 + DIRECTIVE_01 Rev. B)
    rng = random.Random(args.seed)
    h_in_by_ds: Dict[str, List[dict]] = defaultdict(list)
    for r in h_in_pool:
        h_in_by_ds[r["dataset_id"]].append(r)
    K = len(h_in_by_ds)
    quota = (1500 // K) if K > 0 else 0
    sampled_h_in: List[dict] = []
    for ds in sorted(h_in_by_ds.keys()):
        bucket = sorted(h_in_by_ds[ds], key=lambda x: x["row_idx"])
        rng.shuffle(bucket)
        for item in bucket[: min(len(bucket), quota)]:
            item["stratum"] = "H_in"
            sampled_h_in.append(item)

    sampled_h_out = _stratified_rr(h_out_pool, 500, rng)
    for item in sampled_h_out:
        item["stratum"] = "H_out"
    sampled_non_h = _stratified_rr(non_h_pool, 500, rng)
    for item in sampled_non_h:
        item["stratum"] = "non_H"

    sampled_all = sampled_h_in + sampled_h_out + sampled_non_h
    sampled_keys = {(r["dataset_id"], r["row_idx"]): r for r in sampled_all}

    # Attach expression strings from test split
    expr_map: Dict[Tuple[str, int], Tuple[str, str]] = {}
    for tr in _load_test_rows_with_exprs():
        k = (tr["dataset_id"], tr["row_idx"])
        if k in sampled_keys:
            expr_map[k] = (tr["obf"], tr["gt"])
    for item in sampled_all:
        obf, gt = expr_map[(item["dataset_id"], item["row_idx"])]
        item["obf"] = obf
        item["gt"] = gt

    out_jsonl = ROOT / "results" / "s2_test_sampled_competitors.jsonl"
    out_summary = ROOT / "results" / "s2_test_sampled_competitors_summary.json"

    done_keys: set[Tuple[str, int]] = set()
    if args.resume and out_jsonl.exists():
        with out_jsonl.open(encoding="utf-8") as f:
            for line in f:
                if line.strip():
                    rec = json.loads(line)
                    done_keys.add((rec["dataset_id"], rec["row_idx"]))
        print(f"[sampled_competitors] Resuming: {len(done_keys)}/{len(sampled_all)} rows already completed")

    pending = [
        (item, args.timeout_s, args.bdd_node_cap)
        for item in sampled_all
        if (item["dataset_id"], item["row_idx"]) not in done_keys
    ]
    print(
        f"[sampled_competitors] Total sampled={len(sampled_all)} "
        f"(H_in={len(sampled_h_in)} across K={K} datasets quota={quota}, "
        f"H_out={len(sampled_h_out)}, non_H={len(sampled_non_h)}), pending={len(pending)}"
    )

    mode = "a" if (args.resume and out_jsonl.exists()) else "w"
    with out_jsonl.open(mode, encoding="utf-8") as fout:
        if pending:
            with mp.Pool(processes=args.workers) as pool:
                for rec in pool.imap(_eval_competitor_row, pending, chunksize=1):
                    fout.write(json.dumps(rec, separators=(",", ":")) + "\n")
                    fout.flush()

    # Aggregate everything deterministically from out_jsonl
    records: List[dict] = []
    with out_jsonl.open(encoding="utf-8") as f:
        for line in f:
            if line.strip():
                records.append(json.loads(line))

    smt_arms = ["A0_default", "A0_no_abstr", "A1_default", "A1_intblast", "A2_default", "A2_intblast"]
    bdd_arms = ["A7a_msb_fix", "A7a_lsb_fix", "A7a_lsb_dyn", "A7b_msb_fix", "A7b_lsb_fix", "A7b_lsb_dyn"]
    core_arms = ["A3", "A4", "A4x", "A5", "A6"]
    all_arms = core_arms + smt_arms + bdd_arms

    contradictions = 0
    by_stratum_arm: Dict[str, Dict[str, Counter]] = defaultdict(lambda: defaultdict(Counter))
    by_stratum_unk: Dict[str, Dict[str, Counter]] = defaultdict(lambda: defaultdict(Counter))
    by_stratum_times: Dict[str, Dict[str, List[float]]] = defaultdict(lambda: defaultdict(list))
    all_times: Dict[str, List[float]] = defaultdict(list)
    h_in_ds_arm: Dict[str, Dict[str, Counter]] = defaultdict(lambda: defaultdict(Counter))
    h_in_ds_n: Counter = Counter()
    large_c_all_arm: Dict[str, Counter] = defaultdict(Counter)
    large_c_in_arm: Dict[str, Counter] = defaultdict(Counter)
    large_c_all_n = 0
    large_c_in_n = 0
    a6_unique_vs_baselines = Counter()
    baselines_beat_a6 = Counter()
    a6_unique_vs_smt_only = Counter()
    smt_beats_a6 = Counter()

    baseline_arms = [a for a in all_arms if a not in ("A5", "A6")]
    # Virtual best SMT & per-solver best
    for r in records:
        st = r["stratum"]
        ds = r["dataset_id"]
        arms = r["arms"]
        decided = {arms[a]["verdict"] for a in all_arms if arms[a]["verdict"] in ("PROVED_EQUAL", "REFUTED")}
        if len(decided) > 1:
            contradictions += 1

        vbs_smt_eq = any(arms[a]["verdict"] == "PROVED_EQUAL" for a in smt_arms)
        a0_best_eq = any(arms[a]["verdict"] == "PROVED_EQUAL" for a in ("A0_default", "A0_no_abstr"))
        a1_best_eq = any(arms[a]["verdict"] == "PROVED_EQUAL" for a in ("A1_default", "A1_intblast"))
        a2_best_eq = any(arms[a]["verdict"] == "PROVED_EQUAL" for a in ("A2_default", "A2_intblast"))
        any_baseline_eq = any(arms[a]["verdict"] == "PROVED_EQUAL" for a in baseline_arms)
        a6_eq = arms["A6"]["verdict"] == "PROVED_EQUAL"
        if a6_eq and not any_baseline_eq:
            a6_unique_vs_baselines[st] += 1
        if (not a6_eq) and any_baseline_eq:
            baselines_beat_a6[st] += 1
        if a6_eq and not vbs_smt_eq:
            a6_unique_vs_smt_only[st] += 1
        if (not a6_eq) and vbs_smt_eq:
            smt_beats_a6[st] += 1

        for a in all_arms:
            v = arms[a]["verdict"]
            by_stratum_arm[st][a][v] += 1
            if v == "UNKNOWN":
                by_stratum_unk[st][a][str(arms[a].get("reason"))] += 1
            by_stratum_times[st][a].append(arms[a]["ms"])
            all_times[a].append(arms[a]["ms"])

        by_stratum_arm[st]["VBS_SMT"]["PROVED_EQUAL" if vbs_smt_eq else "NOT_PROVED"] += 1
        by_stratum_arm[st]["A0_best"]["PROVED_EQUAL" if a0_best_eq else "NOT_PROVED"] += 1
        by_stratum_arm[st]["A1_best"]["PROVED_EQUAL" if a1_best_eq else "NOT_PROVED"] += 1
        by_stratum_arm[st]["A2_best"]["PROVED_EQUAL" if a2_best_eq else "NOT_PROVED"] += 1

        if st == "H_in":
            h_in_ds_n[ds] += 1
            for a in all_arms:
                h_in_ds_arm[ds][a][arms[a]["verdict"]] += 1
            h_in_ds_arm[ds]["VBS_SMT"]["PROVED_EQUAL" if vbs_smt_eq else "NOT_PROVED"] += 1

        if r["has_outer_large_coeff_gt_2p16"]:
            large_c_all_n += 1
            for a in all_arms:
                large_c_all_arm[a][arms[a]["verdict"]] += 1
            large_c_all_arm["VBS_SMT"]["PROVED_EQUAL" if vbs_smt_eq else "NOT_PROVED"] += 1
            if r["row_class"] == "IN":
                large_c_in_n += 1
                for a in all_arms:
                    large_c_in_arm[a][arms[a]["verdict"]] += 1
                large_c_in_arm["VBS_SMT"]["PROVED_EQUAL" if vbs_smt_eq else "NOT_PROVED"] += 1

    # Compute DIRECTIVE_02 Sec. 3 Macro-Average & Micro-Average endpoints on H_in!
    h_in_full_total = sum(full_h_in_counts_by_ds.values())
    h_in_ds_list = sorted(h_in_ds_n.keys())

    def _macro_micro_rate(arm_key: str) -> Tuple[float, float]:
        if not h_in_ds_list:
            return 0.0, 0.0
        ds_rates = {ds: h_in_ds_arm[ds][arm_key]["PROVED_EQUAL"] / float(h_in_ds_n[ds]) for ds in h_in_ds_list}
        macro = sum(ds_rates.values()) / float(len(h_in_ds_list))
        micro = sum(ds_rates[ds] * (full_h_in_counts_by_ds[ds] / float(h_in_full_total)) for ds in h_in_ds_list)
        return macro * 100.0, micro * 100.0

    h_in_rates_macro_micro: Dict[str, dict] = {}
    for a in all_arms + ["VBS_SMT"]:
        mac, mic = _macro_micro_rate(a)
        raw_n = by_stratum_arm["H_in"][a]["PROVED_EQUAL"]
        raw_pct = (100.0 * raw_n / len(sampled_h_in)) if sampled_h_in else 0.0
        h_in_rates_macro_micro[a] = {
            "sampled_proved": raw_n,
            "sampled_total": len(sampled_h_in),
            "sampled_raw_pct": round(raw_pct, 2),
            "macro_pct": round(mac, 2),
            "micro_pct": round(mic, 2),
        }

    # Select best single SMT config by macro-average on H_in (DIRECTIVE_02 Sec. 3 Q3)
    best_single_smt = max(smt_arms, key=lambda a: h_in_rates_macro_micro[a]["macro_pct"])
    a6_mac = h_in_rates_macro_micro["A6"]["macro_pct"]
    a6_mic = h_in_rates_macro_micro["A6"]["micro_pct"]
    smt_mac = h_in_rates_macro_micro[best_single_smt]["macro_pct"]
    smt_mic = h_in_rates_macro_micro[best_single_smt]["micro_pct"]
    vbs_mac = h_in_rates_macro_micro["VBS_SMT"]["macro_pct"]
    vbs_mic = h_in_rates_macro_micro["VBS_SMT"]["micro_pct"]
    a7b_msb_mac = h_in_rates_macro_micro["A7b_msb_fix"]["macro_pct"]
    a7b_msb_mic = h_in_rates_macro_micro["A7b_msb_fix"]["micro_pct"]

    primary_macro_diff_pp = round(a6_mac - smt_mac, 2)
    primary_micro_diff_pp = round(a6_mic - smt_mic, 2)
    if h_in_full_total < 300:
        gate_s2 = "INSUFFICIENT_SAMPLE"
    elif primary_macro_diff_pp >= 20.0 and primary_micro_diff_pp >= 20.0:
        gate_s2 = "PASS"
    else:
        gate_s2 = "FAIL"

    # Secondary Endpoint 1 (BRIEF original primary endpoint): all H sample (H_in + H_out)
    h_all_records = [r for r in records if r["stratum"] in ("H_in", "H_out")]
    h_all_n = len(h_all_records)
    h_all_rates = {
        a: round(100.0 * sum(1 for r in h_all_records if r["arms"][a]["verdict"] == "PROVED_EQUAL") / h_all_n, 2)
        if h_all_n
        else 0.0
        for a in all_arms
    }
    best_smt_h_all = max(smt_arms, key=lambda a: h_all_rates[a])
    sec1_diff_pp = round(h_all_rates["A6"] - h_all_rates[best_smt_h_all], 2)

    # Secondary Endpoint 2 (DIRECTIVE_01 Rev. B + DIRECTIVE_02 Sec. 3 Q2): A6 - A7b_msb_fix on H_in
    sec2_macro_diff_pp = round(a6_mac - a7b_msb_mac, 2)
    sec2_micro_diff_pp = round(a6_mic - a7b_msb_mic, 2)

    per_dataset_h_in = {}
    for ds in h_in_ds_list:
        n_s = h_in_ds_n[ds]
        per_dataset_h_in[ds] = {
            "full_test_H_in": full_h_in_counts_by_ds[ds],
            "sampled_n": n_s,
            "weight_micro": round(full_h_in_counts_by_ds[ds] / float(h_in_full_total), 6),
            "proved": {
                a: h_in_ds_arm[ds][a]["PROVED_EQUAL"]
                for a in ["A6", "A0_default", "A0_no_abstr", "A1_default", "A1_intblast", "A2_default", "A2_intblast", "VBS_SMT", "A7b_msb_fix", "A7b_lsb_fix", "A7b_lsb_dyn"]
            },
            "rate_pct": {
                a: round(100.0 * h_in_ds_arm[ds][a]["PROVED_EQUAL"] / float(n_s), 2)
                for a in ["A6", "A0_default", "A1_default", "A2_default", "VBS_SMT", "A7b_msb_fix", "A7b_lsb_fix", "A7b_lsb_dyn"]
            },
        }

    elapsed_s = time.perf_counter() - t0
    load_avg_end = _capture_load_avg()
    summary = {
        "stage": "S2_sampled_competitors",
        "provenance": prov,
        "load_avg_start": load_avg_start,
        "load_avg_end": load_avg_end,
        "seed": args.seed,
        "timeout_s": args.timeout_s,
        "bdd_node_cap": args.bdd_node_cap,
        "a7a_identical_to_a7b_on_in": True,
        "elapsed_s": round(elapsed_s, 2),
        "jsonl_path": "results/s2_test_sampled_competitors.jsonl",
        "jsonl_sha256": hashlib.sha256(out_jsonl.read_bytes()).hexdigest(),
        "contradictions": contradictions,
        "sample_sizes": {
            "total": len(records),
            "H_in_full_test": h_in_full_total,
            "H_in_K_datasets": K,
            "H_in_quota_per_dataset": quota,
            "H_in_sampled": len(sampled_h_in),
            "H_out_sampled": len(sampled_h_out),
            "non_H_sampled": len(sampled_non_h),
        },
        "gate_s2": {
            "verdict": gate_s2,
            "H_in_full_test": h_in_full_total,
            "best_single_smt_by_macro": best_single_smt,
            "primary_macro_A6_pct": a6_mac,
            "primary_macro_best_smt_pct": smt_mac,
            "primary_macro_diff_pp": primary_macro_diff_pp,
            "primary_micro_A6_pct": a6_mic,
            "primary_micro_best_smt_pct": smt_mic,
            "primary_micro_diff_pp": primary_micro_diff_pp,
            "vbs_smt_macro_pct": vbs_mac,
            "vbs_smt_micro_pct": vbs_mic,
            "A6_minus_VBS_SMT_macro_pp": round(a6_mac - vbs_mac, 2),
            "A6_minus_VBS_SMT_micro_pp": round(a6_mic - vbs_mic, 2),
            "secondary_1_all_H_n": h_all_n,
            "secondary_1_all_H_A6_pct": h_all_rates["A6"],
            "secondary_1_all_H_best_smt": best_smt_h_all,
            "secondary_1_all_H_best_smt_pct": h_all_rates[best_smt_h_all],
            "secondary_1_all_H_diff_pp": sec1_diff_pp,
            "secondary_2_A7b_msb_macro_pct": a7b_msb_mac,
            "secondary_2_A7b_msb_micro_pct": a7b_msb_mic,
            "secondary_2_A6_minus_A7b_msb_macro_pp": sec2_macro_diff_pp,
            "secondary_2_A6_minus_A7b_msb_micro_pp": sec2_micro_diff_pp,
            "secondary_2_wording_threshold_5pp_met_both": (sec2_macro_diff_pp >= 5.0 and sec2_micro_diff_pp >= 5.0),
        },
        "H_in_arm_rates": h_in_rates_macro_micro,
        "H_in_per_dataset": per_dataset_h_in,
        "by_stratum_verdicts": {
            st: {a: dict(sorted(c.items())) for a, c in sorted(arms_d.items())}
            for st, arms_d in sorted(by_stratum_arm.items())
        },
        "by_stratum_unknown_reasons": {
            st: {a: dict(sorted(c.items())) for a, c in sorted(arms_d.items())}
            for st, arms_d in sorted(by_stratum_unk.items())
        },
        "outer_large_coeff_gt_2p16": {
            "all_sampled_n": large_c_all_n,
            "all_sampled_verdicts": {a: dict(sorted(c.items())) for a, c in sorted(large_c_all_arm.items())},
            "in_sampled_n": large_c_in_n,
            "in_sampled_verdicts": {a: dict(sorted(c.items())) for a, c in sorted(large_c_in_arm.items())},
        },
        "A6_unique_vs_baselines_by_stratum": dict(sorted(a6_unique_vs_baselines.items())),
        "baselines_beat_A6_by_stratum": dict(sorted(baselines_beat_a6.items())),
        "A6_unique_vs_VBS_SMT_by_stratum": dict(sorted(a6_unique_vs_smt_only.items())),
        "VBS_SMT_beats_A6_by_stratum": dict(sorted(smt_beats_a6.items())),
        "arm_timings_ms_all_sampled": {
            a: {"median": _pct(v, 0.5), "p90": _pct(v, 0.9), "p99": _pct(v, 0.99)}
            for a, v in sorted(all_times.items())
        },
        "arm_timings_ms_by_stratum": {
            st: {
                a: {"median": _pct(v, 0.5), "p90": _pct(v, 0.9), "p99": _pct(v, 0.99)}
                for a, v in sorted(arms_d.items())
            }
            for st, arms_d in sorted(by_stratum_times.items())
        },
    }
    out_summary.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(
        f"S2 SAMPLED COMPETITORS ({len(records)} rows) DONE in {elapsed_s:.1f}s: "
        f"gate={gate_s2}, contradictions={contradictions}, "
        f"best_SMT={best_single_smt}, "
        f"primary_macro={primary_macro_diff_pp:+.2f}pp (A6 {a6_mac}% vs {smt_mac}%), "
        f"primary_micro={primary_micro_diff_pp:+.2f}pp (A6 {a6_mic}% vs {smt_mic}%), "
        f"sec2_A7b_msb macro={sec2_macro_diff_pp:+.2f}pp micro={sec2_micro_diff_pp:+.2f}pp"
    )
    return 1 if contradictions else 0


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--stage", choices=["full_test", "sampled_competitors"], required=True)
    ap.add_argument("--seed", type=int, default=20261201)
    ap.add_argument("--workers", type=int, default=8)
    ap.add_argument("--timeout-s", type=float, default=10.0)
    ap.add_argument("--bdd-node-cap", type=int, default=200_000)
    ap.add_argument("--resume", action="store_true")
    args = ap.parse_args()

    assert 1 <= args.workers <= 8, "Max 8 concurrent processes per BRIEF Section 4"
    prov = _git_provenance(require_frozen=True)
    if args.stage == "full_test":
        return run_stage_full_test(args, prov)
    return run_stage_sampled_competitors(args, prov)


if __name__ == "__main__":
    raise SystemExit(main())
