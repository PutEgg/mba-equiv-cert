#!/usr/bin/env python3
"""Gate S1(e), S1(c) w=64 probe validation on dev, and DIRECTIVE_01 Section 6 dev audit.

Strictly touches ONLY split == "dev" rows from data/third_party/splits.jsonl (NEVER reads test rows).

Pre-committed seed: 20261201.
Runs on a stratified 1,000-row sample of dev:
  - A6 (full carry automata + abstraction, 10s timeout)
  - A5 (carry automata, no abstraction, 10s timeout)
  - A4 (stateless + masks + abstraction, 10s timeout)
  - A3 (original linear theorem, 10s timeout)
  - A4x (mba_neurosym_lab@7fcd258 non-SMT proof_cert snapshot, 10s timeout)
  - A0 Bitwuzla (default & abstraction, 10s timeout)
  - A1 Z3 (default, 10s timeout; plus polysat/intblast exploratory comparison on subset)
  - A2 cvc5 (default & intblast, 10s timeout)
  - A7a / A7b CUDD BDD (lsb_asc fixed, msb_desc fixed, and dynamic reordering, 10s timeout)
  - S1(c): 100,000 random + structured 64-bit probes on EVERY A6 PROVED_EQUAL row,
           and evaluator confirmation on EVERY REFUTED row.
  - S1(e): 100% agreement check between A6 and every Bitwuzla/Z3/cvc5 decision within 10s.
  - Row-by-row A4 vs A4x check (reports every row where A4x proves and A4 does not).
"""

from __future__ import annotations

import argparse
import csv
import hashlib
import json
import multiprocessing as mp
import random
import statistics
import sys
import time
from collections import Counter, defaultdict
from pathlib import Path
from typing import Dict, List, Optional, Tuple

import numpy as np

csv.field_size_limit(sys.maxsize)

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))

from src.a4x_wrapper import prove_a4x
from src.automata import make_arm_config, prove_equiv
from src.bdd_prover import BDDConfig, prove_bdd
from src.eval_ref import eval_dag_batch64, eval_dag_scalar, make_structured_and_random_probes64
from src.parser import ParseError, parse_pair
from src.smt import prove_bitwuzla, prove_cvc5, prove_z3

MANIFEST_PATH = ROOT / "data" / "third_party" / "MANIFEST.json"
SPLITS_JSONL = ROOT / "data" / "third_party" / "splits.jsonl"


def _load_dev_rows_with_exprs() -> List[dict]:
    """Load all split == 'dev' rows along with their raw (obf, gt) strings."""
    manifest = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
    ds_by_id = {d["dataset_id"]: d for d in manifest["datasets"]}

    # First index which row_idx per dataset belong to dev
    dev_meta_by_ds: Dict[str, Dict[int, dict]] = defaultdict(dict)
    with SPLITS_JSONL.open(encoding="utf-8") as f:
        for line in f:
            rec = json.loads(line)
            if rec["split"] == "dev":
                dev_meta_by_ds[rec["dataset_id"]][rec["row_idx"]] = rec

    rows: List[dict] = []
    for ds_id, idx_map in sorted(dev_meta_by_ds.items()):
        ds = ds_by_id[ds_id]
        p = ROOT / ds["path"]
        fmt, oc, gc = ds["format"], ds["obf_col"], ds["gt_col"]
        if fmt == "csv_samba":
            with p.open(newline="", encoding="utf-8", errors="replace") as f:
                r = csv.reader(f)
                next(r, None)
                idx = 0
                for row in r:
                    if len(row) > max(oc, gc) and row[oc].strip():
                        if idx in idx_map:
                            meta = dict(idx_map[idx])
                            meta["obf"] = row[oc].strip()
                            meta["gt"] = row[gc].strip()
                            rows.append(meta)
                        idx += 1
        else:
            sep = "\t" if fmt == "tab_pair" else ","
            idx = 0
            with p.open(encoding="utf-8", errors="replace") as f:
                for line in f:
                    s = line.strip()
                    if not s or s.startswith("#"):
                        continue
                    if idx in idx_map:
                        parts = s.split(sep)
                        meta = dict(idx_map[idx])
                        meta["obf"] = parts[oc].strip() if len(parts) > oc else ""
                        meta["gt"] = parts[gc].strip() if len(parts) > gc else ""
                        rows.append(meta)
                    idx += 1
    return rows


def stratified_sample_dev(dev_rows: List[dict], n_target: int, seed: int) -> List[dict]:
    """Deterministic stratified sample across datasets (every dataset gets >= 1 row if present)."""
    rng = random.Random(seed)
    by_ds: Dict[str, List[dict]] = defaultdict(list)
    for r in dev_rows:
        by_ds[r["dataset_id"]].append(r)
    for ds_id in by_ds:
        by_ds[ds_id].sort(key=lambda x: x["row_idx"])
        rng.shuffle(by_ds[ds_id])

    ds_ids = sorted(by_ds.keys())
    total_dev = len(dev_rows)
    alloc: Dict[str, int] = {}
    for ds_id in ds_ids:
        avail = len(by_ds[ds_id])
        # Proportional quota with floor 1 so small datasets (e.g., obfuscatorx, bools-with-consts) are covered
        q = max(1, round(n_target * avail / total_dev))
        alloc[ds_id] = min(avail, q)

    # Adjust quotas deterministically to hit exact n_target
    cur = sum(alloc.values())
    order_big = sorted(ds_ids, key=lambda d: (-len(by_ds[d]), d))
    while cur > n_target:
        for d in order_big:
            if cur == n_target:
                break
            if alloc[d] > 1:
                alloc[d] -= 1
                cur -= 1
    while cur < n_target:
        for d in order_big:
            if cur == n_target:
                break
            if alloc[d] < len(by_ds[d]):
                alloc[d] += 1
                cur += 1

    sampled: List[dict] = []
    for ds_id in ds_ids:
        sampled.extend(by_ds[ds_id][: alloc[ds_id]])
    sampled.sort(key=lambda x: (x["dataset_id"], x["row_idx"]))
    return sampled


_PROBE_CACHE: Dict[int, np.ndarray] = {}


def _get_probes_100k(nv: int) -> np.ndarray:
    k = max(nv, 1)
    arr = _PROBE_CACHE.get(k)
    if arr is None:
        arr = make_structured_and_random_probes64(k, n_random=100_000, seed=20261201 + k)
        _PROBE_CACHE[k] = arr
    return arr


def _eval_dev_sample_row(args: Tuple[dict, float, bool]) -> dict:
    row, timeout_s, run_all_arms = args
    timeout_ms = int(timeout_s * 1000)
    t_parse0 = time.perf_counter()
    try:
        d1, d2, names = parse_pair(row["obf"], row["gt"])
        parse_ms = (time.perf_counter() - t_parse0) * 1000.0
    except ParseError as exc:
        return {
            "dataset_id": row["dataset_id"],
            "row_idx": row["row_idx"],
            "row_class": "PARSE_ERROR",
            "parse_error": str(exc)[:120],
        }

    out: dict = {
        "dataset_id": row["dataset_id"],
        "row_idx": row["row_idx"],
        "row_class": row["row_class"],
        "out_reasons": row["out_reasons"],
        "n_vars": len(names),
        "obf_nodes": d1.size(),
        "gt_nodes": d2.size(),
        "parse_ms": round(parse_ms, 3),
        "arms": {},
    }

    # Core automaton arms A3, A4, A5, A6 (timing includes parse_ms per BRIEF Section 6.6)
    for arm in ("A3", "A4", "A5", "A6"):
        r = prove_equiv(d1, d2, make_arm_config(arm, w=64, state_cap=4096, alphabet_cap=12, timeout_s=timeout_s))
        out["arms"][arm] = {
            "verdict": r.verdict,
            "reason": r.reason,
            "ms": round(parse_ms + r.elapsed_ms, 3),
            "max_q": r.max_node_states,
            "prod_q": r.product_max_states,
            "n_abs": r.n_abstract_streams,
        }
        if arm == "A6" and r.counterexample is not None:
            out["a6_cex"] = r.counterexample

    # Reference arm A4x (non-SMT snapshot)
    rx = prove_a4x(d1, d2, timeout_s=timeout_s)
    out["arms"]["A4x"] = {
        "verdict": rx.verdict,
        "reason": rx.reason,
        "cert_rule": rx.cert_rule,
        "ms": round(parse_ms + rx.elapsed_ms, 3),
    }

    # Gate S1(c): 100,000 random + structured probes on every A6 PROVED_EQUAL, and cex check on REFUTED
    a6_v = out["arms"]["A6"]["verdict"]
    if a6_v == "PROVED_EQUAL":
        X = _get_probes_100k(len(names))
        out["s1c_probe_100k_ok"] = bool(np.array_equal(eval_dag_batch64(d1, X), eval_dag_batch64(d2, X)))
    elif a6_v == "REFUTED":
        cex = out["a6_cex"]
        env = [cex[nm] for nm in names]
        out["s1c_cex_ok"] = eval_dag_scalar(d1, env, 64) != eval_dag_scalar(d2, env, 64)

    # Gate S1(e) SMT solvers: Bitwuzla (A0) and Z3 (A1) at 10s
    rb0 = prove_bitwuzla(d1, d2, w=64, timeout_ms=timeout_ms, config="default")
    out["arms"]["A0_default"] = {"verdict": rb0.verdict, "reason": rb0.reason, "ms": round(parse_ms + rb0.elapsed_ms, 3)}
    rz0 = prove_z3(d1, d2, w=64, timeout_ms=timeout_ms, config="default")
    out["arms"]["A1_default"] = {"verdict": rz0.verdict, "reason": rz0.reason, "ms": round(parse_ms + rz0.elapsed_ms, 3)}

    if run_all_arms:
        # Alt SMT configs (DIRECTIVE_01 Revision E) + cvc5 (A2) + BDD (A7a/A7b)
        rb_abs = prove_bitwuzla(d1, d2, w=64, timeout_ms=timeout_ms, config="abstraction")
        out["arms"]["A0_abstraction"] = {"verdict": rb_abs.verdict, "reason": rb_abs.reason, "ms": round(parse_ms + rb_abs.elapsed_ms, 3)}

        rc0 = prove_cvc5(d1, d2, w=64, timeout_ms=timeout_ms, config="default")
        out["arms"]["A2_default"] = {"verdict": rc0.verdict, "reason": rc0.reason, "ms": round(parse_ms + rc0.elapsed_ms, 3)}

        # BDD arms A7b (lsb_asc fixed, msb_desc fixed, and dynamic reordering) with 200k node cap
        for tag, border, reord, abstr in [
            ("A7a_lsb_fix", "lsb_asc", False, False),
            ("A7b_lsb_fix", "lsb_asc", False, True),
            ("A7b_msb_fix", "msb_desc", False, True),
            ("A7b_lsb_dyn", "lsb_asc", True, True),
        ]:
            rbdd = prove_bdd(
                d1,
                d2,
                BDDConfig(
                    w=64,
                    node_cap=200_000,
                    alphabet_cap=12,
                    enable_abstraction=abstr,
                    reordering=reord,
                    bit_order=border,
                    timeout_s=timeout_s,
                ),
            )
            out["arms"][tag] = {
                "verdict": rbdd.verdict,
                "reason": rbdd.reason,
                "ms": round(parse_ms + rbdd.elapsed_ms, 3),
                "peak_nodes": rbdd.peak_nodes,
                "n_abs": rbdd.n_abstract_streams,
            }

    return out


def _eval_a4_a4x_only(row: dict) -> dict:
    """Fast worker for full-dev A4 vs A4x and A6 alphabet_cap census (no SMT/BDD)."""
    t0 = time.perf_counter()
    try:
        d1, d2, names = parse_pair(row["obf"], row["gt"])
        parse_ms = (time.perf_counter() - t0) * 1000.0
    except ParseError as exc:
        return {"dataset_id": row["dataset_id"], "row_idx": row["row_idx"], "parse_error": str(exc)[:100]}

    r4 = prove_equiv(d1, d2, make_arm_config("A4", w=64, state_cap=4096, alphabet_cap=12, timeout_s=5.0))
    r6 = prove_equiv(d1, d2, make_arm_config("A6", w=64, state_cap=4096, alphabet_cap=12, timeout_s=5.0))
    rx = prove_a4x(d1, d2, timeout_s=5.0)
    return {
        "dataset_id": row["dataset_id"],
        "row_idx": row["row_idx"],
        "row_class": row["row_class"],
        "n_vars": len(names),
        "A4": {"verdict": r4.verdict, "reason": r4.reason, "ms": round(parse_ms + r4.elapsed_ms, 3), "n_abs": r4.n_abstract_streams},
        "A6": {"verdict": r6.verdict, "reason": r6.reason, "ms": round(parse_ms + r6.elapsed_ms, 3), "max_q": r6.max_node_states, "n_abs": r6.n_abstract_streams},
        "A4x": {"verdict": rx.verdict, "reason": rx.reason, "cert_rule": rx.cert_rule, "ms": round(parse_ms + rx.elapsed_ms, 3)},
    }


def _pct(vals: List[float], q: float) -> float:
    if not vals:
        return 0.0
    s = sorted(vals)
    idx = min(len(s) - 1, max(0, int(round(q * (len(s) - 1)))))
    return round(s[idx], 3)


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--mode", choices=["sample1000", "full_dev_a4"], default="sample1000")
    ap.add_argument("--n-sample", type=int, default=1000)
    ap.add_argument("--seed", type=int, default=20261201)
    ap.add_argument("--workers", type=int, default=6)
    ap.add_argument("--timeout-s", type=float, default=10.0)
    ap.add_argument("--all-arms", action="store_true", help="Also run A0_abstraction, A2_default, and A7 BDD arms")
    args = ap.parse_args()

    assert 1 <= args.workers <= 8, "Max 8 concurrent processes per BRIEF Section 4"
    t0 = time.perf_counter()
    dev_rows = _load_dev_rows_with_exprs()

    if args.mode == "full_dev_a4":
        out_jsonl = ROOT / "results" / "s1_dev_full_a4_a4x_a6.jsonl"
        out_summary = ROOT / "results" / "s1_dev_full_a4_a4x_a6_summary.json"
        counts = Counter()
        a4x_only_examples: List[dict] = []
        a6_in_reasons = Counter()
        a4_in_reasons = Counter()
        a6_times: List[float] = []
        a4_times: List[float] = []
        a4x_times: List[float] = []

        with out_jsonl.open("w", encoding="utf-8") as fout:
            with mp.Pool(processes=args.workers) as pool:
                for rec in pool.imap(_eval_a4_a4x_only, dev_rows, chunksize=32):
                    fout.write(json.dumps(rec, separators=(",", ":")) + "\n")
                    counts["total"] += 1
                    if "parse_error" in rec:
                        counts["parse_error"] += 1
                        continue
                    rc = rec["row_class"]
                    counts[f"class_{rc}"] += 1
                    for arm in ("A4", "A6", "A4x"):
                        v = rec[arm]["verdict"]
                        counts[f"{arm}_{v}"] += 1
                        counts[f"{arm}_{rc}_{v}"] += 1
                        if v == "UNKNOWN":
                            counts[f"{arm}_unk_{rec[arm]['reason']}"] += 1
                    a4_times.append(rec["A4"]["ms"])
                    a6_times.append(rec["A6"]["ms"])
                    a4x_times.append(rec["A4x"]["ms"])
                    if rc == "IN":
                        if rec["A6"]["verdict"] == "UNKNOWN":
                            a6_in_reasons[str(rec["A6"]["reason"])] += 1
                        if rec["A4"]["verdict"] == "UNKNOWN":
                            a4_in_reasons[str(rec["A4"]["reason"])] += 1
                    if rec["A4x"]["verdict"] == "PROVED_EQUAL" and rec["A4"]["verdict"] != "PROVED_EQUAL":
                        counts["a4x_proved_a4_missed"] += 1
                        if len(a4x_only_examples) < 50:
                            a4x_only_examples.append(rec)
                    if rec["A4"]["verdict"] == "PROVED_EQUAL" and rec["A4x"]["verdict"] != "PROVED_EQUAL":
                        counts["a4_proved_a4x_missed"] += 1
                    if rec["A6"]["verdict"] == "PROVED_EQUAL" and rec["A4"]["verdict"] != "PROVED_EQUAL":
                        counts["a6_proved_a4_missed"] += 1
                        counts[f"a6_over_a4_{rc}"] += 1
                    if rec["A4"]["verdict"] == "PROVED_EQUAL" and rec["A6"]["verdict"] != "PROVED_EQUAL":
                        counts["a4_proved_a6_missed"] += 1

        elapsed_s = time.perf_counter() - t0
        dev_in_total = counts["class_IN"]
        alpha_in_rate = a6_in_reasons.get("alphabet_cap", 0) / dev_in_total if dev_in_total else 0.0
        summary = {
            "mode": "full_dev_a4_a4x_a6",
            "total_dev_rows": counts["total"],
            "elapsed_s": round(elapsed_s, 2),
            "jsonl_sha256": hashlib.sha256(out_jsonl.read_bytes()).hexdigest(),
            "counts": dict(sorted(counts.items())),
            "a6_in_unknown_reasons": dict(sorted(a6_in_reasons.items())),
            "a4_in_unknown_reasons": dict(sorted(a4_in_reasons.items())),
            "a6_in_alphabet_cap_rate": round(alpha_in_rate, 6),
            "timings_ms": {
                "A4": {"median": _pct(a4_times, 0.5), "p90": _pct(a4_times, 0.9), "p99": _pct(a4_times, 0.99)},
                "A6": {"median": _pct(a6_times, 0.5), "p90": _pct(a6_times, 0.9), "p99": _pct(a6_times, 0.99)},
                "A4x": {"median": _pct(a4x_times, 0.5), "p90": _pct(a4x_times, 0.9), "p99": _pct(a4x_times, 0.99)},
            },
            "a4x_proved_a4_missed_samples": a4x_only_examples[:20],
        }
        out_summary.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
        print(
            f"FULL DEV ({counts['total']} rows) in {elapsed_s:.1f}s: "
            f"A4_eq={counts['A4_PROVED_EQUAL']}, A4x_eq={counts['A4x_PROVED_EQUAL']}, A6_eq={counts['A6_PROVED_EQUAL']}, "
            f"A4x>A4={counts['a4x_proved_a4_missed']}, A6>A4(IN)={counts['a6_over_a4_IN']}, "
            f"A6_IN_alphabet_cap={a6_in_reasons.get('alphabet_cap', 0)}/{dev_in_total} ({alpha_in_rate*100:.3f}%)"
        )
        return 0

    # Mode: sample1000 (Gate S1(e) + S1(c) + all-arms dev timing audit)
    sampled = stratified_sample_dev(dev_rows, args.n_sample, args.seed)
    out_jsonl = ROOT / "results" / "s1_dev_1000.jsonl"
    out_summary = ROOT / "results" / "s1_dev_1000_summary.json"

    arm_verdicts: Dict[str, Counter] = defaultdict(Counter)
    arm_reasons: Dict[str, Counter] = defaultdict(Counter)
    arm_times: Dict[str, List[float]] = defaultdict(list)
    s1e_compared_bz = 0
    s1e_compared_z3 = 0
    s1e_disagreements: List[dict] = []
    s1c_probe_total = 0
    s1c_probe_fail = 0
    s1c_cex_total = 0
    s1c_cex_fail = 0
    a4x_over_a4 = 0
    a4x_over_a4_samples: List[dict] = []
    refuted_dataset_rows: List[dict] = []
    class_counts = Counter()

    tasks = [(r, args.timeout_s, args.all_arms) for r in sampled]
    with out_jsonl.open("w", encoding="utf-8") as fout:
        with mp.Pool(processes=args.workers) as pool:
            for rec in pool.imap(_eval_dev_sample_row, tasks, chunksize=1):
                fout.write(json.dumps(rec, separators=(",", ":")) + "\n")
                fout.flush()
                class_counts[rec["row_class"]] += 1
                if rec["row_class"] == "PARSE_ERROR":
                    continue

                for arm, info in rec["arms"].items():
                    v = info["verdict"]
                    arm_verdicts[arm][v] += 1
                    arm_verdicts[arm][f"{rec['row_class']}_{v}"] += 1
                    if v == "UNKNOWN":
                        arm_reasons[arm][str(info.get("reason"))] += 1
                    arm_times[arm].append(info["ms"])

                a6_v = rec["arms"]["A6"]["verdict"]
                if "s1c_probe_100k_ok" in rec:
                    s1c_probe_total += 1
                    if not rec["s1c_probe_100k_ok"]:
                        s1c_probe_fail += 1
                if "s1c_cex_ok" in rec:
                    s1c_cex_total += 1
                    if not rec["s1c_cex_ok"]:
                        s1c_cex_fail += 1
                    else:
                        refuted_dataset_rows.append(
                            {"dataset_id": rec["dataset_id"], "row_idx": rec["row_idx"], "cex": rec.get("a6_cex")}
                        )

                # Gate S1(e): compare A6 against Bitwuzla and Z3 whenever SMT decided within 10s
                bz_v = rec["arms"]["A0_default"]["verdict"]
                z3_v = rec["arms"]["A1_default"]["verdict"]
                if bz_v in ("PROVED_EQUAL", "REFUTED"):
                    s1e_compared_bz += 1
                    if a6_v in ("PROVED_EQUAL", "REFUTED") and a6_v != bz_v:
                        s1e_disagreements.append({"solver": "bitwuzla", "rec": rec})
                if z3_v in ("PROVED_EQUAL", "REFUTED"):
                    s1e_compared_z3 += 1
                    if a6_v in ("PROVED_EQUAL", "REFUTED") and a6_v != z3_v:
                        s1e_disagreements.append({"solver": "z3", "rec": rec})
                # Also cross-check A6 vs ALL other arms (never allow PROVED_EQUAL vs REFUTED contradiction!)
                for other_arm, info in rec["arms"].items():
                    ov = info["verdict"]
                    if a6_v in ("PROVED_EQUAL", "REFUTED") and ov in ("PROVED_EQUAL", "REFUTED") and a6_v != ov:
                        s1e_disagreements.append({"solver": other_arm, "rec": rec})

                if rec["arms"]["A4x"]["verdict"] == "PROVED_EQUAL" and rec["arms"]["A4"]["verdict"] != "PROVED_EQUAL":
                    a4x_over_a4 += 1
                    if len(a4x_over_a4_samples) < 20:
                        a4x_over_a4_samples.append(
                            {
                                "dataset_id": rec["dataset_id"],
                                "row_idx": rec["row_idx"],
                                "row_class": rec["row_class"],
                                "a4": rec["arms"]["A4"],
                                "a4x": rec["arms"]["A4x"],
                            }
                        )

    elapsed_s = time.perf_counter() - t0
    summary = {
        "gate": "S1(e)+S1(c)+dev_audit",
        "seed": args.seed,
        "n_sample": len(sampled),
        "timeout_s": args.timeout_s,
        "all_arms": args.all_arms,
        "elapsed_s": round(elapsed_s, 2),
        "jsonl_path": "results/s1_dev_1000.jsonl",
        "jsonl_sha256": hashlib.sha256(out_jsonl.read_bytes()).hexdigest(),
        "class_counts": dict(sorted(class_counts.items())),
        "s1e_compared_bitwuzla_decided": s1e_compared_bz,
        "s1e_compared_z3_decided": s1e_compared_z3,
        "s1e_disagreements_count": len(s1e_disagreements),
        "pass_s1e": len(s1e_disagreements) == 0,
        "s1c_proved_probed_100k": s1c_probe_total,
        "s1c_probe_failures": s1c_probe_fail,
        "s1c_refuted_cex_verified": s1c_cex_total,
        "s1c_cex_failures": s1c_cex_fail,
        "pass_s1c": (s1c_probe_fail == 0 and s1c_cex_fail == 0),
        "a4x_proved_a4_missed_in_sample": a4x_over_a4,
        "a4x_proved_a4_missed_samples": a4x_over_a4_samples,
        "refuted_dataset_rows": refuted_dataset_rows[:20],
        "arm_verdicts": {k: dict(sorted(v.items())) for k, v in sorted(arm_verdicts.items())},
        "arm_unknown_reasons": {k: dict(sorted(v.items())) for k, v in sorted(arm_reasons.items())},
        "arm_timings_ms": {
            k: {
                "median": _pct(v, 0.5),
                "p90": _pct(v, 0.9),
                "p99": _pct(v, 0.99),
            }
            for k, v in sorted(arm_times.items())
        },
        "sample_disagreements": s1e_disagreements[:10],
    }
    out_summary.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(
        f"S1(e) dev 1000 DONE in {elapsed_s:.1f}s: "
        f"disagreements={len(s1e_disagreements)} (bz_dec={s1e_compared_bz}, z3_dec={s1e_compared_z3}), "
        f"s1c_probes={s1c_probe_total} (fail={s1c_probe_fail}), A4x>A4={a4x_over_a4}"
    )
    for arm in sorted(arm_verdicts.keys()):
        v = arm_verdicts[arm]
        t = summary["arm_timings_ms"][arm]
        print(
            f"  {arm:15s}: EQ={v['PROVED_EQUAL']:4d} REF={v['REFUTED']:3d} UNK={v['UNKNOWN']:4d} "
            f"| med={t['median']:7.2f}ms p90={t['p90']:8.2f}ms | unk_reasons={dict(arm_reasons[arm])}"
        )
    return 1 if (s1e_disagreements or s1c_probe_fail or s1c_cex_fail) else 0


if __name__ == "__main__":
    raise SystemExit(main())
