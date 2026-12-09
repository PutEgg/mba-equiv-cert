#!/usr/bin/env python3
"""N1d (§3 of DIRECTIVE_03C.md): Bottom-up local Rule-1 simplification on the 252
mul-inside-bitwise dev rows + 1,260 (252 x 5) mutation soundness check.

Pipeline per DIRECTIVE_03C §3.2:
  1. For each of the 252 dev_OUT rows with MUL inside bitwise ops, run bottom-up maximal
     mul-outside-bitwise local Rule-1 simplification on obf and gt (verifying EVERY
     subtree replacement on 10,000 random + structured 64-bit probes).
  2. Re-classify the simplified pair with frozen src.ir.classify_pair + analyze_dag_mul_structure:
       - IN -> prove via frozen A6 CLI (`scripts/prove_cli.py --arm A6 --timeout-s 10.0`)
       - OUT (all MUL outside bitwise, no S) -> prove via N1 (`explore/n1_regular/linear_rep.py`)
       - STILL_MUL_IN_BW (or S) -> uncovered
  3. Generate 5 diverse confirmed non-equal 64-bit mutations per row (total 1,260), run
     EVERY mutation through the exact same simplify -> re-classify -> A6 CLI / N1 pipeline,
     and assert 0 PROVED_EQUAL verdicts (stop and report verbatim if any false positive occurs).
  4. Report both raw counts and deduplicated counts by `obf_hash` (from splits.jsonl), per dataset.

Rules:
  - Strictly dev split only; never touches test.
  - Max 2 worker processes, nice -n 15.
  - Commit code BEFORE running so git_head matches exact running code and git_dirty=False.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import multiprocessing as mp
import random
import subprocess
import sys
import time
from collections import Counter, defaultdict
from pathlib import Path
from typing import Dict, List, Optional, Tuple

import numpy as np

ROOT = Path(__file__).resolve().parent.parent.parent
sys.path.insert(0, str(ROOT))

from explore.n1_regular.linear_rep import prove_pair_linear_rep
from explore.n1_regular.run_n1_3_dev_census import analyze_dag_mul_structure
from explore.n1b.run_n1b_mut64 import MUT_KINDS, _mutate_expr_kind
from explore.n1d.local_simplify import simplify_expr_bottom_up
from scripts.run_s1_dev_audit import _load_dev_rows_with_exprs, _pct
from src.eval_ref import eval_dag_batch64, make_structured_and_random_probes64
from src.ir import classify_pair, compute_tags
from src.parser import parse_pair

_MUT_PROBE_CACHE: Dict[int, np.ndarray] = {}


def _get_mut_probes(nv: int) -> np.ndarray:
    k = max(nv, 1)
    arr = _MUT_PROBE_CACHE.get(k)
    if arr is None:
        arr = make_structured_and_random_probes64(k, n_random=512, seed=20261213 + k)
        _MUT_PROBE_CACHE[k] = arr
    return arr


def _git_info() -> Tuple[str, bool]:
    head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    tracked_dirty = bool(
        subprocess.check_output(["git", "status", "--porcelain", "--untracked-files=no"], cwd=ROOT, text=True).strip()
    )
    untracked_code = [
        ln
        for ln in subprocess.check_output(
            ["git", "status", "--porcelain", "--untracked-files=all", "--", "explore/n1d", "explore/n1c", "explore/n1b"],
            cwd=ROOT,
            text=True,
        ).splitlines()
        if ln.strip() and not ln.strip().endswith(".json")
    ]
    return head, (tracked_dirty or bool(untracked_code))


def _find_witness_any_class(e1: str, e2: str) -> Optional[Tuple[Dict[str, int], int, int]]:
    """Confirm non-equality on 64-bit probes WITHOUT rejecting mul_inside_bitwise expressions."""
    try:
        d1, d2, names = parse_pair(e1, e2)
    except Exception:
        return None
    X = _get_mut_probes(len(names))
    y1 = eval_dag_batch64(d1, X)
    y2 = eval_dag_batch64(d2, X)
    diff = np.flatnonzero(y1 != y2)
    if diff.size == 0:
        return None
    idx = int(diff[0])
    witness = {nm: int(X[j, idx]) for j, nm in enumerate(names)}
    return witness, int(y1[idx]), int(y2[idx])


def _reclassify_pair(obf: str, gt: str) -> Tuple[str, List[str]]:
    """Re-tag and classify a pair into: 'IN', 'OUT_MUL_OUTSIDE', or 'STILL_UNCOVERED'."""
    d1, d2, _names = parse_pair(obf, gt)
    row_class, _reasons = classify_pair(d1, d2)
    tags = compute_tags(d1, d2, w=64)
    if row_class == "IN":
        return "IN", tags
    if "S" in tags:
        return "STILL_UNCOVERED", tags
    _m1, in1, _ = analyze_dag_mul_structure(d1)
    _m2, in2, _ = analyze_dag_mul_structure(d2)
    if not (in1 or in2):
        return "OUT_MUL_OUTSIDE", tags
    return "STILL_UNCOVERED", tags


def _simplify_and_stage_row(row: dict) -> dict:
    """Worker: run local simplification, re-tag, and if OUT_MUL_OUTSIDE prove with N1."""
    t0 = time.perf_counter()
    s_obf = simplify_expr_bottom_up(row["obf"], w=64, timeout_s=5.0)
    s_gt = simplify_expr_bottom_up(row["gt"], w=64, timeout_s=5.0)
    simp_ms = (time.perf_counter() - t0) * 1000.0

    replaced = (s_obf.replacements_made + s_gt.replacements_made) > 0
    post_class, post_tags = _reclassify_pair(s_obf.simplified_expr, s_gt.simplified_expr)

    n1_verdict = None
    n1_reason = None
    n1_ms = 0.0
    if post_class == "OUT_MUL_OUTSIDE":
        r_n1 = prove_pair_linear_rep(
            s_obf.simplified_expr,
            s_gt.simplified_expr,
            w=64,
            dim_cap=10000,
            state_cap=1024,
            alphabet_cap=8,
            timeout_s=10.0,
        )
        n1_verdict = r_n1.verdict
        n1_reason = r_n1.reason
        n1_ms = r_n1.elapsed_ms

    return {
        "dataset_id": row["dataset_id"],
        "row_idx": row["row_idx"],
        "obf_hash": row["obf_hash"],
        "replaced": replaced,
        "replacements_obf": s_obf.replacements_made,
        "replacements_gt": s_gt.replacements_made,
        "probe_checks": s_obf.probe_checks_run + s_gt.probe_checks_run,
        "probe_failures": s_obf.probe_failures + s_gt.probe_failures,
        "simp_ms": round(simp_ms, 3),
        "post_class": post_class,
        "post_tags": post_tags,
        "obf_simp": s_obf.simplified_expr,
        "gt_simp": s_gt.simplified_expr,
        "n1_verdict": n1_verdict,
        "n1_reason": n1_reason,
        "n1_ms": round(n1_ms, 3),
    }


def _run_a6_cli_batch(items: List[Tuple[str, str, str]], timeout_s: float = 10.0) -> Dict[str, dict]:
    """Invoke frozen `scripts/prove_cli.py --arm A6` over stdin/stdout JSONL (single-threaded)."""
    if not items:
        return {}
    payload = "\n".join(
        json.dumps({"qid": qid, "obf": obf, "out": out_e, "width": 64}, separators=(",", ":"))
        for qid, obf, out_e in items
    ) + "\n"
    proc = subprocess.run(
        ["nice", "-n", "15", str(ROOT / ".venv" / "bin" / "python"), str(ROOT / "scripts" / "prove_cli.py"), "--arm", "A6", "--timeout-s", str(timeout_s)],
        input=payload,
        text=True,
        capture_output=True,
        cwd=ROOT,
        check=True,
    )
    out: Dict[str, dict] = {}
    for ln in proc.stdout.splitlines():
        s = ln.strip()
        if not s:
            continue
        rec = json.loads(s)
        out[rec["qid"]] = rec
    assert len(out) == len(items), f"CLI returned {len(out)} of {len(items)}"
    return out


def _mut_simplify_and_stage_batch(args: Tuple[dict, int]) -> List[dict]:
    """Worker: generate 5 confirmed non-equal mutations for a gap row, run local simplify + N1 if OUT_MUL_OUTSIDE."""
    row, seed_base = args
    rng = random.Random(seed_base)
    obf, gt = row["obf"], row["gt"]
    vnames = row["var_names"]
    seen: set = set()
    out: List[dict] = []

    for m_idx, kind in enumerate(MUT_KINDS):
        chosen = None
        for attempt in range(10):
            uk = kind if attempt < 8 else "highbit_poly_perturb"
            cand = _mutate_expr_kind(obf, vnames, uk, rng)
            if cand is None or cand == obf or cand in seen:
                continue
            wit = _find_witness_any_class(cand, gt)
            if wit is not None:
                seen.add(cand)
                chosen = (uk, cand, wit[0], wit[1], wit[2])
                break
        if chosen is None:
            cand = f"({obf}) + {1 << (m_idx * 13)}"
            wit = _find_witness_any_class(cand, gt)
            if wit is None:
                continue
            chosen = ("fallback_const_add", cand, wit[0], wit[1], wit[2])

        actual_kind, mut_obf, witness, y1, y2 = chosen
        t0 = time.perf_counter()
        s_obf = simplify_expr_bottom_up(mut_obf, w=64, timeout_s=5.0)
        s_gt = simplify_expr_bottom_up(gt, w=64, timeout_s=5.0)
        simp_ms = (time.perf_counter() - t0) * 1000.0
        post_class, _tags = _reclassify_pair(s_obf.simplified_expr, s_gt.simplified_expr)

        verdict = "UNCOVERED"
        reason = None
        prove_ms = 0.0
        if post_class == "OUT_MUL_OUTSIDE":
            r_n1 = prove_pair_linear_rep(
                s_obf.simplified_expr,
                s_gt.simplified_expr,
                w=64,
                dim_cap=10000,
                state_cap=1024,
                alphabet_cap=8,
                timeout_s=10.0,
            )
            verdict = r_n1.verdict
            reason = r_n1.reason
            prove_ms = r_n1.elapsed_ms
        elif post_class == "IN":
            verdict = "PENDING_A6_CLI"

        out.append(
            {
                "qid": f"{row['dataset_id']}#{row['row_idx']}#m{m_idx}",
                "dataset_id": row["dataset_id"],
                "row_idx": row["row_idx"],
                "obf_hash": row["obf_hash"],
                "mut_slot": m_idx,
                "mut_kind": actual_kind,
                "witness": witness,
                "y_mut": y1,
                "y_gt": y2,
                "replaced": (s_obf.replacements_made + s_gt.replacements_made) > 0,
                "probe_checks": s_obf.probe_checks_run + s_gt.probe_checks_run,
                "probe_failures": s_obf.probe_failures + s_gt.probe_failures,
                "simp_ms": round(simp_ms, 3),
                "post_class": post_class,
                "obf_simp": s_obf.simplified_expr if post_class == "IN" else "",
                "gt_simp": s_gt.simplified_expr if post_class == "IN" else "",
                "verdict": verdict,
                "reason": reason,
                "prove_ms": round(prove_ms, 3),
            }
        )
    return out


def _tally_records(recs: List[dict]) -> dict:
    c = Counter()
    times_total: List[float] = []
    times_simp: List[float] = []
    for r in recs:
        c["n_rows"] += 1
        if r["replaced"]:
            c["replaced_rows"] += 1
        c["replacements_total"] += r["replacements_obf"] + r["replacements_gt"]
        c["probe_checks"] += r["probe_checks"]
        c["probe_failures"] += r["probe_failures"]
        pc = r["post_class"]
        c[f"post_{pc}"] += 1
        v = r["final_verdict"]
        if v == "PROVED_EQUAL":
            c["proved_total"] += 1
            if pc == "IN":
                c["proved_by_A6"] += 1
            elif pc == "OUT_MUL_OUTSIDE":
                c["proved_by_N1"] += 1
        elif v == "REFUTED":
            c["refuted"] += 1
        elif v == "UNKNOWN":
            c["unknown_in_prover"] += 1
            c[f"unk_{r['final_reason']}"] += 1
        times_simp.append(r["simp_ms"])
        times_total.append(r["total_ms"])
    return {
        "n_rows": c["n_rows"],
        "replaced_rows": c["replaced_rows"],
        "replacements_total": c["replacements_total"],
        "post_IN": c["post_IN"],
        "post_OUT_MUL_OUTSIDE": c["post_OUT_MUL_OUTSIDE"],
        "post_STILL_UNCOVERED": c["post_STILL_UNCOVERED"],
        "proved_by_A6": c["proved_by_A6"],
        "proved_by_N1": c["proved_by_N1"],
        "proved_total": c["proved_total"],
        "unknown_in_prover": c["unknown_in_prover"],
        "refuted": c["refuted"],
        "probe_checks": c["probe_checks"],
        "probe_failures": c["probe_failures"],
        "simp_ms_med_p90_max": [_pct(times_simp, 0.5), _pct(times_simp, 0.9), round(max(times_simp), 3) if times_simp else 0.0],
        "total_ms_med_p90_max": [_pct(times_total, 0.5), _pct(times_total, 0.9), round(max(times_total), 3) if times_total else 0.0],
    }


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--workers", type=int, default=2)
    ap.add_argument("--seed", type=int, default=20261201)
    args = ap.parse_args()
    assert 1 <= args.workers <= 2, "DIRECTIVE_03C §3.2: max 2 processes"

    t_all = time.perf_counter()
    head, dirty = _git_info()

    # Load obf_hash mapping from splits.jsonl (dev split ONLY!)
    obf_hash_map: Dict[Tuple[str, int], str] = {}
    with (ROOT / "data" / "third_party" / "splits.jsonl").open(encoding="utf-8") as f:
        for ln in f:
            rec = json.loads(ln)
            if rec.get("split") == "dev":
                obf_hash_map[(rec["dataset_id"], rec["row_idx"])] = rec["obf_hash"]

    # Identify the exact 252 mul_inside_bitwise dev_OUT rows
    elig_keys = set()
    with (ROOT / "explore" / "n1_regular" / "results" / "n1_3_dev_out_eligible.jsonl").open(encoding="utf-8") as f:
        for ln in f:
            r = json.loads(ln)
            elig_keys.add((r["dataset_id"], r["row_idx"]))
    assert len(elig_keys) == 1338

    gap_rows: List[dict] = []
    for r in _load_dev_rows_with_exprs():
        if r["row_class"] != "OUT":
            continue
        k = (r["dataset_id"], r["row_idx"])
        if k in elig_keys or r["dataset_id"] == "cobra__obfuscatorx":
            continue
        _d1, _d2, names = parse_pair(r["obf"], r["gt"])
        item = dict(r)
        item["obf_hash"] = obf_hash_map[k]
        item["var_names"] = names
        gap_rows.append(item)
    assert len(gap_rows) == 252, f"Expected 252 gap rows, got {len(gap_rows)}"

    # Load prior A6 / A4x verdicts on these 252 rows for direct comparison
    prior_res: Dict[Tuple[str, int], Tuple[str, str]] = {}
    with (ROOT / "results" / "s1_dev_full_a4_a4x_a6.jsonl").open(encoding="utf-8") as f:
        for ln in f:
            rec = json.loads(ln)
            if rec["row_class"] == "OUT":
                prior_res[(rec["dataset_id"], rec["row_idx"])] = (rec["A6"]["verdict"], rec["A4x"]["verdict"])

    # Phase 1: Local simplify + N1 on all 252 rows
    staged: List[dict] = []
    with mp.Pool(processes=args.workers) as pool:
        for rec in pool.imap(_simplify_and_stage_row, gap_rows, chunksize=2):
            staged.append(rec)

    # Phase 2: Prove all rows that fell into IN using frozen A6 CLI (`scripts/prove_cli.py`)
    a6_items = [
        (f"{r['dataset_id']}#{r['row_idx']}", r["obf_simp"], r["gt_simp"])
        for r in staged
        if r["post_class"] == "IN"
    ]
    a6_out = _run_a6_cli_batch(a6_items, timeout_s=10.0)

    # Merge final verdicts + 10k probe cross-check on every PROVED_EQUAL
    out_dir = ROOT / "explore" / "n1d" / "results"
    out_dir.mkdir(parents=True, exist_ok=True)
    main_jsonl = out_dir / "n1d_252_local_simplify.jsonl"

    final_records: List[dict] = []
    orig_expr_map = {(r["dataset_id"], r["row_idx"]): (r["obf"], r["gt"]) for r in gap_rows}
    final_probe_fails = 0
    with main_jsonl.open("w", encoding="utf-8") as fout:
        for r in staged:
            qid = f"{r['dataset_id']}#{r['row_idx']}"
            if r["post_class"] == "IN":
                ar = a6_out[qid]
                fv = ar["verdict"]
                fr = ar.get("reason")
                pms = float(ar["ms"])
            elif r["post_class"] == "OUT_MUL_OUTSIDE":
                fv = r["n1_verdict"]
                fr = r["n1_reason"]
                pms = float(r["n1_ms"])
            else:
                fv = "UNCOVERED"
                fr = "still_mul_inside_bw"
                pms = 0.0

            a6_old, a4x_old = prior_res[(r["dataset_id"], r["row_idx"])]
            rec_out = {
                "dataset_id": r["dataset_id"],
                "row_idx": r["row_idx"],
                "obf_hash": r["obf_hash"],
                "prior_A6": a6_old,
                "prior_A4x": a4x_old,
                "replaced": r["replaced"],
                "replacements_obf": r["replacements_obf"],
                "replacements_gt": r["replacements_gt"],
                "probe_checks": r["probe_checks"],
                "probe_failures": r["probe_failures"],
                "simp_ms": r["simp_ms"],
                "prove_ms": round(pms, 3),
                "total_ms": round(r["simp_ms"] + pms, 3),
                "post_class": r["post_class"],
                "post_tags": r["post_tags"],
                "final_verdict": fv,
                "final_reason": fr,
            }
            if fv == "PROVED_EQUAL":
                obf_orig, gt_orig = orig_expr_map[(r["dataset_id"], r["row_idx"])]
                d1, d2, names = parse_pair(obf_orig, gt_orig)
                X = make_structured_and_random_probes64(max(len(names), 1), n_random=10_000, seed=20261215 + len(names))
                if not np.array_equal(eval_dag_batch64(d1, X), eval_dag_batch64(d2, X)):
                    final_probe_fails += 1
                    rec_out["orig_10k_probe_ok"] = False
                else:
                    rec_out["orig_10k_probe_ok"] = True
            fout.write(json.dumps(rec_out, separators=(",", ":")) + "\n")
            final_records.append(rec_out)

    # Deduplicate by obf_hash (both per-dataset and global)
    seen_global: set = set()
    dedup_global: List[dict] = []
    by_ds_raw: Dict[str, List[dict]] = defaultdict(list)
    by_ds_dedup: Dict[str, List[dict]] = defaultdict(list)
    seen_per_ds: Dict[str, set] = defaultdict(set)
    for r in final_records:
        ds = r["dataset_id"]
        h = r["obf_hash"]
        by_ds_raw[ds].append(r)
        if h not in seen_per_ds[ds]:
            seen_per_ds[ds].add(h)
            by_ds_dedup[ds].append(r)
        if h not in seen_global:
            seen_global.add(h)
            dedup_global.append(r)

    # Also tally incremental gain over prior (A6 | A4x) on the 168 previously-neither-proved rows
    prev_neither_raw = [r for r in final_records if r["prior_A6"] != "PROVED_EQUAL" and r["prior_A4x"] != "PROVED_EQUAL"]
    prev_neither_proved_raw = sum(1 for r in prev_neither_raw if r["final_verdict"] == "PROVED_EQUAL")
    prev_neither_dedup = [r for r in dedup_global if r["prior_A6"] != "PROVED_EQUAL" and r["prior_A4x"] != "PROVED_EQUAL"]
    prev_neither_proved_dedup = sum(1 for r in prev_neither_dedup if r["final_verdict"] == "PROVED_EQUAL")

    # Phase 3: Mutation soundness check (252 x 5 = 1,260 confirmed non-equal mutations)
    t_mut = time.perf_counter()
    mut_tasks = [(r, args.seed + idx * 17) for idx, r in enumerate(gap_rows)]
    mut_staged: List[dict] = []
    with mp.Pool(processes=args.workers) as pool:
        for batch in pool.imap(_mut_simplify_and_stage_batch, mut_tasks, chunksize=2):
            mut_staged.extend(batch)

    # Run frozen A6 CLI on all mutated pairs that landed in IN
    mut_a6_items = [
        (m["qid"], m["obf_simp"], m["gt_simp"])
        for m in mut_staged
        if m["post_class"] == "IN"
    ]
    mut_a6_out = _run_a6_cli_batch(mut_a6_items, timeout_s=10.0)

    mut_jsonl = out_dir / "n1d_mut64_soundness.jsonl"
    mut_verdicts = Counter()
    mut_post_class = Counter()
    mut_by_ds: Dict[str, Counter] = defaultdict(Counter)
    mut_false_eq: List[dict] = []
    mut_probe_checks = 0
    mut_probe_fails = 0
    with mut_jsonl.open("w", encoding="utf-8") as fout:
        for m in mut_staged:
            if m["post_class"] == "IN":
                ar = mut_a6_out[m["qid"]]
                m["verdict"] = ar["verdict"]
                m["reason"] = ar.get("reason")
                m["prove_ms"] = float(ar["ms"])
            m.pop("obf_simp", None)
            m.pop("gt_simp", None)
            m["false_proved_equal"] = m["verdict"] == "PROVED_EQUAL"
            fout.write(json.dumps(m, separators=(",", ":")) + "\n")
            mut_verdicts[m["verdict"]] += 1
            mut_post_class[m["post_class"]] += 1
            mut_by_ds[m["dataset_id"]]["total"] += 1
            mut_by_ds[m["dataset_id"]][m["verdict"]] += 1
            mut_probe_checks += m["probe_checks"]
            mut_probe_fails += m["probe_failures"]
            if m["false_proved_equal"]:
                mut_false_eq.append(m)

    mut_elapsed = round(time.perf_counter() - t_mut, 2)
    total_elapsed = round(time.perf_counter() - t_all, 2)

    # Re-check git_dirty at end? No, use head/dirty captured at start before writing jsonls/jsons
    summary = {
        "stage": "N1d_local_simplify_252_gap",
        "git_head": head,
        "git_dirty": dirty,
        "elapsed_s": total_elapsed,
        "workers": args.workers,
        "seed": args.seed,
        "a6_invoked_via_frozen_cli": "scripts/prove_cli.py --arm A6 --timeout-s 10.0",
        "raw_overall": _tally_records(final_records),
        "raw_per_dataset": {ds: _tally_records(lst) for ds, lst in sorted(by_ds_raw.items())},
        "dedup_obf_hash_overall": _tally_records(dedup_global),
        "dedup_obf_hash_per_dataset": {ds: _tally_records(lst) for ds, lst in sorted(by_ds_dedup.items())},
        "previously_neither_A6_nor_A4x": {
            "raw_total": len(prev_neither_raw),
            "raw_now_proved": prev_neither_proved_raw,
            "dedup_total": len(prev_neither_dedup),
            "dedup_now_proved": prev_neither_proved_dedup,
        },
        "orig_10k_probe_failures_on_proved": final_probe_fails,
        "mutation_soundness": {
            "elapsed_s": mut_elapsed,
            "confirmed_noneq_total": len(mut_staged),
            "post_class_counts": dict(sorted(mut_post_class.items())),
            "verdicts": dict(sorted(mut_verdicts.items())),
            "by_dataset": {ds: dict(sorted(c.items())) for ds, c in sorted(mut_by_ds.items())},
            "subtree_probe_checks": mut_probe_checks,
            "subtree_probe_failures": mut_probe_fails,
            "false_proved_equal_count": len(mut_false_eq),
            "false_proved_equal_samples": mut_false_eq[:10],
            "pass": len(mut_false_eq) == 0 and mut_probe_fails == 0 and len(mut_staged) == 252 * 5,
        },
        "criterion_pass": (len(mut_false_eq) == 0 and mut_probe_fails == 0 and final_probe_fails == 0),
        "main_jsonl_sha256": hashlib.sha256(main_jsonl.read_bytes()).hexdigest(),
        "mut_jsonl_sha256": hashlib.sha256(mut_jsonl.read_bytes()).hexdigest(),
    }
    (out_dir / "n1d_summary.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")

    ro = summary["raw_overall"]
    do = summary["dedup_obf_hash_overall"]
    ms = summary["mutation_soundness"]
    print(
        f"N1d DONE in {total_elapsed}s: "
        f"RAW(n={ro['n_rows']}, repl={ro['replaced_rows']}, IN={ro['post_IN']}, OUT_out={ro['post_OUT_MUL_OUTSIDE']}, "
        f"uncov={ro['post_STILL_UNCOVERED']}, proved={ro['proved_total']} [A6={ro['proved_by_A6']}, N1={ro['proved_by_N1']}]) | "
        f"DEDUP(n={do['n_rows']}, repl={do['replaced_rows']}, IN={do['post_IN']}, OUT_out={do['post_OUT_MUL_OUTSIDE']}, "
        f"uncov={do['post_STILL_UNCOVERED']}, proved={do['proved_total']} [A6={do['proved_by_A6']}, N1={do['proved_by_N1']}]) | "
        f"MUT(n={ms['confirmed_noneq_total']}, verdicts={ms['verdicts']}, false_EQ={ms['false_proved_equal_count']}, pass={ms['pass']})"
    )
    return 0 if summary["criterion_pass"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
