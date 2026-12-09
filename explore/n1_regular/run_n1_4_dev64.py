#!/usr/bin/env python3
"""N1-4: 64-bit feasibility benchmark on 200 stratified dev_OUT rows with all MUL outside bitwise ops.

Per DIRECTIVE_03.md N1-4:
  - Strictly uses ONLY split == 'dev' rows where all non-constant MUL are outside bitwise ops.
  - Stratified 200-row sample across datasets (seed=20261201), timeout 10s per query.
  - Reports dimension distribution, timing distribution, proved vs unknown counts and reasons.
  - Cross-checks EVERY PROVED_EQUAL verdict with:
      (a) 10,000 random + structured 64-bit probes via src.eval_ref.eval_dag_batch64
      (b) SMT solver (Bitwuzla default, 5s timeout) whenever SMT finishes within timeout
    False PROVED_EQUAL count must be 0.
  - Max 2 worker processes, run with nice -n 15.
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
from typing import Dict, List, Tuple

import numpy as np

ROOT = Path(__file__).resolve().parent.parent.parent
sys.path.insert(0, str(ROOT))

from explore.n1_regular.linear_rep import prove_pair_linear_rep
from explore.n1_regular.run_n1_3_dev_census import analyze_dag_mul_structure
from scripts.run_s1_dev_audit import _load_dev_rows_with_exprs, _pct
from src.eval_ref import eval_dag_batch64, make_structured_and_random_probes64
from src.ir import compute_tags
from src.parser import parse_pair
from src.smt import prove_bitwuzla

_PROBE_CACHE: Dict[int, np.ndarray] = {}


def _get_probes_10k(nv: int) -> np.ndarray:
    k = max(nv, 1)
    arr = _PROBE_CACHE.get(k)
    if arr is None:
        arr = make_structured_and_random_probes64(k, n_random=10_000, seed=20261203 + k)
        _PROBE_CACHE[k] = arr
    return arr


def _stratified_sample(pool: List[dict], k: int, rng: random.Random) -> List[dict]:
    by_ds: Dict[str, List[dict]] = defaultdict(list)
    for r in pool:
        by_ds[r["dataset_id"]].append(r)
    for ds in by_ds:
        by_ds[ds].sort(key=lambda x: x["row_idx"])
        rng.shuffle(by_ds[ds])
    ds_ids = sorted(by_ds.keys())
    out: List[dict] = []
    idx = 0
    while len(out) < min(k, len(pool)):
        added = False
        for ds in ds_ids:
            if idx < len(by_ds[ds]) and len(out) < k:
                out.append(by_ds[ds][idx])
                added = True
        if not added:
            break
        idx += 1
    return out


def _eval_n1_4_row(args: Tuple[dict, float, int, float]) -> dict:
    row, timeout_s, dim_cap, smt_timeout_s = args
    r = prove_pair_linear_rep(
        row["obf"],
        row["gt"],
        w=64,
        dim_cap=dim_cap,
        state_cap=1024,
        alphabet_cap=8,
        timeout_s=timeout_s,
    )
    rec = {
        "dataset_id": row["dataset_id"],
        "row_idx": row["row_idx"],
        "n_vars": row["n_vars"],
        "max_deg_ast": row["max_deg_ast"],
        "tags": row["tags"],
        "verdict": r.verdict,
        "reason": r.reason,
        "ms": round(r.elapsed_ms, 3),
        "n_atoms": r.n_atoms,
        "max_deg_rep": r.max_degree,
        "max_dim": r.max_dim,
        "max_howell_rows": r.max_howell_rows,
        "probe_10k_ok": None,
        "smt_verdict": None,
        "smt_ms": None,
        "false_proved_equal": False,
    }
    if r.verdict == "PROVED_EQUAL":
        d1, d2, names = parse_pair(row["obf"], row["gt"])
        X = _get_probes_10k(len(names))
        p_ok = bool(np.array_equal(eval_dag_batch64(d1, X), eval_dag_batch64(d2, X)))
        rec["probe_10k_ok"] = p_ok
        rs = prove_bitwuzla(d1, d2, w=64, timeout_ms=int(smt_timeout_s * 1000), config="default")
        rec["smt_verdict"] = rs.verdict
        rec["smt_ms"] = round(rs.elapsed_ms, 3)
        if (not p_ok) or (rs.verdict == "REFUTED"):
            rec["false_proved_equal"] = True
    return rec


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--n-sample", type=int, default=200)
    ap.add_argument("--seed", type=int, default=20261201)
    ap.add_argument("--workers", type=int, default=2)
    ap.add_argument("--timeout-s", type=float, default=10.0)
    ap.add_argument("--smt-timeout-s", type=float, default=5.0)
    ap.add_argument("--dim-cap", type=int, default=10000)
    args = ap.parse_args()

    assert 1 <= args.workers <= 2, "DIRECTIVE_03 Sec. 0: max 2 processes for N1"
    t0 = time.perf_counter()

    # Load all dev_OUT rows with all non-const MUL strictly outside bitwise ops
    dev_rows = _load_dev_rows_with_exprs()
    pool: List[dict] = []
    for r in dev_rows:
        if r["row_class"] != "OUT":
            continue
        d1, d2, names = parse_pair(r["obf"], r["gt"])
        m1, in_bw1, deg1 = analyze_dag_mul_structure(d1)
        m2, in_bw2, deg2 = analyze_dag_mul_structure(d2)
        if (m1 or m2) and not (in_bw1 or in_bw2):
            item = dict(r)
            item["n_vars"] = len(names)
            item["max_deg_ast"] = max(deg1, deg2)
            item["tags"] = compute_tags(d1, d2, w=64)
            pool.append(item)

    rng = random.Random(args.seed)
    sampled = _stratified_sample(pool, args.n_sample, rng)

    # Also load existing dev A4x & A6 verdicts for comparison on these exact rows
    dev_ref: Dict[Tuple[str, int], Tuple[str, str]] = {}
    with (ROOT / "results" / "s1_dev_full_a4_a4x_a6.jsonl").open(encoding="utf-8") as f:
        for line in f:
            rec = json.loads(line)
            dev_ref[(rec["dataset_id"], rec["row_idx"])] = (rec["A6"]["verdict"], rec["A4x"]["verdict"])

    out_jsonl = ROOT / "explore" / "n1_regular" / "results" / "n1_4_dev64_200.jsonl"
    out_summary = ROOT / "explore" / "n1_regular" / "results" / "n1_4_dev64_200_summary.json"
    out_jsonl.parent.mkdir(parents=True, exist_ok=True)

    verdicts = Counter()
    unk_reasons = Counter()
    per_ds: Dict[str, Counter] = defaultdict(Counter)
    dims_all: List[int] = []
    dims_proved: List[int] = []
    rows_all: List[int] = []
    times_all: List[float] = []
    times_proved: List[float] = []
    smt_checked = Counter()
    probe_checked = 0
    probe_failures = 0
    false_proved = 0
    vs_a6_a4x = Counter()

    tasks = [(r, args.timeout_s, args.dim_cap, args.smt_timeout_s) for r in sampled]
    with out_jsonl.open("w", encoding="utf-8") as fout:
        with mp.Pool(processes=args.workers) as pool_mp:
            for rec in pool_mp.imap(_eval_n1_4_row, tasks, chunksize=1):
                a6v, a4xv = dev_ref.get((rec["dataset_id"], rec["row_idx"]), ("UNKNOWN", "UNKNOWN"))
                rec["dev_A6_verdict"] = a6v
                rec["dev_A4x_verdict"] = a4xv
                fout.write(json.dumps(rec, separators=(",", ":")) + "\n")
                fout.flush()

                v = rec["verdict"]
                ds = rec["dataset_id"]
                verdicts[v] += 1
                per_ds[ds]["n"] += 1
                per_ds[ds][v] += 1
                if a6v == "PROVED_EQUAL":
                    per_ds[ds]["A6_EQ"] += 1
                if a4xv == "PROVED_EQUAL":
                    per_ds[ds]["A4x_EQ"] += 1
                if v == "UNKNOWN":
                    unk_reasons[str(rec["reason"])] += 1
                    per_ds[ds][f"unk_{rec['reason']}"] += 1
                if rec["max_dim"] > 0:
                    dims_all.append(rec["max_dim"])
                rows_all.append(rec["max_howell_rows"])
                times_all.append(rec["ms"])
                if v == "PROVED_EQUAL":
                    dims_proved.append(rec["max_dim"])
                    times_proved.append(rec["ms"])
                    probe_checked += 1
                    if not rec["probe_10k_ok"]:
                        probe_failures += 1
                    smt_checked[str(rec["smt_verdict"])] += 1
                    if a6v != "PROVED_EQUAL":
                        vs_a6_a4x["N1_proved_A6_missed"] += 1
                    if a4xv != "PROVED_EQUAL":
                        vs_a6_a4x["N1_proved_A4x_missed"] += 1
                else:
                    if a4xv == "PROVED_EQUAL":
                        vs_a6_a4x["A4x_proved_N1_missed"] += 1
                if rec["false_proved_equal"]:
                    false_proved += 1

    elapsed_s = time.perf_counter() - t0
    head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    dirty = bool(subprocess.check_output(["git", "status", "--porcelain", "--untracked-files=no"], cwd=ROOT, text=True).strip())

    def _q_int(arr: List[int], q: float) -> int:
        if not arr:
            return 0
        s = sorted(arr)
        return s[min(len(s) - 1, max(0, int(round(q * (len(s) - 1)))))]

    proved_rate_pct = round(100.0 * verdicts["PROVED_EQUAL"] / len(sampled), 2) if sampled else 0.0
    med_dim_all = _q_int(dims_all, 0.5)
    if false_proved > 0:
        verdict_n1 = "UNSOUND"
    elif med_dim_all > 5000 or proved_rate_pct < 30.0:
        verdict_n1 = "IMPRACTICAL_IN_CURRENT_FORM"
    elif proved_rate_pct >= 70.0:
        verdict_n1 = "WORTH_FORMALIZING"
    else:
        verdict_n1 = "BORDERLINE_30_TO_70_PCT"

    summary = {
        "stage": "N1-4_dev64_feasibility",
        "git_head": head,
        "git_dirty": dirty,
        "seed": args.seed,
        "timeout_s": args.timeout_s,
        "smt_timeout_s": args.smt_timeout_s,
        "dim_cap": args.dim_cap,
        "pool_all_mul_outside_dev_out": len(pool),
        "n_sampled": len(sampled),
        "elapsed_s": round(elapsed_s, 2),
        "verdict_n1_criterion": verdict_n1,
        "proved_rate_pct": proved_rate_pct,
        "verdicts": dict(sorted(verdicts.items())),
        "unknown_reasons": dict(sorted(unk_reasons.items())),
        "false_proved_equal_count": false_proved,
        "probe_10k_checked": probe_checked,
        "probe_10k_failures": probe_failures,
        "smt_crosscheck_on_proved": dict(sorted(smt_checked.items())),
        "vs_dev_A6_A4x": dict(sorted(vs_a6_a4x.items())),
        "dim_dist_all_with_rep": {
            "count": len(dims_all),
            "median": med_dim_all,
            "p90": _q_int(dims_all, 0.9),
            "p99": _q_int(dims_all, 0.99),
            "max": max(dims_all) if dims_all else 0,
        },
        "dim_dist_proved": {
            "count": len(dims_proved),
            "median": _q_int(dims_proved, 0.5),
            "p90": _q_int(dims_proved, 0.9),
            "p99": _q_int(dims_proved, 0.99),
            "max": max(dims_proved) if dims_proved else 0,
        },
        "howell_rows_dist_all": {
            "median": _q_int(rows_all, 0.5),
            "p90": _q_int(rows_all, 0.9),
            "max": max(rows_all) if rows_all else 0,
        },
        "timings_ms_all": {"median": _pct(times_all, 0.5), "p90": _pct(times_all, 0.9), "p99": _pct(times_all, 0.99), "max": round(max(times_all), 3) if times_all else 0.0},
        "timings_ms_proved": {"median": _pct(times_proved, 0.5), "p90": _pct(times_proved, 0.9), "p99": _pct(times_proved, 0.99), "max": round(max(times_proved), 3) if times_proved else 0.0},
        "per_dataset": {ds: dict(sorted(c.items())) for ds, c in sorted(per_ds.items())},
        "jsonl_path": "explore/n1_regular/results/n1_4_dev64_200.jsonl",
        "jsonl_sha256": hashlib.sha256(out_jsonl.read_bytes()).hexdigest(),
    }
    out_summary.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(
        f"N1-4 DONE in {elapsed_s:.1f}s: n={len(sampled)}, PROVED={verdicts['PROVED_EQUAL']} ({proved_rate_pct}%), "
        f"UNK={verdicts['UNKNOWN']} ({dict(unk_reasons)}), false_EQ={false_proved}, "
        f"med_dim={med_dim_all}, med_ms={summary['timings_ms_all']['median']}, criterion={verdict_n1}"
    )
    for ds, c in sorted(per_ds.items()):
        print(f"  {ds:38s}: n={c['n']:2d} N1_EQ={c['PROVED_EQUAL']:2d} A4x_EQ={c['A4x_EQ']:2d} A6_EQ={c['A6_EQ']:2d} UNK={c['UNKNOWN']:2d}")
    return 1 if false_proved else 0


if __name__ == "__main__":
    raise SystemExit(main())
