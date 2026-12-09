#!/usr/bin/env python3
"""N1-4 ablation (minterm compression on vs off) and 64-bit mutation soundness check."""

from __future__ import annotations

import json
import random
import subprocess
import sys
import time
from collections import Counter
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parent.parent.parent
sys.path.insert(0, str(ROOT))

from explore.n1_regular.linear_rep import prove_zero_linear_rep
from scripts.run_s1_dev_audit import _load_dev_rows_with_exprs
from src.eval_ref import eval_dag_batch64, make_structured_and_random_probes64
from src.parser import parse_pair


def main() -> int:
    res_dir = ROOT / "explore" / "n1_regular" / "results"
    rows_n14 = [json.loads(ln) for ln in (res_dir / "n1_4_dev64_200.jsonl").open(encoding="utf-8")]
    want = {(r["dataset_id"], r["row_idx"]) for r in rows_n14}
    expr_map = {}
    for r in _load_dev_rows_with_exprs():
        k = (r["dataset_id"], r["row_idx"])
        if k in want:
            expr_map[k] = (r["obf"], r["gt"])

    # Ablation A: disable minterm compression on exact same 200 rows (timeout 5s)
    t0 = time.perf_counter()
    nocomp_v = Counter()
    nocomp_unk = Counter()
    nocomp_dims = []
    for r in rows_n14:
        obf, gt = expr_map[(r["dataset_id"], r["row_idx"])]
        res = prove_zero_linear_rep(
            f"({obf}) - ({gt})",
            w=64,
            dim_cap=10000,
            state_cap=1024,
            alphabet_cap=8,
            timeout_s=5.0,
            enable_minterm_compress=False,
        )
        nocomp_v[res.verdict] += 1
        if res.verdict == "UNKNOWN":
            nocomp_unk[str(res.reason)] += 1
        if res.max_dim > 0:
            nocomp_dims.append(res.max_dim)
    nocomp_dims.sort()

    # Ablation B: 64-bit mutation soundness check on the 198 proved rows
    rng = random.Random(20261201)
    mut_v = Counter()
    mut_false_eq = 0
    mut_confirmed = 0
    for r in rows_n14:
        if r["verdict"] != "PROVED_EQUAL":
            continue
        obf, gt = expr_map[(r["dataset_id"], r["row_idx"])]
        _d1, _d2, names = parse_pair(obf, gt)
        v0 = names[0]
        mut_obf = rng.choice([f"({obf}) + 1", f"({obf}) + 9223372036854775808", f"({obf}) + ({v0} * {v0})"])
        dm, dg, mnames = parse_pair(mut_obf, gt)
        X = make_structured_and_random_probes64(max(len(mnames), 1), n_random=1000, seed=99)
        if np.array_equal(eval_dag_batch64(dm, X), eval_dag_batch64(dg, X)):
            continue
        mut_confirmed += 1
        rm = prove_zero_linear_rep(
            f"({mut_obf}) - ({gt})",
            w=64,
            dim_cap=10000,
            state_cap=1024,
            alphabet_cap=8,
            timeout_s=10.0,
        )
        mut_v[rm.verdict] += 1
        if rm.verdict == "PROVED_EQUAL":
            mut_false_eq += 1

    alg_zero = sum(
        1 for r in rows_n14 if r["verdict"] == "PROVED_EQUAL" and r["max_dim"] == 1 and r["max_howell_rows"] == 0
    )
    needed_howell = [
        r for r in rows_n14 if r["verdict"] == "PROVED_EQUAL" and (r["max_dim"] > 1 or r["max_howell_rows"] > 0)
    ]
    nh_dims = sorted(r["max_dim"] for r in needed_howell)
    nh_ms = sorted(r["ms"] for r in needed_howell)

    def _q(arr, q):
        return arr[min(len(arr) - 1, max(0, int(round(q * (len(arr) - 1)))))] if arr else 0

    head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    dirty = bool(
        subprocess.check_output(["git", "status", "--porcelain", "--untracked-files=no"], cwd=ROOT, text=True).strip()
    )
    out = {
        "stage": "N1-4_ablation_and_64bit_mutation_check",
        "git_head": head,
        "git_dirty": dirty,
        "elapsed_s": round(time.perf_counter() - t0, 2),
        "with_minterm_compress_breakdown": {
            "proved_total": sum(1 for r in rows_n14 if r["verdict"] == "PROVED_EQUAL"),
            "algebraic_zero_before_howell": alg_zero,
            "needed_howell_propagation": len(needed_howell),
            "needed_howell_dim_med": _q(nh_dims, 0.5),
            "needed_howell_dim_p90": _q(nh_dims, 0.9),
            "needed_howell_dim_max": nh_dims[-1] if nh_dims else 0,
            "needed_howell_ms_med": round(_q(nh_ms, 0.5), 3),
            "needed_howell_ms_p90": round(_q(nh_ms, 0.9), 3),
            "needed_howell_ms_max": round(nh_ms[-1], 3) if nh_ms else 0.0,
        },
        "ablation_no_minterm_compress_5s": {
            "verdicts": dict(sorted(nocomp_v.items())),
            "unknown_reasons": dict(sorted(nocomp_unk.items())),
            "dim_med": _q(nocomp_dims, 0.5),
            "dim_p90": _q(nocomp_dims, 0.9),
            "dim_max": nocomp_dims[-1] if nocomp_dims else 0,
        },
        "mutation_64bit_soundness": {
            "confirmed_noneq": mut_confirmed,
            "verdicts": dict(sorted(mut_v.items())),
            "false_proved_equal": mut_false_eq,
        },
    }
    (res_dir / "n1_4_ablation_and_mut64.json").write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(out, indent=2))
    return 1 if mut_false_eq else 0


if __name__ == "__main__":
    raise SystemExit(main())
