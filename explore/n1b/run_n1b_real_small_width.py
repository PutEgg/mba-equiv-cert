#!/usr/bin/env python3
"""N1b §2.6: Real dev expressions at small widths (w=8 for t<=2, w=6 for t=3) vs exhaustive evaluation.

Rules (DIRECTIVE_03A §2.6):
  - Stratified 300-row sample from the 1,338 eligible dev_OUT rows with n_vars <= 3.
  - Reduce constants in BOTH expressions modulo 2^w (preserving ** exponents and << shift counts).
  - Run N1 linear-rep prover AND independent exhaustive evaluator at the same width w.
  - Both verdicts MUST match on all 300 rows (0 disagreements).
  - Max 2 worker processes, run with nice -n 15.
"""

from __future__ import annotations

import argparse
import ast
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

ROOT = Path(__file__).resolve().parent.parent.parent
sys.path.insert(0, str(ROOT))

from explore.n1_regular.bruteforce_ref import exhaustive_is_zero
from explore.n1_regular.linear_rep import prove_pair_linear_rep
from explore.n1b.run_n1b_dev_full import _git_info, classify_dev_out_row
from scripts.run_s1_dev_audit import _load_dev_rows_with_exprs
from src.parser import parse_pair


def _const_eval_ast(node: ast.AST) -> int | None:
    if isinstance(node, ast.Constant) and isinstance(node.value, int):
        return int(node.value)
    if isinstance(node, ast.UnaryOp):
        v = _const_eval_ast(node.operand)
        if v is None:
            return None
        if isinstance(node.op, ast.UAdd):
            return v
        if isinstance(node.op, ast.USub):
            return -v
        if isinstance(node.op, ast.Invert):
            return ~v
    return None


class _ConstModder(ast.NodeTransformer):
    """Replace all integer value constants with (val % 2^w), keeping ** exponents and << shifts intact."""

    def __init__(self, w: int) -> None:
        self.w = w
        self.mask = (1 << w) - 1

    def visit_Constant(self, node: ast.Constant) -> ast.AST:
        if isinstance(node.value, int) and not isinstance(node.value, bool):
            return ast.copy_location(ast.Constant(value=int(node.value) & self.mask), node)
        return node

    def visit_BinOp(self, node: ast.BinOp) -> ast.AST:
        if isinstance(node.op, ast.Pow):
            node.left = self.visit(node.left)
            # Keep non-negative exponent unchanged
            return node
        if isinstance(node.op, ast.LShift):
            sh = _const_eval_ast(node.right)
            if sh is not None and sh >= self.w:
                return ast.copy_location(ast.Constant(value=0), node)
            node.left = self.visit(node.left)
            return node
        return self.generic_visit(node)


def mod_expr_constants(expr: str, w: int) -> str:
    tree = ast.parse(expr, mode="eval")
    modded = _ConstModder(w).visit(tree)
    ast.fix_missing_locations(modded)
    return ast.unparse(modded)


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


def _eval_row_2_6(args: Tuple[dict, float]) -> dict:
    row, timeout_s = args
    n_vars = row["n_vars"]
    w = 8 if n_vars <= 2 else 6
    e1_w = mod_expr_constants(row["obf"], w)
    e2_w = mod_expr_constants(row["gt"], w)
    diff_expr = f"({e1_w}) - ({e2_w})"

    t0 = time.perf_counter()
    bf_zero, bf_cex = exhaustive_is_zero(diff_expr, row["var_names"], w=w)
    bf_ms = round((time.perf_counter() - t0) * 1000.0, 3)

    r_lin = prove_pair_linear_rep(
        e1_w,
        e2_w,
        w=w,
        dim_cap=10000,
        state_cap=2048,
        alphabet_cap=8,
        timeout_s=timeout_s,
    )
    if r_lin.verdict == "UNKNOWN":
        agree = False
    else:
        agree = (r_lin.verdict == "PROVED_EQUAL") == bf_zero

    return {
        "dataset_id": row["dataset_id"],
        "row_idx": row["row_idx"],
        "category": row["category"],
        "n_vars": n_vars,
        "w": w,
        "bf_zero": bf_zero,
        "bf_cex": bf_cex,
        "bf_ms": bf_ms,
        "lin_verdict": r_lin.verdict,
        "lin_reason": r_lin.reason,
        "lin_ms": round(r_lin.elapsed_ms, 3),
        "lin_max_dim": r_lin.max_dim,
        "agree": agree,
    }


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--n-sample", type=int, default=300)
    ap.add_argument("--seed", type=int, default=20261201)
    ap.add_argument("--workers", type=int, default=2)
    ap.add_argument("--timeout-s", type=float, default=30.0)
    args = ap.parse_args()
    assert 1 <= args.workers <= 2, "DIRECTIVE_03A §2: max 2 processes"

    t0 = time.perf_counter()
    dev_rows = _load_dev_rows_with_exprs()
    pool: List[dict] = []
    for r in dev_rows:
        if r["row_class"] != "OUT":
            continue
        d1, d2, names = parse_pair(r["obf"], r["gt"])
        cat = classify_dev_out_row(d1, d2)
        if cat not in ("1_pure_poly", "2_poly_plus_var_bitwise", "3_poly_plus_arith_bitwise"):
            continue
        if len(names) <= 3:
            item = dict(r)
            item["category"] = cat
            item["n_vars"] = len(names)
            item["var_names"] = names
            pool.append(item)

    rng = random.Random(args.seed)
    sampled = _stratified_sample(pool, args.n_sample, rng)

    out_jsonl = ROOT / "explore" / "n1b" / "results" / "n1b_2_6_real_small_width.jsonl"
    out_summary = ROOT / "explore" / "n1b" / "results" / "n1b_2_6_real_small_width_summary.json"
    out_jsonl.parent.mkdir(parents=True, exist_ok=True)

    counts = Counter()
    by_w_t = Counter()
    by_cat: Dict[str, Counter] = defaultdict(Counter)
    by_ds: Dict[str, Counter] = defaultdict(Counter)
    mismatches: List[dict] = []

    tasks = [(r, args.timeout_s) for r in sampled]
    with out_jsonl.open("w", encoding="utf-8") as fout:
        with mp.Pool(processes=args.workers) as p:
            for rec in p.imap(_eval_row_2_6, tasks, chunksize=2):
                fout.write(json.dumps(rec, separators=(",", ":")) + "\n")
                counts["total"] += 1
                counts["bf_zero" if rec["bf_zero"] else "bf_nonzero"] += 1
                counts[f"lin_{rec['lin_verdict']}"] += 1
                by_w_t[f"w{rec['w']}_t{rec['n_vars']}"] += 1
                by_cat[rec["category"]]["total"] += 1
                by_cat[rec["category"]]["bf_zero" if rec["bf_zero"] else "bf_nonzero"] += 1
                by_ds[rec["dataset_id"]]["total"] += 1
                by_ds[rec["dataset_id"]]["bf_zero" if rec["bf_zero"] else "bf_nonzero"] += 1
                if rec["agree"]:
                    counts["agree"] += 1
                else:
                    counts["disagree_or_unknown"] += 1
                    mismatches.append(rec)

    elapsed_s = round(time.perf_counter() - t0, 2)
    head, dirty = _git_info()
    summary = {
        "stage": "N1b_2_6_real_small_width_exhaustive",
        "git_head": head,
        "git_dirty": dirty,
        "seed": args.seed,
        "workers": args.workers,
        "elapsed_s": elapsed_s,
        "pool_eligible_nvars_le3": len(pool),
        "n_sampled": len(sampled),
        "agree_count": counts["agree"],
        "disagree_or_unknown_count": counts["disagree_or_unknown"],
        "unknown_count": counts["lin_UNKNOWN"],
        "small_width_equal_count": counts["bf_zero"],
        "small_width_nonequal_count": counts["bf_nonzero"],
        "by_w_t": dict(sorted(by_w_t.items())),
        "by_category": {k: dict(sorted(v.items())) for k, v in sorted(by_cat.items())},
        "by_dataset": {k: dict(sorted(v.items())) for k, v in sorted(by_ds.items())},
        "mismatches": mismatches[:20],
        "pass": counts["disagree_or_unknown"] == 0 and counts["total"] == args.n_sample,
        "jsonl_path": "explore/n1b/results/n1b_2_6_real_small_width.jsonl",
        "jsonl_sha256": hashlib.sha256(out_jsonl.read_bytes()).hexdigest(),
    }
    out_summary.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(
        f"N1b 2.6 DONE in {elapsed_s}s: n={counts['total']}, agree={counts['agree']}, "
        f"disagree={counts['disagree_or_unknown']}, eq_at_small_w={counts['bf_zero']}, "
        f"neq_at_small_w={counts['bf_nonzero']}, pass={summary['pass']}"
    )
    return 0 if summary["pass"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
