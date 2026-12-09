#!/usr/bin/env python3
"""N1b §2.7: Scaled 64-bit mutation soundness check (>= 5,000 confirmed non-equal pairs).

Rules (DIRECTIVE_03A §2.7):
  - For each of the 1,338 eligible dev_OUT rows, generate 5 diverse mutations
    (flip constant bit, swap operator, perturb coefficient, mutate variable/negate,
    subtle high-bit polynomial perturbation).
  - Confirm EVERY mutated pair is genuinely non-equal via an explicit concrete 64-bit witness input.
  - Total confirmed non-equal pairs must be >= 5,000 (target ~6,690).
  - Any PROVED_EQUAL verdict from N1 on a confirmed non-equal pair is a soundness failure (must be 0).
  - Max 2 worker processes, run with nice -n 15.
"""

from __future__ import annotations

import argparse
import ast
import copy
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
from explore.n1b.run_n1b_dev_full import _git_info, classify_dev_out_row
from scripts.run_s1_dev_audit import _load_dev_rows_with_exprs
from src.eval_ref import eval_dag_batch64, make_structured_and_random_probes64
from src.parser import parse_pair

MASK64 = (1 << 64) - 1
_PROBE_CACHE: Dict[int, np.ndarray] = {}


def _get_probes_mut(nv: int) -> np.ndarray:
    k = max(nv, 1)
    arr = _PROBE_CACHE.get(k)
    if arr is None:
        arr = make_structured_and_random_probes64(k, n_random=512, seed=20261207 + k)
        _PROBE_CACHE[k] = arr
    return arr


def _find_concrete_witness(e1: str, e2: str) -> Optional[Tuple[Dict[str, int], int, int]]:
    try:
        d1, d2, names = parse_pair(e1, e2)
    except Exception:
        return None
    # Keep mutations strictly inside N1 syntax class (no MUL accidentally placed inside bitwise)
    _m1, in1, _ = analyze_dag_mul_structure(d1)
    _m2, in2, _ = analyze_dag_mul_structure(d2)
    if in1 or in2:
        return None
    X = _get_probes_mut(len(names))
    y1 = eval_dag_batch64(d1, X)
    y2 = eval_dag_batch64(d2, X)
    diff = np.flatnonzero(y1 != y2)
    if diff.size == 0:
        return None
    idx = int(diff[0])
    witness = {nm: int(X[j, idx]) for j, nm in enumerate(names)}
    return witness, int(y1[idx]), int(y2[idx])


def _collect_mutable_sites(tree: ast.AST) -> Tuple[List[ast.Constant], List[ast.BinOp], List[ast.Name]]:
    consts: List[ast.Constant] = []
    binops: List[ast.BinOp] = []
    names: List[ast.Name] = []

    def walk(node: ast.AST, in_exp_or_shift_rhs: bool = False) -> None:
        if isinstance(node, ast.Constant) and isinstance(node.value, int) and not in_exp_or_shift_rhs:
            consts.append(node)
            return
        if isinstance(node, ast.Name) and not in_exp_or_shift_rhs:
            names.append(node)
            return
        if isinstance(node, ast.BinOp):
            if isinstance(node.op, (ast.Add, ast.Sub, ast.BitAnd, ast.BitOr, ast.BitXor)):
                binops.append(node)
            walk(node.left, in_exp_or_shift_rhs)
            rhs_locked = in_exp_or_shift_rhs or isinstance(node.op, (ast.Pow, ast.LShift))
            walk(node.right, rhs_locked)
            return
        for ch in ast.iter_child_nodes(node):
            walk(ch, in_exp_or_shift_rhs)

    walk(tree)
    return consts, binops, names


def _mutate_expr_kind(expr: str, var_names: List[str], kind: str, rng: random.Random) -> Optional[str]:
    v0 = var_names[0] if var_names else "x"
    if kind == "highbit_poly_perturb":
        choice = rng.choice(
            [
                f"({expr}) + (4611686018427387904 * {v0} * ({v0} - 1))",  # 2^62 * x*(x-1): 0 mod 2^63, nonzero at bit 63
                f"({expr}) + (9223372036854775808 * {v0})",  # 2^63 * x
                f"({expr}) + 9223372036854775808",  # 2^63
            ]
        )
        return choice

    try:
        tree = ast.parse(expr, mode="eval")
    except SyntaxError:
        return None
    tree_c = copy.deepcopy(tree)
    consts, binops, names = _collect_mutable_sites(tree_c)

    if kind == "const_bitflip":
        if consts:
            node = rng.choice(consts)
            bit = rng.choice([0, 1, 2, 7, 15, 31, 62, 63])
            node.value = (int(node.value) ^ (1 << bit)) & MASK64
            return ast.unparse(tree_c)
        bit = rng.choice([0, 1, 31, 63])
        return f"({expr}) + {1 << bit}"

    if kind == "op_swap":
        if binops:
            node = rng.choice(binops)
            if isinstance(node.op, ast.Add):
                node.op = ast.Sub()
            elif isinstance(node.op, ast.Sub):
                node.op = ast.Add()
            elif isinstance(node.op, ast.BitAnd):
                node.op = rng.choice([ast.BitOr(), ast.BitXor()])
            elif isinstance(node.op, ast.BitOr):
                node.op = rng.choice([ast.BitAnd(), ast.BitXor()])
            elif isinstance(node.op, ast.BitXor):
                node.op = rng.choice([ast.BitAnd(), ast.BitOr()])
            return ast.unparse(tree_c)
        return f"({expr}) + ({v0} * {v0}) + 1"

    if kind == "coeff_delta":
        if consts:
            node = rng.choice(consts)
            delta = rng.choice([1, 2, 3, 1 << 32, 1 << 63])
            sign = rng.choice([1, -1])
            node.value = (int(node.value) + sign * delta) & MASK64
            return ast.unparse(tree_c)
        return f"({expr}) + {rng.choice([1, 3, 5])}"

    if kind == "var_or_not_mut":
        if names and len(var_names) >= 2:
            node = rng.choice(names)
            others = [nm for nm in var_names if nm != node.id]
            node.id = rng.choice(others)
            return ast.unparse(tree_c)
        if names:
            target = rng.choice(names)
            # Replace target Name with (~target) via a one-shot NodeTransformer
            done = [False]

            class _NegVar(ast.NodeTransformer):
                def visit_Name(self, nd: ast.Name) -> ast.AST:
                    if not done[0] and nd is target:
                        done[0] = True
                        return ast.UnaryOp(op=ast.Invert(), operand=nd)
                    return nd

            tree_c = _NegVar().visit(tree_c)
            ast.fix_missing_locations(tree_c)
            return ast.unparse(tree_c)
        return f"({expr}) + {v0}"

    return None


MUT_KINDS = ("const_bitflip", "op_swap", "coeff_delta", "var_or_not_mut", "highbit_poly_perturb")


def _eval_row_mutations(args: Tuple[dict, int, float, int]) -> List[dict]:
    row, seed_base, timeout_s, dim_cap = args
    rng = random.Random(seed_base)
    obf, gt = row["obf"], row["gt"]
    vnames = row["var_names"]
    results: List[dict] = []
    seen_muts: set = set()

    for m_idx, kind in enumerate(MUT_KINDS):
        chosen: Optional[Tuple[str, str, Dict[str, int], int, int]] = None
        # Try requested mutation kind up to 8 times, then deterministic fallback if needed
        for attempt in range(10):
            use_kind = kind if attempt < 8 else "highbit_poly_perturb"
            cand = _mutate_expr_kind(obf, vnames, use_kind, rng)
            if cand is None or cand == obf or cand in seen_muts:
                continue
            wit = _find_concrete_witness(cand, gt)
            if wit is not None:
                seen_muts.add(cand)
                chosen = (use_kind, cand, wit[0], wit[1], wit[2])
                break
        if chosen is None:
            # Guaranteed fallback: add distinct bit offset
            cand = f"({obf}) + {1 << (m_idx * 13)}"
            wit = _find_concrete_witness(cand, gt)
            if wit is None:
                continue
            chosen = ("fallback_const_add", cand, wit[0], wit[1], wit[2])

        actual_kind, mut_obf, witness, y1, y2 = chosen
        r_n1 = prove_pair_linear_rep(
            mut_obf,
            gt,
            w=64,
            dim_cap=dim_cap,
            state_cap=1024,
            alphabet_cap=8,
            timeout_s=timeout_s,
        )
        results.append(
            {
                "dataset_id": row["dataset_id"],
                "row_idx": row["row_idx"],
                "category": row["category"],
                "mut_slot": m_idx,
                "mut_kind": actual_kind,
                "witness": witness,
                "y_mut": y1,
                "y_gt": y2,
                "n1_verdict": r_n1.verdict,
                "n1_reason": r_n1.reason,
                "n1_ms": round(r_n1.elapsed_ms, 3),
                "n1_max_dim": r_n1.max_dim,
                "false_proved_equal": r_n1.verdict == "PROVED_EQUAL",
            }
        )
    return results


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--seed", type=int, default=20261201)
    ap.add_argument("--workers", type=int, default=2)
    ap.add_argument("--timeout-s", type=float, default=10.0)
    ap.add_argument("--dim-cap", type=int, default=10000)
    args = ap.parse_args()
    assert 1 <= args.workers <= 2, "DIRECTIVE_03A §2: max 2 processes"

    t0 = time.perf_counter()
    dev_rows = _load_dev_rows_with_exprs()
    eligible: List[dict] = []
    for r in dev_rows:
        if r["row_class"] != "OUT":
            continue
        d1, d2, names = parse_pair(r["obf"], r["gt"])
        cat = classify_dev_out_row(d1, d2)
        if cat in ("1_pure_poly", "2_poly_plus_var_bitwise", "3_poly_plus_arith_bitwise"):
            item = dict(r)
            item["category"] = cat
            item["var_names"] = names
            eligible.append(item)

    assert len(eligible) == 1338

    out_jsonl = ROOT / "explore" / "n1b" / "results" / "n1b_2_7_mut64.jsonl"
    out_summary = ROOT / "explore" / "n1b" / "results" / "n1b_2_7_mut64_summary.json"
    out_jsonl.parent.mkdir(parents=True, exist_ok=True)

    verdicts = Counter()
    unk_reasons = Counter()
    by_kind = Counter()
    by_cat: Dict[str, Counter] = defaultdict(Counter)
    false_eq_records: List[dict] = []
    total_confirmed = 0

    tasks = [(r, args.seed + idx * 17, args.timeout_s, args.dim_cap) for idx, r in enumerate(eligible)]
    with out_jsonl.open("w", encoding="utf-8") as fout:
        with mp.Pool(processes=args.workers) as pool:
            for batch in pool.imap(_eval_row_mutations, tasks, chunksize=4):
                for rec in batch:
                    fout.write(json.dumps(rec, separators=(",", ":")) + "\n")
                    total_confirmed += 1
                    v = rec["n1_verdict"]
                    verdicts[v] += 1
                    by_kind[rec["mut_kind"]] += 1
                    by_cat[rec["category"]][v] += 1
                    if v == "UNKNOWN":
                        unk_reasons[str(rec["n1_reason"])] += 1
                    if rec["false_proved_equal"]:
                        false_eq_records.append(rec)

    elapsed_s = round(time.perf_counter() - t0, 2)
    head, dirty = _git_info()
    summary = {
        "stage": "N1b_2_7_mut64_soundness",
        "git_head": head,
        "git_dirty": dirty,
        "seed": args.seed,
        "workers": args.workers,
        "elapsed_s": elapsed_s,
        "eligible_source_rows": len(eligible),
        "confirmed_noneq_total": total_confirmed,
        "meets_5000_min": total_confirmed >= 5000,
        "verdicts": dict(sorted(verdicts.items())),
        "unknown_reasons": dict(sorted(unk_reasons.items())),
        "false_proved_equal_count": len(false_eq_records),
        "by_mut_kind": dict(sorted(by_kind.items())),
        "by_category": {k: dict(sorted(v.items())) for k, v in sorted(by_cat.items())},
        "false_proved_equal_samples": false_eq_records[:10],
        "pass": total_confirmed >= 5000 and len(false_eq_records) == 0,
        "jsonl_path": "explore/n1b/results/n1b_2_7_mut64.jsonl",
        "jsonl_sha256": hashlib.sha256(out_jsonl.read_bytes()).hexdigest(),
    }
    out_summary.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(
        f"N1b 2.7 DONE in {elapsed_s}s: confirmed={total_confirmed}, REFUTED={verdicts['REFUTED']}, "
        f"UNKNOWN={verdicts['UNKNOWN']}, false_PROVED_EQUAL={len(false_eq_records)}, pass={summary['pass']}"
    )
    return 0 if summary["pass"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
