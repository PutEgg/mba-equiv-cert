#!/usr/bin/env python3
"""N1-3: Census of OUT-class rows in split == 'dev' using the repo's own parser and tagger (NO regex).

Strictly reads ONLY split == 'dev' rows from data/third_party/splits.jsonl (never touches test).
Reports per dataset:
  - Total dev OUT rows
  - Rows with all non-constant multiplications strictly outside bitwise ops (AND/OR/XOR)
  - Rows with at least one non-constant multiplication inside a bitwise op (AND/OR/XOR)
  - Rows eligible for N1-4 (all non-const MUL outside bitwise ops AND no S-tag ops)
  - Maximum polynomial multiplication degree distribution
  - Active variable count distribution
"""

from __future__ import annotations

import json
import subprocess
import sys
import time
from collections import Counter, defaultdict
from pathlib import Path
from typing import Dict, List, Tuple

ROOT = Path(__file__).resolve().parent.parent.parent
sys.path.insert(0, str(ROOT))

from scripts.run_s1_dev_audit import _load_dev_rows_with_exprs
from src.ir import UNARY_OPS, ExprDAG, classify_pair, compute_tags
from src.parser import parse_pair


def analyze_dag_mul_structure(dag: ExprDAG) -> Tuple[bool, bool, int]:
    """Return (has_nonconst_mul, has_mul_inside_bitwise, max_outer_degree) purely on ExprDAG."""
    c_flags = dag.is_const_flags()
    reach = dag.reachable_nodes()
    has_mul = [False] * len(dag.nodes)
    deg = [0] * len(dag.nodes)
    mul_inside_bw = False

    for u in reach:
        nd = dag.nodes[u]
        op = nd.op
        if c_flags[u]:
            has_mul[u] = False
            deg[u] = 0
            continue
        if op == "VAR":
            has_mul[u] = False
            deg[u] = 1
        elif op in UNARY_OPS:
            has_mul[u] = has_mul[nd.lhs]
            deg[u] = deg[nd.lhs]
        elif op == "MUL":
            is_nc_mul = (not c_flags[nd.lhs]) and (not c_flags[nd.rhs])
            has_mul[u] = is_nc_mul or has_mul[nd.lhs] or has_mul[nd.rhs]
            deg[u] = deg[nd.lhs] + deg[nd.rhs]
        elif op in ("ADD", "SUB"):
            has_mul[u] = has_mul[nd.lhs] or has_mul[nd.rhs]
            deg[u] = max(deg[nd.lhs], deg[nd.rhs])
        elif op == "SHL":
            has_mul[u] = has_mul[nd.lhs] or has_mul[nd.rhs]
            deg[u] = deg[nd.lhs] if c_flags[nd.rhs] else 1
        elif op in ("AND", "OR", "XOR"):
            if has_mul[nd.lhs] or has_mul[nd.rhs]:
                mul_inside_bw = True
            has_mul[u] = has_mul[nd.lhs] or has_mul[nd.rhs]
            deg[u] = 1  # bitwise atom has outer polynomial degree 1
        else:
            # LSHR, ROTL, ROTR, UDIV, UREM
            has_mul[u] = has_mul[nd.lhs] or has_mul[nd.rhs]
            deg[u] = 1

    return has_mul[dag.root], mul_inside_bw, deg[dag.root]


def main() -> int:
    t0 = time.perf_counter()
    dev_rows = _load_dev_rows_with_exprs()
    out_rows = [r for r in dev_rows if r["row_class"] == "OUT"]

    per_ds: Dict[str, dict] = {}
    overall = Counter()
    overall_deg = Counter()
    overall_vars = Counter()
    eligible_keys: List[dict] = []

    by_ds: Dict[str, List[dict]] = defaultdict(list)
    for r in out_rows:
        by_ds[r["dataset_id"]].append(r)

    for ds_id in sorted(by_ds.keys()):
        ds_counts = Counter()
        ds_degs = Counter()
        ds_vars = Counter()
        ds_tags = Counter()
        for r in by_ds[ds_id]:
            d1, d2, names = parse_pair(r["obf"], r["gt"])
            cls, out_reasons = classify_pair(d1, d2)
            assert cls == "OUT", f"Unexpected IN row in dev_OUT: {ds_id}#{r['row_idx']}"
            tags = compute_tags(d1, d2, w=64)
            m1, in_bw1, deg1 = analyze_dag_mul_structure(d1)
            m2, in_bw2, deg2 = analyze_dag_mul_structure(d2)
            has_mul = m1 or m2
            mul_inside_bw = in_bw1 or in_bw2
            max_deg = max(deg1, deg2)
            n_vars = len(names)
            has_s = "S" in tags
            all_mul_outside = has_mul and (not mul_inside_bw)
            eligible = all_mul_outside and (not has_s) and ("shl_nonconst" not in out_reasons)

            ds_counts["total_dev_out"] += 1
            overall["total_dev_out"] += 1
            if all_mul_outside:
                ds_counts["all_mul_outside_bitwise"] += 1
                overall["all_mul_outside_bitwise"] += 1
            if mul_inside_bw:
                ds_counts["has_mul_inside_bitwise"] += 1
                overall["has_mul_inside_bitwise"] += 1
            if has_s:
                ds_counts["has_S_tag"] += 1
                overall["has_S_tag"] += 1
            if eligible:
                ds_counts["eligible_n1_4"] += 1
                overall["eligible_n1_4"] += 1
                eligible_keys.append(
                    {
                        "dataset_id": ds_id,
                        "row_idx": r["row_idx"],
                        "max_deg": max_deg,
                        "n_vars": n_vars,
                        "tags": tags,
                    }
                )
            ds_degs[max_deg] += 1
            ds_vars[n_vars] += 1
            overall_deg[max_deg] += 1
            overall_vars[n_vars] += 1
            for tg in tags:
                ds_tags[tg] += 1

        per_ds[ds_id] = {
            "total_dev_out": ds_counts["total_dev_out"],
            "all_mul_outside_bitwise": ds_counts["all_mul_outside_bitwise"],
            "has_mul_inside_bitwise": ds_counts["has_mul_inside_bitwise"],
            "has_S_tag": ds_counts["has_S_tag"],
            "eligible_n1_4": ds_counts["eligible_n1_4"],
            "max_degree_max": max(ds_degs.keys()),
            "degree_dist": {str(k): v for k, v in sorted(ds_degs.items())},
            "n_vars_min": min(ds_vars.keys()),
            "n_vars_max": max(ds_vars.keys()),
            "n_vars_dist": {str(k): v for k, v in sorted(ds_vars.items())},
            "tag_counts": dict(sorted(ds_tags.items())),
        }

    head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    dirty = bool(subprocess.check_output(["git", "status", "--porcelain", "--untracked-files=no"], cwd=ROOT, text=True).strip())
    summary = {
        "stage": "N1-3_dev_OUT_census",
        "git_head": head,
        "git_dirty": dirty,
        "elapsed_s": round(time.perf_counter() - t0, 2),
        "overall": dict(sorted(overall.items())),
        "overall_degree_dist": {str(k): v for k, v in sorted(overall_deg.items())},
        "overall_n_vars_dist": {str(k): v for k, v in sorted(overall_vars.items())},
        "per_dataset": per_ds,
    }
    res_dir = ROOT / "explore" / "n1_regular" / "results"
    res_dir.mkdir(parents=True, exist_ok=True)
    (res_dir / "n1_3_dev_out_census.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    with (res_dir / "n1_3_dev_out_eligible.jsonl").open("w", encoding="utf-8") as fout:
        for item in eligible_keys:
            fout.write(json.dumps(item, separators=(",", ":")) + "\n")

    print(
        f"N1-3 DEV OUT CENSUS ({overall['total_dev_out']} rows) DONE in {summary['elapsed_s']}s: "
        f"all_mul_outside={overall['all_mul_outside_bitwise']}, "
        f"mul_inside_bitwise={overall['has_mul_inside_bitwise']}, "
        f"has_S={overall['has_S_tag']}, eligible_n1_4={overall['eligible_n1_4']}"
    )
    print(f"  Overall degree dist: {summary['overall_degree_dist']}")
    print(f"  Overall n_vars dist: {summary['overall_n_vars_dist']}")
    for ds_id, info in per_ds.items():
        print(
            f"  {ds_id:38s}: total={info['total_dev_out']:3d} "
            f"outside={info['all_mul_outside_bitwise']:3d} inside={info['has_mul_inside_bitwise']:3d} "
            f"elig={info['eligible_n1_4']:3d} max_deg={info['max_degree_max']:2d} vars={info['n_vars_min']}..{info['n_vars_max']}"
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
