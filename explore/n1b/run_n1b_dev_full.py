#!/usr/bin/env python3
"""N1b §§2.1-2.4: Full dev_OUT evaluation (all 1,338 eligible rows), 4-category table,
4-tier incremental attribution, and independent falling-factorial check on all pure poly rows.

Rules:
  - Strictly uses ONLY split == 'dev' rows; never touches 'test'.
  - Max 2 worker processes, run with nice -n 15.
  - Must be committed to git BEFORE running so git_head matches exact running code and git_dirty=False.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import multiprocessing as mp
import subprocess
import sys
import time
from collections import Counter, defaultdict
from pathlib import Path
from typing import Dict, List, Optional, Tuple

import numpy as np

ROOT = Path(__file__).resolve().parent.parent.parent
sys.path.insert(0, str(ROOT))

from explore.n1_regular.linear_rep import (
    _AtomLimitError,
    _LayeredAtom,
    _atom_var,
    _compile_bitwise_subtree,
    _const_eval_z,
    _poly_add,
    _poly_mul,
    _poly_scale,
    _weighted_to_atom,
    parse_n1_expr,
    prove_pair_linear_rep,
)
from explore.n1_regular.run_n1_3_dev_census import analyze_dag_mul_structure
from explore.n1b.falling_factorial import (
    is_monomial_poly_null_ff,
    prove_pure_poly_pair_ff,
    self_test_against_exhaustive,
)
from scripts.run_s1_dev_audit import _load_dev_rows_with_exprs, _pct
from src.eval_ref import eval_dag_batch64, make_structured_and_random_probes64
from src.ir import UNARY_OPS, ExprDAG, compute_tags
from src.parser import parse_pair

BIN_BW = frozenset({"AND", "OR", "XOR"})
ALL_BW = frozenset({"AND", "OR", "XOR", "NOT"})
ARITH_OPS = frozenset({"ADD", "SUB", "NEG", "MUL", "SHL"})

_PROBE_CACHE: Dict[int, np.ndarray] = {}


def _get_probes_10k(nv: int) -> np.ndarray:
    k = max(nv, 1)
    arr = _PROBE_CACHE.get(k)
    if arr is None:
        arr = make_structured_and_random_probes64(k, n_random=10_000, seed=20261205 + k)
        _PROBE_CACHE[k] = arr
    return arr


def _git_info() -> Tuple[str, bool]:
    head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    tracked_dirty = bool(
        subprocess.check_output(["git", "status", "--porcelain", "--untracked-files=no"], cwd=ROOT, text=True).strip()
    )
    untracked_code = [
        ln
        for ln in subprocess.check_output(
            ["git", "status", "--porcelain", "--untracked-files=all", "--", "explore/n1b", "explore/n1_regular"],
            cwd=ROOT,
            text=True,
        ).splitlines()
        if ln.strip() and not ln.strip().endswith(".json")
    ]
    return head, (tracked_dirty or bool(untracked_code))


def classify_dev_out_row(d1: ExprDAG, d2: ExprDAG) -> str:
    """Classify a dev_OUT pair into the 4 categories of DIRECTIVE_03A §2.2 (plus excluded_S_tag)."""
    _m1, in1, _deg1 = analyze_dag_mul_structure(d1)
    _m2, in2, _deg2 = analyze_dag_mul_structure(d2)
    if in1 or in2:
        return "4_mul_inside_bitwise"
    tags = compute_tags(d1, d2, w=64)
    if "S" in tags:
        return "excluded_S_tag"

    def _one(dag: ExprDAG) -> Tuple[bool, bool]:
        reach = dag.reachable_nodes()
        is_const: Dict[int, bool] = {}
        has_ar: Dict[int, bool] = {}
        has_any_bw = False
        ar_in_bin_bw = False
        for u in reach:
            nd = dag.nodes[u]
            if nd.op == "CONST":
                is_const[u] = True
                has_ar[u] = False
            elif nd.op == "VAR":
                is_const[u] = False
                has_ar[u] = False
            elif nd.op in UNARY_OPS:
                is_const[u] = is_const[nd.lhs]
                has_ar[u] = (not is_const[u]) and (nd.op in ARITH_OPS or has_ar[nd.lhs])
            else:
                is_const[u] = is_const[nd.lhs] and is_const[nd.rhs]
                has_ar[u] = (not is_const[u]) if nd.op in ARITH_OPS else (has_ar[nd.lhs] or has_ar[nd.rhs])
            if nd.op in ALL_BW and not is_const[u]:
                has_any_bw = True
            if nd.op in BIN_BW and not is_const[u]:
                if has_ar[nd.lhs] or has_ar[nd.rhs]:
                    ar_in_bin_bw = True
        return has_any_bw, ar_in_bin_bw

    bw1, ar1 = _one(d1)
    bw2, ar2 = _one(d2)
    if not (bw1 or bw2):
        return "1_pure_poly"
    if ar1 or ar2:
        return "3_poly_plus_arith_bitwise"
    return "2_poly_plus_var_bitwise"


def check_tier1_expanded_poly_zero(
    e1: str,
    e2: str,
    w: int = 64,
    dim_cap: int = 10000,
    state_cap: int = 1024,
    alphabet_cap: int = 8,
    timeout_s: float = 10.0,
) -> Tuple[bool, bool]:
    """Tier 1 check (DIRECTIVE_03A §2.3): unconditionally expand ALL stateless layer-invariant
    Boolean atoms into the (2^t - 1) canonical nonzero minterms + constant 1 (even when
    n_stateless <= 2^t - 1!), and check whether (e1) - (e2) collapses formally to 0 mod 2^w
    WITHOUT any bit-by-bit propagation.

    Also returns a diagnostic bool `minterm_ff_zero`: whether the minterm-expanded polynomial
    (when all atoms are stateless and it did not collapse formally to 0) is a multivariate
    null polynomial in the minterms via falling-factorial criterion.
    """
    mask = (1 << w) - 1
    deadline = time.perf_counter() + timeout_s
    try:
        dag = parse_n1_expr(f"({e1}) - ({e2})")
    except Exception:
        return False, False
    t = len(dag.var_names)
    if t > alphabet_cap:
        return False, False

    atom_list: List[_LayeredAtom] = []
    atom_map: Dict[_LayeredAtom, int] = {}
    inner_memo: Dict[int, Tuple[int, List[Tuple[int, _LayeredAtom]]]] = {}

    def intern_atom(a: _LayeredAtom) -> Dict[Tuple[int, ...], int]:
        if a.max_states == 1:
            is_c = True
            cval = 0
            for i in range(w):
                o0 = a.outs[i][0]
                b0 = o0[0]
                if any(b != b0 for b in o0):
                    is_c = False
                    break
                if b0:
                    cval |= 1 << i
            if is_c:
                return {(): cval & mask} if (cval & mask) else {}
        aid = atom_map.get(a)
        if aid is None:
            aid = len(atom_list)
            atom_map[a] = aid
            atom_list.append(a)
        return {(aid,): 1}

    outer_nodes: set[int] = set()
    stk = [dag.root]
    while stk:
        u = stk.pop()
        if u in outer_nodes:
            continue
        outer_nodes.add(u)
        nd = dag.nodes[u]
        if nd.op in ("ADD", "SUB", "MUL"):
            stk.append(nd.a)
            stk.append(nd.b)
        elif nd.op in ("NEG", "NOT"):
            stk.append(nd.a)
        elif nd.op == "SHL":
            if _const_eval_z(dag, nd.b) is not None:
                stk.append(nd.a)

    poly_memo: Dict[int, Dict[Tuple[int, ...], int]] = {}
    try:
        for u in dag.reachable():
            if u not in outer_nodes:
                continue
            if time.perf_counter() > deadline:
                return False, False
            nd = dag.nodes[u]
            op = nd.op
            if op == "CONST":
                v = nd.val & mask
                poly_memo[u] = {} if v == 0 else {(): v}
            elif op == "VAR":
                poly_memo[u] = intern_atom(_atom_var(nd.a, w, t))
            elif op == "NEG":
                poly_memo[u] = _poly_scale(poly_memo[nd.a], -1, mask)
            elif op == "NOT":
                neg_p = _poly_scale(poly_memo[nd.a], -1, mask)
                poly_memo[u] = _poly_add(neg_p, {(): (-1) & mask}, mask, 1)
            elif op == "ADD":
                poly_memo[u] = _poly_add(poly_memo[nd.a], poly_memo[nd.b], mask, 1)
            elif op == "SUB":
                poly_memo[u] = _poly_add(poly_memo[nd.a], poly_memo[nd.b], mask, -1)
            elif op == "MUL":
                poly_memo[u] = _poly_mul(poly_memo[nd.a], poly_memo[nd.b], mask, poly_cap=dim_cap * 8)
            elif op == "SHL":
                sv = _const_eval_z(dag, nd.b)
                if sv is None:
                    return False, False
                poly_memo[u] = {} if sv >= w else _poly_scale(poly_memo[nd.a], 1 << sv, mask)
            elif op in ("AND", "OR", "XOR"):
                k_sub, t_sub = _compile_bitwise_subtree(dag, u, w, t, state_cap, deadline, inner_memo)
                atom = _weighted_to_atom(w, t, k_sub, t_sub, state_cap, deadline)
                poly_memo[u] = intern_atom(atom)
            else:
                return False, False
    except _AtomLimitError:
        return False, False

    poly = poly_memo[dag.root]
    if not poly:
        return True, True

    # Unconditionally expand ALL stateless layer-invariant atoms into the (2^t - 1) nonzero minterms!
    S = 1 << t
    sl_ids = [aid for aid, a in enumerate(atom_list) if a.is_stateless_layer_invariant]
    if t > 0 and sl_ids:
        new_atoms_count = 0
        old_to_poly: Dict[int, Dict[Tuple[int, ...], int]] = {}
        has_stateful = False
        for aid, a in enumerate(atom_list):
            if not a.is_stateless_layer_invariant:
                has_stateful = True
                old_to_poly[aid] = {(new_atoms_count,): 1}
                new_atoms_count += 1
        minterm_ids: Dict[int, int] = {}
        for aid in sl_ids:
            tt = atom_list[aid].outs[0][0]
            b0 = tt[0]
            p_atom: Dict[Tuple[int, ...], int] = {}
            if b0:
                p_atom[()] = (-1) & mask
            for sig in range(1, S):
                coeff = (tt[sig] - b0) & mask
                if coeff != 0:
                    mid = minterm_ids.get(sig)
                    if mid is None:
                        mid = new_atoms_count
                        new_atoms_count += 1
                        minterm_ids[sig] = mid
                    p_atom[(mid,)] = coeff
            old_to_poly[aid] = p_atom
        try:
            new_poly: Dict[Tuple[int, ...], int] = {}
            for mon, c in poly.items():
                term_p: Dict[Tuple[int, ...], int] = {(): c}
                for aid in mon:
                    term_p = _poly_mul(term_p, old_to_poly[aid], mask, poly_cap=dim_cap * 8)
                new_poly = _poly_add(new_poly, term_p, mask, 1)
        except _AtomLimitError:
            return False, False
        if not new_poly:
            return True, True
        # Diagnostic: check if new_poly (in minterms/atoms) is a multivariate null polynomial over Z/2^wZ
        # (sufficient condition for zero, since every atom takes values in Z/2^wZ)
        if not has_stateful and new_atoms_count <= 16 and len(new_poly) <= 2000:
            try:
                if is_monomial_poly_null_ff(new_poly, new_atoms_count, w=w):
                    return False, True
            except Exception:
                pass
    return False, False


def _eval_eligible_row(args: Tuple[dict, float, int]) -> dict:
    row, timeout_s, dim_cap = args
    obf, gt = row["obf"], row["gt"]
    cat = row["category"]

    # 1. N1 linear-rep prover
    r_n1 = prove_pair_linear_rep(
        obf,
        gt,
        w=64,
        dim_cap=dim_cap,
        state_cap=1024,
        alphabet_cap=8,
        timeout_s=timeout_s,
    )

    # 2. Tier 1 unconditional minterm expansion check (no bit-by-bit propagation)
    t1_zero, minterm_ff_zero = check_tier1_expanded_poly_zero(
        obf, gt, w=64, dim_cap=dim_cap, state_cap=1024, alphabet_cap=8, timeout_s=timeout_s
    )

    # 3. Tier 2 independent falling-factorial check on ALL cat1_pure_poly rows
    ff_verdict: Optional[str] = None
    ff_ms: Optional[float] = None
    ff_disagree = False
    if cat == "1_pure_poly":
        r_ff = prove_pure_poly_pair_ff(obf, gt, w=64)
        ff_verdict = r_ff.verdict
        ff_ms = round(r_ff.elapsed_ms, 3)
        if r_n1.verdict in ("PROVED_EQUAL", "REFUTED") and r_ff.verdict in ("PROVED_EQUAL", "REFUTED"):
            if r_n1.verdict != r_ff.verdict:
                ff_disagree = True
        elif r_ff.verdict != r_n1.verdict:
            ff_disagree = True

    # 4. 10k 64-bit probes soundness check on every PROVED_EQUAL row
    probe_10k_ok: Optional[bool] = None
    if r_n1.verdict == "PROVED_EQUAL":
        d1, d2, names = parse_pair(obf, gt)
        X = _get_probes_10k(len(names))
        probe_10k_ok = bool(np.array_equal(eval_dag_batch64(d1, X), eval_dag_batch64(d2, X)))

    a4x_v = row["dev_A4x_verdict"]
    a6_v = row["dev_A6_verdict"]

    # Earliest-tier assignment per DIRECTIVE_03A §2.3
    if t1_zero:
        tier = "tier1_expanded_poly_zero"
    elif ff_verdict == "PROVED_EQUAL":
        tier = "tier2_falling_factorial"
    elif a4x_v == "PROVED_EQUAL":
        tier = "tier3_A4x"
    elif r_n1.verdict == "PROVED_EQUAL":
        tier = "tier4_only_N1"
    else:
        tier = "unproved"

    # Also compute stricter diagnostic tier where Tier 2 includes minterm-substituted falling factorial
    if t1_zero:
        tier_with_mff = "tier1_expanded_poly_zero"
    elif ff_verdict == "PROVED_EQUAL" or minterm_ff_zero:
        tier_with_mff = "tier2_falling_factorial_incl_minterm"
    elif a4x_v == "PROVED_EQUAL":
        tier_with_mff = "tier3_A4x"
    elif r_n1.verdict == "PROVED_EQUAL":
        tier_with_mff = "tier4_only_N1"
    else:
        tier_with_mff = "unproved"

    # Also compute stricter diagnostic tier where Tier 1 forbids carry-atom minimization on Cat 3
    # (purely syntactic stateless Boolean atoms ONLY: only applies to Cat 1/2 where bitwise has no arith)
    t1_syntactic = t1_zero and (cat != "3_poly_plus_arith_bitwise")
    if t1_syntactic:
        tier_syntactic_t1 = "tier1_syntactic_only"
    elif ff_verdict == "PROVED_EQUAL":
        tier_syntactic_t1 = "tier2_falling_factorial"
    elif a4x_v == "PROVED_EQUAL":
        tier_syntactic_t1 = "tier3_A4x"
    elif r_n1.verdict == "PROVED_EQUAL":
        tier_syntactic_t1 = "tier4_only_N1"
    else:
        tier_syntactic_t1 = "unproved"

    return {
        "dataset_id": row["dataset_id"],
        "row_idx": row["row_idx"],
        "category": cat,
        "n_vars": row["n_vars"],
        "max_deg_ast": row["max_deg_ast"],
        "n1_verdict": r_n1.verdict,
        "n1_reason": r_n1.reason,
        "n1_ms": round(r_n1.elapsed_ms, 3),
        "n1_max_dim": r_n1.max_dim,
        "n1_max_howell_rows": r_n1.max_howell_rows,
        "tier1_expanded_poly_zero": t1_zero,
        "minterm_ff_zero": minterm_ff_zero,
        "ff_verdict": ff_verdict,
        "ff_ms": ff_ms,
        "ff_disagree": ff_disagree,
        "dev_A4x_verdict": a4x_v,
        "dev_A6_verdict": a6_v,
        "tier": tier,
        "tier_with_minterm_ff": tier_with_mff,
        "tier_syntactic_t1": tier_syntactic_t1,
        "probe_10k_ok": probe_10k_ok,
        "expr_pair_hash": hashlib.sha256(f"{obf}\n===\n{gt}".encode("utf-8")).hexdigest()[:16],
    }


def _dist_int(vals: List[int]) -> dict:
    if not vals:
        return {"count": 0, "median": 0, "p90": 0, "p99": 0, "max": 0}
    s = sorted(vals)
    q = lambda p: s[min(len(s) - 1, max(0, int(round(p * (len(s) - 1)))))]
    return {"count": len(s), "median": q(0.5), "p90": q(0.9), "p99": q(0.99), "max": s[-1]}


def _dist_ms(vals: List[float]) -> dict:
    if not vals:
        return {"count": 0, "median": 0.0, "p90": 0.0, "p99": 0.0, "max": 0.0}
    return {
        "count": len(vals),
        "median": _pct(vals, 0.5),
        "p90": _pct(vals, 0.9),
        "p99": _pct(vals, 0.99),
        "max": round(max(vals), 3),
    }


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--workers", type=int, default=2)
    ap.add_argument("--timeout-s", type=float, default=10.0)
    ap.add_argument("--dim-cap", type=int, default=10000)
    args = ap.parse_args()
    assert 1 <= args.workers <= 2, "DIRECTIVE_03A §2: max 2 processes"

    t0 = time.perf_counter()
    ff_selftest = self_test_against_exhaustive()
    assert ff_selftest["discrepancies"] == 0

    # Load existing dev A4x / A6 verdicts
    dev_ref: Dict[Tuple[str, int], Tuple[str, str]] = {}
    with (ROOT / "results" / "s1_dev_full_a4_a4x_a6.jsonl").open(encoding="utf-8") as f:
        for line in f:
            rec = json.loads(line)
            dev_ref[(rec["dataset_id"], rec["row_idx"])] = (rec["A6"]["verdict"], rec["A4x"]["verdict"])

    dev_rows = _load_dev_rows_with_exprs()
    cat_counts_all = Counter()
    eligible_rows: List[dict] = []
    for r in dev_rows:
        if r["row_class"] != "OUT":
            continue
        d1, d2, names = parse_pair(r["obf"], r["gt"])
        cat = classify_dev_out_row(d1, d2)
        cat_counts_all[cat] += 1
        if cat in ("1_pure_poly", "2_poly_plus_var_bitwise", "3_poly_plus_arith_bitwise"):
            _m1, _i1, deg1 = analyze_dag_mul_structure(d1)
            _m2, _i2, deg2 = analyze_dag_mul_structure(d2)
            a6v, a4xv = dev_ref[(r["dataset_id"], r["row_idx"])]
            item = dict(r)
            item["category"] = cat
            item["n_vars"] = len(names)
            item["max_deg_ast"] = max(deg1, deg2)
            item["dev_A6_verdict"] = a6v
            item["dev_A4x_verdict"] = a4xv
            eligible_rows.append(item)

    assert len(eligible_rows) == 1338, f"Expected 1338 eligible rows, got {len(eligible_rows)}"

    out_jsonl = ROOT / "explore" / "n1b" / "results" / "n1b_dev_full.jsonl"
    out_summary = ROOT / "explore" / "n1b" / "results" / "n1b_dev_full_summary.json"
    out_jsonl.parent.mkdir(parents=True, exist_ok=True)

    by_cat_verdicts: Dict[str, Counter] = defaultdict(Counter)
    by_cat_unk: Dict[str, Counter] = defaultdict(Counter)
    by_cat_dims: Dict[str, List[int]] = defaultdict(list)
    by_cat_ms: Dict[str, List[float]] = defaultdict(list)
    tier_counts = Counter()
    tier_with_mff_counts = Counter()
    tier_syntactic_counts = Counter()
    tier4_unique_hashes = set()
    tier4_syn_unique_hashes = set()
    tier_by_cat: Dict[str, Counter] = defaultdict(Counter)
    tier_by_ds: Dict[str, Counter] = defaultdict(Counter)
    overall_verdicts = Counter()
    overall_unk = Counter()
    ff_checked = 0
    ff_proved = 0
    ff_disagreements = 0
    ff_ms_all: List[float] = []
    probe_checked = 0
    probe_failures = 0
    t1_false_n1_missed = 0
    a4x_proved_n1_missed = 0

    tasks = [(r, args.timeout_s, args.dim_cap) for r in eligible_rows]
    with out_jsonl.open("w", encoding="utf-8") as fout:
        with mp.Pool(processes=args.workers) as pool:
            for rec in pool.imap(_eval_eligible_row, tasks, chunksize=4):
                fout.write(json.dumps(rec, separators=(",", ":")) + "\n")
                cat = rec["category"]
                v = rec["n1_verdict"]
                overall_verdicts[v] += 1
                by_cat_verdicts[cat][v] += 1
                if v == "UNKNOWN":
                    overall_unk[str(rec["n1_reason"])] += 1
                    by_cat_unk[cat][str(rec["n1_reason"])] += 1
                if rec["n1_max_dim"] > 0:
                    by_cat_dims[cat].append(rec["n1_max_dim"])
                by_cat_ms[cat].append(rec["n1_ms"])
                tier_counts[rec["tier"]] += 1
                tier_with_mff_counts[rec["tier_with_minterm_ff"]] += 1
                tier_syntactic_counts[rec["tier_syntactic_t1"]] += 1
                if rec["tier"] == "tier4_only_N1":
                    tier4_unique_hashes.add(rec["expr_pair_hash"])
                if rec["tier_syntactic_t1"] == "tier4_only_N1":
                    tier4_syn_unique_hashes.add(rec["expr_pair_hash"])
                tier_by_cat[cat][rec["tier"]] += 1
                tier_by_ds[rec["dataset_id"]][rec["tier"]] += 1
                if cat == "1_pure_poly":
                    ff_checked += 1
                    if rec["ff_verdict"] == "PROVED_EQUAL":
                        ff_proved += 1
                    if rec["ff_disagree"]:
                        ff_disagreements += 1
                    if rec["ff_ms"] is not None:
                        ff_ms_all.append(rec["ff_ms"])
                if v == "PROVED_EQUAL":
                    probe_checked += 1
                    if not rec["probe_10k_ok"]:
                        probe_failures += 1
                if rec["tier1_expanded_poly_zero"] and v != "PROVED_EQUAL":
                    t1_false_n1_missed += 1
                if rec["dev_A4x_verdict"] == "PROVED_EQUAL" and v != "PROVED_EQUAL":
                    a4x_proved_n1_missed += 1

    elapsed_s = round(time.perf_counter() - t0, 2)
    head, dirty = _git_info()

    n_elig = len(eligible_rows)
    tier4_n = tier_counts["tier4_only_N1"]
    tier4_pct = round(100.0 * tier4_n / n_elig, 2)
    tier4_mff_n = tier_with_mff_counts["tier4_only_N1"]
    tier4_mff_pct = round(100.0 * tier4_mff_n / n_elig, 2)

    cat_table = {}
    for cat in ("1_pure_poly", "2_poly_plus_var_bitwise", "3_poly_plus_arith_bitwise"):
        vc = by_cat_verdicts[cat]
        cat_table[cat] = {
            "n_rows": sum(vc.values()),
            "proved_equal": vc.get("PROVED_EQUAL", 0),
            "refuted": vc.get("REFUTED", 0),
            "unknown": vc.get("UNKNOWN", 0),
            "unknown_reasons": dict(sorted(by_cat_unk[cat].items())),
            "dim_dist": _dist_int(by_cat_dims[cat]),
            "ms_dist": _dist_ms(by_cat_ms[cat]),
        }
    cat_table["4_mul_inside_bitwise"] = {
        "n_rows": cat_counts_all["4_mul_inside_bitwise"],
        "out_of_scope_count_only": True,
    }

    summary = {
        "stage": "N1b_2_1_to_2_4_dev_full",
        "git_head": head,
        "git_dirty": dirty,
        "elapsed_s": elapsed_s,
        "workers": args.workers,
        "timeout_s": args.timeout_s,
        "dim_cap": args.dim_cap,
        "dev_out_total": sum(cat_counts_all.values()),
        "eligible_total": n_elig,
        "excluded_S_tag_count": cat_counts_all["excluded_S_tag"],
        "overall_n1_verdicts": dict(sorted(overall_verdicts.items())),
        "overall_n1_unknown_reasons": dict(sorted(overall_unk.items())),
        "probe_10k_checked": probe_checked,
        "probe_10k_failures": probe_failures,
        "section_2_2_four_categories": cat_table,
        "section_2_3_four_tiers": {
            "tier1_expanded_poly_zero": tier_counts["tier1_expanded_poly_zero"],
            "tier2_falling_factorial": tier_counts["tier2_falling_factorial"],
            "tier3_A4x": tier_counts["tier3_A4x"],
            "tier4_only_N1": tier4_n,
            "tier4_unique_expr_pairs": len(tier4_unique_hashes),
            "unproved": tier_counts["unproved"],
            "tier4_pct_of_eligible": tier4_pct,
            "meets_10pct_threshold": tier4_pct >= 10.0,
            "diagnostic_syntactic_tier1_no_cat3_atom_min": {
                "tier1_syntactic_only": tier_syntactic_counts["tier1_syntactic_only"],
                "tier2_falling_factorial": tier_syntactic_counts["tier2_falling_factorial"],
                "tier3_A4x": tier_syntactic_counts["tier3_A4x"],
                "tier4_only_N1": tier_syntactic_counts["tier4_only_N1"],
                "tier4_unique_expr_pairs": len(tier4_syn_unique_hashes),
                "tier4_pct_of_eligible": round(100.0 * tier_syntactic_counts["tier4_only_N1"] / n_elig, 2),
                "meets_10pct_threshold": (100.0 * tier_syntactic_counts["tier4_only_N1"] / n_elig) >= 10.0,
            },
            "diagnostic_with_minterm_ff": {
                "tier1_expanded_poly_zero": tier_with_mff_counts["tier1_expanded_poly_zero"],
                "tier2_falling_factorial_incl_minterm": tier_with_mff_counts["tier2_falling_factorial_incl_minterm"],
                "tier3_A4x": tier_with_mff_counts["tier3_A4x"],
                "tier4_only_N1": tier4_mff_n,
                "unproved": tier_with_mff_counts["unproved"],
                "tier4_pct_of_eligible": tier4_mff_pct,
            },
            "by_category": {k: dict(sorted(v.items())) for k, v in sorted(tier_by_cat.items())},
            "by_dataset": {k: dict(sorted(v.items())) for k, v in sorted(tier_by_ds.items())},
            "a4x_proved_but_n1_missed": a4x_proved_n1_missed,
            "tier1_zero_but_n1_missed": t1_false_n1_missed,
        },
        "section_2_4_falling_factorial_crosscheck": {
            "self_test_small_width": ff_selftest,
            "pure_poly_rows_checked": ff_checked,
            "ff_proved_equal": ff_proved,
            "n1_proved_equal_on_pure_poly": by_cat_verdicts["1_pure_poly"].get("PROVED_EQUAL", 0),
            "disagreements": ff_disagreements,
            "ff_ms_dist": _dist_ms(ff_ms_all),
            "pass": ff_disagreements == 0 and ff_selftest["discrepancies"] == 0,
        },
        "jsonl_path": "explore/n1b/results/n1b_dev_full.jsonl",
        "jsonl_sha256": hashlib.sha256(out_jsonl.read_bytes()).hexdigest(),
    }
    out_summary.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(
        f"N1b DEV FULL DONE in {elapsed_s}s: eligible={n_elig}, N1_EQ={overall_verdicts['PROVED_EQUAL']}, "
        f"UNK={overall_verdicts['UNKNOWN']}, FF_disagree={ff_disagreements}, probe_fail={probe_failures}, "
        f"Tier1={tier_counts['tier1_expanded_poly_zero']}, Tier2={tier_counts['tier2_falling_factorial']}, "
        f"Tier3={tier_counts['tier3_A4x']}, Tier4={tier4_n} ({tier4_pct}%)"
    )
    return 1 if (ff_disagreements > 0 or probe_failures > 0) else 0


if __name__ == "__main__":
    raise SystemExit(main())
