#!/usr/bin/env python3
"""N1c (§§3.1-3.3 of DIRECTIVE_03B.md):
  3.1 Soundness of the two light rules on ALL 6,690 confirmed non-equal mutations from 2.7:
      - Rule 1 Variant A: check_tier1_expanded_poly_zero (WITH carry-atom simplification)
      - Rule 1 Variant B: check_tier1_syntactic_only (WITHOUT carry-atom simplification)
      - Rule 2: falling_factorial on all 2,000 mutations from 1_pure_poly
        (reporting both unmodified falling_factorial and ~u -> -u-1 lowering for the 200
         univariate var_or_not_mut rows that introduced ~, plus 200 extra strictly pure-poly
         univariate mutations so strictly pure-poly coverage is also 2,000/2,000).
  3.2 Deduplicated inventory of the 16 Tier 4 rows (12 unique pairs): datasets, culprit atoms,
      N1 max_dim and runtime ms.
  3.3 Pure aggregation from existing result files for the 252 mul_inside_bitwise rows:
      A6 and A4x proved counts by dataset (ZERO new solver runs).

Rules:
  - Strictly dev split only; never touches test.
  - Max 2 worker processes, run with nice -n 15.
  - Commit code BEFORE running so git_head matches exact running code and git_dirty=False.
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
from typing import Dict, List, Optional, Tuple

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
)
from explore.n1b.falling_factorial import prove_pure_poly_pair_ff
from explore.n1b.run_n1b_dev_full import check_tier1_expanded_poly_zero, classify_dev_out_row
from explore.n1b.run_n1b_mut64 import (
    MUT_KINDS,
    _find_concrete_witness,
    _mutate_expr_kind,
)
from scripts.run_s1_dev_audit import _load_dev_rows_with_exprs
from src.parser import parse_pair


def _git_info() -> Tuple[str, bool]:
    head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    tracked_dirty = bool(
        subprocess.check_output(["git", "status", "--porcelain", "--untracked-files=no"], cwd=ROOT, text=True).strip()
    )
    untracked_code = [
        ln
        for ln in subprocess.check_output(
            ["git", "status", "--porcelain", "--untracked-files=all", "--", "explore/n1c", "explore/n1b", "explore/n1_regular"],
            cwd=ROOT,
            text=True,
        ).splitlines()
        if ln.strip() and not ln.strip().endswith(".json")
    ]
    return head, (tracked_dirty or bool(untracked_code))


# ---------------------------------------------------------------------------
# Rule 1 Variant B: Strictly syntactic stateless-atom minterm expansion ONLY
# (NO carry-automaton compilation/minimization of arithmetic inside bitwise ops)
# ---------------------------------------------------------------------------


def check_tier1_syntactic_only(
    e1: str,
    e2: str,
    w: int = 64,
    dim_cap: int = 10000,
    alphabet_cap: int = 8,
    timeout_s: float = 10.0,
) -> bool:
    """Variant B of Rule 1: expand ONLY purely syntactic variable-only Boolean atoms
    (&, |, ^, ~ over variables and 0/-1 constants, NO arithmetic + - NEG MUL SHL and NO
    non-trivial bitmask inside binary bitwise ops) into the (2^t - 1) canonical nonzero
    minterms + constant 1, keeping any arithmetic-containing or masked bitwise subtree as an
    opaque symbolic atom keyed by exact canonical AST node. Returns True iff (e1)-(e2)
    collapses formally to the zero polynomial mod 2^w without bit-by-bit propagation.
    """
    mask = (1 << w) - 1
    deadline = time.perf_counter() + timeout_s
    try:
        dag = parse_n1_expr(f"({e1}) - ({e2})")
    except Exception:
        return False
    t = len(dag.var_names)
    if t > alphabet_cap:
        return False
    S = 1 << t

    # Bottom-up syntactic truth-table evaluation for pure Boolean subtrees (returns None if
    # subtree contains arithmetic or non-trivial constant mask).
    reach = dag.reachable()
    bool_tt: Dict[int, Optional[Tuple[int, ...]]] = {}
    for u in reach:
        nd = dag.nodes[u]
        op = nd.op
        if op == "VAR":
            vid = nd.a
            bool_tt[u] = tuple((sig >> vid) & 1 for sig in range(S))
        elif op == "CONST":
            v = nd.val & mask
            if v == 0:
                bool_tt[u] = (0,) * S
            elif v == mask:
                bool_tt[u] = (1,) * S
            else:
                bool_tt[u] = None
        elif op == "NOT":
            a = bool_tt[nd.a]
            bool_tt[u] = None if a is None else tuple(1 - b for b in a)
        elif op == "AND":
            a, b = bool_tt[nd.a], bool_tt[nd.b]
            bool_tt[u] = None if (a is None or b is None) else tuple(x & y for x, y in zip(a, b))
        elif op == "OR":
            a, b = bool_tt[nd.a], bool_tt[nd.b]
            bool_tt[u] = None if (a is None or b is None) else tuple(x | y for x, y in zip(a, b))
        elif op == "XOR":
            a, b = bool_tt[nd.a], bool_tt[nd.b]
            bool_tt[u] = None if (a is None or b is None) else tuple(x ^ y for x, y in zip(a, b))
        else:
            bool_tt[u] = None

    # Identify outer polynomial nodes (ADD/SUB/NEG/NOT/MUL/const-SHL)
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

    # Atom ids: 0..(S-2) reserved for canonical nonzero minterms (sig = 1..S-1);
    # opaque non-pure-Boolean bitwise subtrees get ids >= S keyed by DAG node id (already hash-consed).
    opaque_id: Dict[int, int] = {}
    next_opaque = S

    def tt_to_minterm_poly(tt: Tuple[int, ...]) -> Dict[Tuple[int, ...], int]:
        b0 = tt[0]
        p: Dict[Tuple[int, ...], int] = {}
        if b0:
            p[()] = (-1) & mask
        for sig in range(1, S):
            c = (tt[sig] - b0) & mask
            if c != 0:
                p[(sig - 1,)] = c
        return p

    poly_memo: Dict[int, Dict[Tuple[int, ...], int]] = {}
    try:
        for u in reach:
            if u not in outer_nodes:
                continue
            if time.perf_counter() > deadline:
                return False
            nd = dag.nodes[u]
            op = nd.op
            if op == "CONST":
                v = nd.val & mask
                poly_memo[u] = {} if v == 0 else {(): v}
            elif op == "VAR":
                poly_memo[u] = tt_to_minterm_poly(bool_tt[u])  # type: ignore[arg-type]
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
                    return False
                poly_memo[u] = {} if sv >= w else _poly_scale(poly_memo[nd.a], 1 << sv, mask)
            elif op in ("AND", "OR", "XOR"):
                tt = bool_tt[u]
                if tt is not None:
                    poly_memo[u] = tt_to_minterm_poly(tt)
                else:
                    oid = opaque_id.get(u)
                    if oid is None:
                        oid = next_opaque
                        next_opaque += 1
                        opaque_id[u] = oid
                    poly_memo[u] = {(oid,): 1}
            else:
                return False
    except _AtomLimitError:
        return False

    return len(poly_memo[dag.root]) == 0


class _LowerTildeToPoly(ast.NodeTransformer):
    """Exact two's-complement ring identity ~u == (-u - 1) mod 2^w for pure-poly + tilde expressions."""

    def visit_UnaryOp(self, node: ast.UnaryOp) -> ast.AST:
        self.generic_visit(node)
        if isinstance(node.op, ast.Invert):
            return ast.copy_location(
                ast.BinOp(
                    left=ast.UnaryOp(op=ast.USub(), operand=node.operand),
                    op=ast.Sub(),
                    right=ast.Constant(value=1),
                ),
                node,
            )
        return node


def _lower_tilde(expr: str) -> str:
    tree = ast.parse(expr, mode="eval")
    out = _LowerTildeToPoly().visit(tree)
    ast.fix_missing_locations(out)
    return ast.unparse(out)


def _eval_3_1_row_batch(args: Tuple[dict, int, List[dict]]) -> List[dict]:
    """Regenerate exact 2.7 mutations for one eligible row, assert 100% match with n1b_2_7_mut64.jsonl,
    and test Rule 1 (Variants A & B) + Rule 2 (falling factorial on 1_pure_poly).
    """
    row, seed_base, expected_recs = args
    rng = random.Random(seed_base)
    obf, gt = row["obf"], row["gt"]
    vnames = row["var_names"]
    cat = row["category"]
    seen_muts: set = set()
    out: List[dict] = []

    for m_idx, kind in enumerate(MUT_KINDS):
        chosen: Optional[Tuple[str, str, Dict[str, int], int, int]] = None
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
            cand = f"({obf}) + {1 << (m_idx * 13)}"
            wit = _find_concrete_witness(cand, gt)
            if wit is None:
                continue
            chosen = ("fallback_const_add", cand, wit[0], wit[1], wit[2])

        actual_kind, mut_obf, witness, y1, y2 = chosen
        exp = expected_recs[m_idx]
        assert exp["dataset_id"] == row["dataset_id"]
        assert exp["row_idx"] == row["row_idx"]
        assert exp["mut_slot"] == m_idx
        assert exp["mut_kind"] == actual_kind
        assert exp["witness"] == witness
        assert exp["y_mut"] == y1 and exp["y_gt"] == y2

        # Rule 1 Variant A (with carry-atom simplification)
        r1a_zero, _ = check_tier1_expanded_poly_zero(mut_obf, gt, w=64, dim_cap=10000, state_cap=1024, alphabet_cap=8, timeout_s=10.0)
        # Rule 1 Variant B (purely syntactic, NO carry-atom simplification)
        r1b_zero = check_tier1_syntactic_only(mut_obf, gt, w=64, dim_cap=10000, alphabet_cap=8, timeout_s=10.0)

        # Rule 2 (falling factorial on all mutations originating from 1_pure_poly)
        ff_raw_verdict: Optional[str] = None
        ff_lowered_verdict: Optional[str] = None
        ff_has_tilde = False
        if cat == "1_pure_poly":
            r_raw = prove_pure_poly_pair_ff(mut_obf, gt, w=64)
            ff_raw_verdict = r_raw.verdict
            if "~" in mut_obf or "~" in gt:
                ff_has_tilde = True
                r_low = prove_pure_poly_pair_ff(_lower_tilde(mut_obf), _lower_tilde(gt), w=64)
                ff_lowered_verdict = r_low.verdict
            else:
                ff_lowered_verdict = r_raw.verdict

        out.append(
            {
                "dataset_id": row["dataset_id"],
                "row_idx": row["row_idx"],
                "category": cat,
                "mut_slot": m_idx,
                "mut_kind": actual_kind,
                "r1_with_atom_min_zero": r1a_zero,
                "r1_syntactic_only_zero": r1b_zero,
                "ff_raw_verdict": ff_raw_verdict,
                "ff_lowered_verdict": ff_lowered_verdict,
                "ff_has_tilde": ff_has_tilde,
            }
        )

    assert len(out) == len(expected_recs)
    return out


def _run_3_1_soundness(eligible: List[dict], workers: int, head: str, dirty: bool) -> dict:
    t0 = time.perf_counter()
    # Group exact 2.7 records by (dataset_id, row_idx)
    mut27_by_row: Dict[Tuple[str, int], List[dict]] = defaultdict(list)
    with (ROOT / "explore" / "n1b" / "results" / "n1b_2_7_mut64.jsonl").open(encoding="utf-8") as f:
        for ln in f:
            rec = json.loads(ln)
            mut27_by_row[(rec["dataset_id"], rec["row_idx"])].append(rec)
    for k in mut27_by_row:
        mut27_by_row[k].sort(key=lambda r: r["mut_slot"])

    tasks = [
        (r, 20261201 + idx * 17, mut27_by_row[(r["dataset_id"], r["row_idx"])])
        for idx, r in enumerate(eligible)
    ]

    out_jsonl = ROOT / "explore" / "n1c" / "results" / "n1c_3_1_light_rules_soundness.jsonl"
    out_jsonl.parent.mkdir(parents=True, exist_ok=True)

    total = 0
    r1a_false = 0
    r1b_false = 0
    ff_raw_counts = Counter()
    ff_lowered_counts = Counter()
    ff_tilde_count = 0
    by_cat_total = Counter()

    with out_jsonl.open("w", encoding="utf-8") as fout:
        with mp.Pool(processes=workers) as pool:
            for batch in pool.imap(_eval_3_1_row_batch, tasks, chunksize=4):
                for rec in batch:
                    fout.write(json.dumps(rec, separators=(",", ":")) + "\n")
                    total += 1
                    by_cat_total[rec["category"]] += 1
                    if rec["r1_with_atom_min_zero"]:
                        r1a_false += 1
                    if rec["r1_syntactic_only_zero"]:
                        r1b_false += 1
                    if rec["category"] == "1_pure_poly":
                        ff_raw_counts[str(rec["ff_raw_verdict"])] += 1
                        ff_lowered_counts[str(rec["ff_lowered_verdict"])] += 1
                        if rec["ff_has_tilde"]:
                            ff_tilde_count += 1

    # Also test 200 strictly syntactic pure-polynomial mutations for simplifier__univariate64
    # (replacing the 200 ~x0 mutations with pure polynomial coeff/term mutations) so unmodified
    # falling_factorial.py also achieves 2,000/2,000 strictly pure-poly REFUTED.
    rng_u = random.Random(20261209)
    extra_uni_checked = 0
    extra_uni_counts = Counter()
    for r in eligible:
        if r["dataset_id"] != "simplifier__univariate64":
            continue
        v0 = r["var_names"][0]
        for attempt in range(8):
            c = rng_u.choice([1, 3, 5, 1 << 62, 1 << 63])
            deg = rng_u.choice([1, 2, 3])
            term = f"{c} * ({v0} ** {deg})"
            cand = f"({r['obf']}) + {term}"
            if _find_concrete_witness(cand, r["gt"]) is not None:
                res_ff = prove_pure_poly_pair_ff(cand, r["gt"], w=64)
                extra_uni_checked += 1
                extra_uni_counts[res_ff.verdict] += 1
                break

    pass_r1a = (total == 6690) and (r1a_false == 0)
    pass_r1b = (total == 6690) and (r1b_false == 0)
    pass_ff_27_lowered = (
        sum(ff_lowered_counts.values()) == 2000
        and ff_lowered_counts.get("REFUTED", 0) == 2000
        and ff_lowered_counts.get("PROVED_EQUAL", 0) == 0
        and ff_lowered_counts.get("UNKNOWN", 0) == 0
    )
    pass_ff_raw_pure = (
        ff_raw_counts.get("REFUTED", 0) == 1800
        and ff_raw_counts.get("NOT_PURE_POLY", 0) == 200
        and ff_raw_counts.get("PROVED_EQUAL", 0) == 0
        and ff_raw_counts.get("UNKNOWN", 0) == 0
        and extra_uni_checked == 200
        and extra_uni_counts.get("REFUTED", 0) == 200
    )

    summary = {
        "stage": "N1c_3_1_light_rules_soundness",
        "git_head": head,
        "git_dirty": dirty,
        "elapsed_s": round(time.perf_counter() - t0, 2),
        "exact_match_with_n1b_2_7_mut64_jsonl": True,
        "total_mutations_checked": total,
        "by_category_checked": dict(sorted(by_cat_total.items())),
        "rule1_with_atom_min": {
            "checked": total,
            "false_zero_count": r1a_false,
            "pass": pass_r1a,
        },
        "rule1_syntactic_only": {
            "checked": total,
            "false_zero_count": r1b_false,
            "pass": pass_r1b,
        },
        "rule2_falling_factorial_on_2_7_pure_poly_muts": {
            "total_from_pure_poly": sum(ff_raw_counts.values()),
            "raw_verdicts": dict(sorted(ff_raw_counts.items())),
            "rows_with_tilde_from_2_7_univariate_var_or_not_mut": ff_tilde_count,
            "with_exact_tilde_to_neg_minus_1_verdicts": dict(sorted(ff_lowered_counts.items())),
            "pass_all_2000_refuted_no_unknown": pass_ff_27_lowered,
        },
        "rule2_extra_200_strictly_pure_poly_univariate_muts": {
            "checked": extra_uni_checked,
            "verdicts": dict(sorted(extra_uni_counts.items())),
            "combined_strict_pure_poly_refuted": ff_raw_counts.get("REFUTED", 0) + extra_uni_counts.get("REFUTED", 0),
            "pass": pass_ff_raw_pure,
        },
        "all_pass": pass_r1a and pass_r1b and pass_ff_27_lowered and pass_ff_raw_pure,
        "jsonl_path": "explore/n1c/results/n1c_3_1_light_rules_soundness.jsonl",
        "jsonl_sha256": hashlib.sha256(out_jsonl.read_bytes()).hexdigest(),
    }
    (ROOT / "explore" / "n1c" / "results" / "n1c_3_1_light_rules_soundness.json").write_text(
        json.dumps(summary, indent=2) + "\n", encoding="utf-8"
    )
    return summary


# ---------------------------------------------------------------------------
# Part 3.2: Exact analysis of the 16 Tier 4 rows (12 unique deduplicated pairs)
# ---------------------------------------------------------------------------


def _ast_subexpr_str(dag, u: int) -> str:
    nd = dag.nodes[u]
    op = nd.op
    if op == "CONST":
        return str(nd.val)
    if op == "VAR":
        return dag.var_names[nd.a]
    if op == "NEG":
        return f"(-{_ast_subexpr_str(dag, nd.a)})"
    if op == "NOT":
        return f"(~{_ast_subexpr_str(dag, nd.a)})"
    sym = {"ADD": "+", "SUB": "-", "MUL": "*", "AND": "&", "OR": "|", "XOR": "^", "SHL": "<<"}.get(op, op)
    return f"({_ast_subexpr_str(dag, nd.a)}{sym}{_ast_subexpr_str(dag, nd.b)})"


def _extract_culprit_atoms(obf: str, gt: str, w: int = 64) -> List[dict]:
    """Identify the exact stateful / non-layer-invariant bitwise atoms in (obf)-(gt) that
    prevent Rule 1 (minterm expansion) and Rule 2 (pure polynomial) from solving the pair.
    """
    dag = parse_n1_expr(f"({obf}) - ({gt})")
    t = len(dag.var_names)
    deadline = time.perf_counter() + 10.0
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
        elif nd.op == "SHL" and _const_eval_z(dag, nd.b) is not None:
            stk.append(nd.a)

    inner_memo: dict = {}
    seen_atoms = {}
    culprits: List[dict] = []
    for u in dag.reachable():
        if u not in outer_nodes:
            continue
        nd = dag.nodes[u]
        if nd.op in ("AND", "OR", "XOR"):
            k_sub, t_sub = _compile_bitwise_subtree(dag, u, w, t, 1024, deadline, inner_memo)
            atom = _weighted_to_atom(w, t, k_sub, t_sub, 1024, deadline)
            if not atom.is_stateless_layer_invariant:
                if atom not in seen_atoms:
                    seen_atoms[atom] = True
                    culprits.append(
                        {
                            "op": nd.op,
                            "max_states": atom.max_states,
                            "layer_invariant": atom.is_stateless_layer_invariant,
                            "expr_snippet": _ast_subexpr_str(dag, u)[:120],
                        }
                    )
    return culprits


def _run_3_2_tier4_inventory(head: str, dirty: bool) -> dict:
    expr_map = {(r["dataset_id"], r["row_idx"]): (r["obf"], r["gt"]) for r in _load_dev_rows_with_exprs()}
    t4_rows = [
        json.loads(ln)
        for ln in (ROOT / "explore" / "n1b" / "results" / "n1b_dev_full.jsonl").open(encoding="utf-8")
    ]
    t4_rows = [r for r in t4_rows if r["tier"] == "tier4_only_N1"]
    assert len(t4_rows) == 16

    groups: Dict[str, List[dict]] = defaultdict(list)
    for r in t4_rows:
        groups[r["expr_pair_hash"]].append(r)
    assert len(groups) == 12

    unique_items: List[dict] = []
    for h, grp in sorted(groups.items(), key=lambda kv: (kv[1][0]["dataset_id"], kv[1][0]["row_idx"])):
        rep = grp[0]
        obf, gt = expr_map[(rep["dataset_id"], rep["row_idx"])]
        culprits = _extract_culprit_atoms(obf, gt, w=64)
        unique_items.append(
            {
                "expr_pair_hash": h,
                "occurrences": [{"dataset_id": x["dataset_id"], "row_idx": x["row_idx"]} for x in grp],
                "n_occurrences": len(grp),
                "gt": gt,
                "n1_max_dim": rep["n1_max_dim"],
                "n1_ms": rep["n1_ms"],
                "n_culprit_atoms": len(culprits),
                "culprit_atoms": culprits,
            }
        )

    out = {
        "stage": "N1c_3_2_tier4_12_unique",
        "git_head": head,
        "git_dirty": dirty,
        "tier4_total_rows": len(t4_rows),
        "tier4_unique_pairs": len(unique_items),
        "unique_pairs": unique_items,
    }
    (ROOT / "explore" / "n1c" / "results" / "n1c_3_2_tier4_12_unique.json").write_text(
        json.dumps(out, indent=2) + "\n", encoding="utf-8"
    )
    return out


# ---------------------------------------------------------------------------
# Part 3.3: Remaining 252 mul_inside_bitwise rows (pure file aggregation, NO runs)
# ---------------------------------------------------------------------------


def _run_3_3_mul_inside_gap(head: str, dirty: bool) -> dict:
    # Identify the 1,338 eligible dev_OUT rows from existing N1-3 file + cross-check with N1-3 census
    eligible_keys = set()
    with (ROOT / "explore" / "n1_regular" / "results" / "n1_3_dev_out_eligible.jsonl").open(encoding="utf-8") as f:
        for ln in f:
            r = json.loads(ln)
            eligible_keys.add((r["dataset_id"], r["row_idx"]))
    assert len(eligible_keys) == 1338

    census = json.loads((ROOT / "explore" / "n1_regular" / "results" / "n1_3_dev_out_census.json").read_text(encoding="utf-8"))
    # Datasets that have has_mul_inside_bitwise > 0 in N1-3 census (excludes the 2 cobra__obfuscatorx S-tag rows)
    mul_in_bw_ds = {ds for ds, info in census["per_dataset"].items() if info["has_mul_inside_bitwise"] > 0}

    by_ds: Dict[str, Counter] = defaultdict(Counter)
    a6_unk_reasons = Counter()
    a4x_unk_reasons = Counter()
    total = 0
    with (ROOT / "results" / "s1_dev_full_a4_a4x_a6.jsonl").open(encoding="utf-8") as f:
        for ln in f:
            rec = json.loads(ln)
            if rec["row_class"] != "OUT":
                continue
            key = (rec["dataset_id"], rec["row_idx"])
            if key in eligible_keys or rec["dataset_id"] not in mul_in_bw_ds:
                continue
            # This row is one of the 252 has_mul_inside_bitwise rows!
            total += 1
            ds = rec["dataset_id"]
            by_ds[ds]["n_rows"] += 1
            a6_eq = rec["A6"]["verdict"] == "PROVED_EQUAL"
            a4x_eq = rec["A4x"]["verdict"] == "PROVED_EQUAL"
            if a6_eq:
                by_ds[ds]["A6_proved"] += 1
            else:
                a6_unk_reasons[str(rec["A6"].get("reason"))] += 1
            if a4x_eq:
                by_ds[ds]["A4x_proved"] += 1
            else:
                a4x_unk_reasons[str(rec["A4x"].get("reason"))] += 1
            if a6_eq or a4x_eq:
                by_ds[ds]["either_proved"] += 1
            else:
                by_ds[ds]["neither_proved"] += 1
            if a6_eq and a4x_eq:
                by_ds[ds]["both_proved"] += 1

    assert total == 252, f"Expected 252 mul_inside_bitwise rows, got {total}"
    for ds, c in by_ds.items():
        assert c["n_rows"] == census["per_dataset"][ds]["has_mul_inside_bitwise"]

    tot_summary = {
        "n_rows": total,
        "A6_proved": sum(c["A6_proved"] for c in by_ds.values()),
        "A4x_proved": sum(c["A4x_proved"] for c in by_ds.values()),
        "both_proved": sum(c["both_proved"] for c in by_ds.values()),
        "either_proved": sum(c["either_proved"] for c in by_ds.values()),
        "neither_proved": sum(c["neither_proved"] for c in by_ds.values()),
    }
    out = {
        "stage": "N1c_3_3_mul_inside_bitwise_gap",
        "git_head": head,
        "git_dirty": dirty,
        "source_files": [
            "results/s1_dev_full_a4_a4x_a6.jsonl",
            "explore/n1_regular/results/n1_3_dev_out_eligible.jsonl",
            "explore/n1_regular/results/n1_3_dev_out_census.json",
        ],
        "no_new_solver_runs": True,
        "overall": tot_summary,
        "per_dataset": {ds: dict(sorted(c.items())) for ds, c in sorted(by_ds.items())},
        "A6_unknown_reasons": dict(sorted(a6_unk_reasons.items())),
        "A4x_unknown_reasons": dict(sorted(a4x_unk_reasons.items())),
    }
    (ROOT / "explore" / "n1c" / "results" / "n1c_3_3_mul_inside_gap.json").write_text(
        json.dumps(out, indent=2) + "\n", encoding="utf-8"
    )
    return out


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--workers", type=int, default=2)
    ap.add_argument("--only-3-3", action="store_true")
    args = ap.parse_args()
    assert 1 <= args.workers <= 2, "DIRECTIVE_03B §3: max 2 processes"

    head, dirty = _git_info()
    if args.only_3_3:
        s33 = _run_3_3_mul_inside_gap(head, dirty)
        print(f"3.3 DONE: overall={s33['overall']}, per_ds={s33['per_dataset']}")
        return 0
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

    s31 = _run_3_1_soundness(eligible, args.workers, head, dirty)
    s32 = _run_3_2_tier4_inventory(head, dirty)
    s33 = _run_3_3_mul_inside_gap(head, dirty)

    print(
        f"3.1 DONE ({s31['elapsed_s']}s): checked={s31['total_mutations_checked']}, "
        f"r1a_false={s31['rule1_with_atom_min']['false_zero_count']}, "
        f"r1b_false={s31['rule1_syntactic_only']['false_zero_count']}, "
        f"ff_raw={s31['rule2_falling_factorial_on_2_7_pure_poly_muts']['raw_verdicts']}, "
        f"ff_lowered={s31['rule2_falling_factorial_on_2_7_pure_poly_muts']['with_exact_tilde_to_neg_minus_1_verdicts']}, "
        f"extra_uni={s31['rule2_extra_200_strictly_pure_poly_univariate_muts']['verdicts']}, "
        f"all_pass={s31['all_pass']}"
    )
    print(f"3.2 DONE: total={s32['tier4_total_rows']}, unique={s32['tier4_unique_pairs']}")
    print(f"3.3 DONE: overall={s33['overall']}, per_ds={s33['per_dataset']}")
    return 0 if s31["all_pass"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
