#!/usr/bin/env python3
"""Gate S1(g): 64-bit mutated non-equivalent pairs soundness & completeness check (DIRECTIVE_02 Sec. 2).

1. Stratified sample from dev: 5,000 IN + 1,000 OUT (fixed seed).
2. Randomly apply 1 of 4 mutations to obf:
   - const_pm1: add/sub 1 on a constant
   - op_swap: AND<->OR, XOR<->OR, or ADD<->SUB
   - var_swap: replace one variable occurrence with another variable
   - drop_top_term: drop one term from top-level ADD/SUB sum
3. Confirm non-equivalence against gt via eval_ref on <= 1,000 64-bit random + structured probes.
4. Run A6 and A5 (10s timeout) on all confirmed non-equivalent pairs; also run A0_default and
   A7b_msb_fix on a seeded 500-pair subset to verify opponent wrappers.
5. Pass iff 0 false PROVED_EQUAL across all arms and 0 unverified counterexamples.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import multiprocessing as mp
import random
import sys
import time
from collections import Counter, defaultdict
from pathlib import Path
from typing import Dict, List, Optional, Tuple

import numpy as np

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))

from scripts.run_s1_dev_audit import _load_dev_rows_with_exprs, _pct
from src.automata import make_arm_config, prove_equiv
from src.bdd_prover import BDDConfig, prove_bdd
from src.eval_ref import eval_dag_batch64, eval_dag_scalar, make_structured_and_random_probes64
from src.ir import BINARY_OPS, UNARY_OPS, ExprDAG, classify_pair, compute_tags
from src.parser import parse_pair
from src.smt import prove_bitwuzla

_PROBE_CACHE: Dict[int, np.ndarray] = {}


def _get_probes_1k(nv: int) -> np.ndarray:
    k = max(nv, 1)
    arr = _PROBE_CACHE.get(k)
    if arr is None:
        raw = make_structured_and_random_probes64(k, n_random=950, seed=20261202 + k)
        # Strictly <= 1,000 probes per DIRECTIVE_02 Sec. 2(3)
        arr = raw[:1000] if raw.shape[0] > 1000 else raw
        _PROBE_CACHE[k] = arr
    return arr


def _rebuild_with_override(
    src: ExprDAG,
    node_override: Optional[Tuple[int, str, Optional[int]]] = None,
    edge_override: Optional[Tuple[int, str, int]] = None,
    new_root: Optional[int] = None,
) -> ExprDAG:
    """Rebuild ExprDAG with either a single node op/const edit, a single edge child swap, or root override."""
    dst = ExprDAG(src.var_names)
    o2n: Dict[int, int] = {}
    reach = src.reachable_nodes()
    for u in reach:
        nd = src.nodes[u]
        op = nd.op
        val = nd.val
        if node_override is not None and u == node_override[0]:
            op = node_override[1]
            if node_override[2] is not None:
                val = node_override[2]
        if op == "VAR":
            o2n[u] = dst.var(nd.lhs)
        elif op == "CONST":
            o2n[u] = dst.const(val)
        elif op in UNARY_OPS:
            lhs_child = o2n[nd.lhs]
            if edge_override is not None and edge_override[0] == u and edge_override[1] == "lhs":
                lhs_child = dst.var(edge_override[2])
            o2n[u] = dst.unary(op, lhs_child)
        elif op in BINARY_OPS:
            lhs_child = o2n[nd.lhs]
            rhs_child = o2n[nd.rhs]
            if edge_override is not None and edge_override[0] == u:
                if edge_override[1] == "lhs":
                    lhs_child = dst.var(edge_override[2])
                elif edge_override[1] == "rhs":
                    rhs_child = dst.var(edge_override[2])
            o2n[u] = dst.binary(op, lhs_child, rhs_child)
        else:
            raise ValueError(f"Unsupported op {op}")
    dst.root = o2n[src.root if new_root is None else new_root]
    return dst


def _collect_top_sum_terms(dag: ExprDAG) -> List[Tuple[int, int]]:
    """Collect (sign, node_id) terms in top-level ADD/SUB tree."""
    terms: List[Tuple[int, int]] = []
    stack: List[Tuple[int, int]] = [(1, dag.root)]
    while stack:
        sgn, u = stack.pop()
        nd = dag.nodes[u]
        if nd.op == "ADD":
            stack.append((sgn, nd.rhs))
            stack.append((sgn, nd.lhs))
        elif nd.op == "SUB":
            stack.append((-sgn, nd.rhs))
            stack.append((sgn, nd.lhs))
        else:
            terms.append((sgn, u))
    return terms


def _build_sum_without(src: ExprDAG, terms: List[Tuple[int, int]], drop_idx: int) -> ExprDAG:
    kept = [t for i, t in enumerate(terms) if i != drop_idx]
    dst = ExprDAG(src.var_names)
    o2n: Dict[int, int] = {}
    for u in src.reachable_nodes():
        nd = src.nodes[u]
        if nd.op == "VAR":
            o2n[u] = dst.var(nd.lhs)
        elif nd.op == "CONST":
            o2n[u] = dst.const(nd.val)
        elif nd.op in UNARY_OPS:
            o2n[u] = dst.unary(nd.op, o2n[nd.lhs])
        else:
            o2n[u] = dst.binary(nd.op, o2n[nd.lhs], o2n[nd.rhs])
    acc: Optional[int] = None
    for sgn, u in kept:
        node = o2n[u]
        if acc is None:
            acc = node if sgn == 1 else dst.unary("NEG", node)
        else:
            acc = dst.binary("ADD" if sgn == 1 else "SUB", acc, node)
    assert acc is not None
    dst.root = acc
    return dst


def mutate_dag(dag: ExprDAG, rng: random.Random) -> Tuple[ExprDAG, str]:
    """Apply one random mutation per DIRECTIVE_02 Sec. 2(2)."""
    reach = dag.reachable_nodes()
    const_nodes = [u for u in reach if dag.nodes[u].op == "CONST"]
    swappable_ops = [u for u in reach if dag.nodes[u].op in ("AND", "OR", "XOR", "ADD", "SUB")]
    active_vars = dag.active_var_indices()
    var_edges: List[Tuple[int, str, int]] = []
    if len(active_vars) >= 2:
        for u in reach:
            nd = dag.nodes[u]
            if nd.op in UNARY_OPS and dag.nodes[nd.lhs].op == "VAR":
                var_edges.append((u, "lhs", dag.nodes[nd.lhs].lhs))
            elif nd.op in BINARY_OPS:
                if dag.nodes[nd.lhs].op == "VAR":
                    var_edges.append((u, "lhs", dag.nodes[nd.lhs].lhs))
                if dag.nodes[nd.rhs].op == "VAR":
                    var_edges.append((u, "rhs", dag.nodes[nd.rhs].lhs))
    top_terms = _collect_top_sum_terms(dag)

    choices: List[str] = []
    if const_nodes:
        choices.append("const_pm1")
    if swappable_ops:
        choices.append("op_swap")
    if var_edges:
        choices.append("var_swap")
    if len(top_terms) >= 2:
        choices.append("drop_top_term")

    if not choices:
        # Degenerate single-var expression: add 1
        dst = ExprDAG(dag.var_names)
        o2n = {}
        for u in reach:
            nd = dag.nodes[u]
            if nd.op == "VAR":
                o2n[u] = dst.var(nd.lhs)
            elif nd.op == "CONST":
                o2n[u] = dst.const(nd.val)
            elif nd.op in UNARY_OPS:
                o2n[u] = dst.unary(nd.op, o2n[nd.lhs])
            else:
                o2n[u] = dst.binary(nd.op, o2n[nd.lhs], o2n[nd.rhs])
        dst.root = dst.binary("ADD", o2n[dag.root], dst.const(1))
        return dst, "const_pm1"

    kind = rng.choice(choices)
    mask64 = (1 << 64) - 1
    if kind == "const_pm1":
        u = rng.choice(const_nodes)
        delta = rng.choice([-1, 1])
        new_val = (dag.nodes[u].val + delta) & mask64
        return _rebuild_with_override(dag, node_override=(u, "CONST", new_val)), kind
    if kind == "op_swap":
        u = rng.choice(swappable_ops)
        op = dag.nodes[u].op
        if op == "AND":
            new_op = "OR"
        elif op == "XOR":
            new_op = "OR"
        elif op == "OR":
            new_op = rng.choice(["AND", "XOR"])
        elif op == "ADD":
            new_op = "SUB"
        else:
            new_op = "ADD"
        return _rebuild_with_override(dag, node_override=(u, new_op, None)), kind
    if kind == "var_swap":
        u, side, old_v = rng.choice(var_edges)
        other_vars = [v for v in active_vars if v != old_v]
        new_v = rng.choice(other_vars)
        return _rebuild_with_override(dag, edge_override=(u, side, new_v)), kind
    # drop_top_term
    drop_idx = rng.randrange(len(top_terms))
    return _build_sum_without(dag, top_terms, drop_idx), kind


def _sample_stratified(pool: List[dict], k: int, rng: random.Random) -> List[dict]:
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


def _eval_mut_row(args: Tuple[dict, int, float, bool]) -> dict:
    row, row_seed, timeout_s, run_opponents = args
    rng = random.Random(row_seed)
    t_p0 = time.perf_counter()
    d_obf, d_gt, names = parse_pair(row["obf"], row["gt"])
    parse_ms = (time.perf_counter() - t_p0) * 1000.0

    # Apply one mutation; check <= 1,000 probes for confirmed non-equivalence
    d_mut, mut_kind = mutate_dag(d_obf, rng)
    probes = _get_probes_1k(len(names))
    v_mut = eval_dag_batch64(d_mut, probes)
    v_gt = eval_dag_batch64(d_gt, probes)
    diff_mask = v_mut != v_gt
    if not bool(np.any(diff_mask)):
        return {
            "dataset_id": row["dataset_id"],
            "row_idx": row["row_idx"],
            "orig_class": row["row_class"],
            "mutation": mut_kind,
            "confirmed_noneq": False,
        }

    mut_cls, mut_out_reasons = classify_pair(d_mut, d_gt)
    mut_tags = compute_tags(d_mut, d_gt, w=64)

    rec: dict = {
        "dataset_id": row["dataset_id"],
        "row_idx": row["row_idx"],
        "orig_class": row["row_class"],
        "mut_class": mut_cls,
        "mut_out_reasons": mut_out_reasons,
        "tags": mut_tags,
        "mutation": mut_kind,
        "confirmed_noneq": True,
        "n_vars": len(names),
        "arms": {},
    }

    def verify_cex(cex: Optional[Dict[str, int]]) -> bool:
        if cex is None:
            return False
        env = [cex.get(nm, 0) for nm in names]
        return eval_dag_scalar(d_mut, env, 64) != eval_dag_scalar(d_gt, env, 64)

    for arm in ("A6", "A5"):
        r = prove_equiv(d_mut, d_gt, make_arm_config(arm, w=64, state_cap=4096, alphabet_cap=12, timeout_s=timeout_s))
        info: dict = {
            "verdict": r.verdict,
            "reason": r.reason,
            "ms": round(parse_ms + r.elapsed_ms, 3),
            "max_q": r.max_node_states,
            "n_abs": r.n_abstract_streams,
        }
        if r.verdict == "REFUTED":
            info["cex_ok"] = verify_cex(r.counterexample)
        rec["arms"][arm] = info

    if run_opponents:
        rb0 = prove_bitwuzla(d_mut, d_gt, w=64, timeout_ms=int(timeout_s * 1000), config="default")
        i0: dict = {"verdict": rb0.verdict, "reason": rb0.reason, "ms": round(parse_ms + rb0.elapsed_ms, 3)}
        if rb0.verdict == "REFUTED":
            i0["cex_ok"] = verify_cex(rb0.counterexample)
        rec["arms"]["A0_default"] = i0

        rbdd = prove_bdd(
            d_mut,
            d_gt,
            BDDConfig(
                w=64,
                node_cap=200_000,
                alphabet_cap=12,
                enable_abstraction=True,
                reordering=False,
                bit_order="msb_desc",
                timeout_s=timeout_s,
            ),
        )
        i7: dict = {
            "verdict": rbdd.verdict,
            "reason": rbdd.reason,
            "ms": round(parse_ms + rbdd.elapsed_ms, 3),
            "peak_nodes": rbdd.peak_nodes,
        }
        if rbdd.verdict == "REFUTED":
            i7["cex_ok"] = verify_cex(rbdd.counterexample)
        rec["arms"]["A7b_msb_fix"] = i7

    return rec


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--n-in", type=int, default=5000)
    ap.add_argument("--n-out", type=int, default=1000)
    ap.add_argument("--n-opponents", type=int, default=500)
    ap.add_argument("--seed", type=int, default=20261201)
    ap.add_argument("--workers", type=int, default=8)
    ap.add_argument("--timeout-s", type=float, default=10.0)
    args = ap.parse_args()

    assert 1 <= args.workers <= 8
    t0 = time.perf_counter()
    dev_rows = _load_dev_rows_with_exprs()
    in_pool = [r for r in dev_rows if r["row_class"] == "IN"]
    out_pool = [r for r in dev_rows if r["row_class"] == "OUT"]

    rng = random.Random(args.seed)
    sampled_in = _sample_stratified(in_pool, args.n_in, rng)
    sampled_out = _sample_stratified(out_pool, args.n_out, rng)
    sampled = sampled_in + sampled_out

    # Pre-select 500-row opponent subset (stratified: 417 IN + 83 OUT matching 5:1 ratio)
    opp_in = set(rng.sample(range(len(sampled_in)), min(417, len(sampled_in))))
    opp_out = set(len(sampled_in) + i for i in rng.sample(range(len(sampled_out)), min(args.n_opponents - len(opp_in), len(sampled_out))))
    opp_indices = opp_in | opp_out

    tasks = []
    for idx, r in enumerate(sampled):
        h = hashlib.sha256(f"{args.seed}:{r['dataset_id']}:{r['row_idx']}".encode()).digest()
        row_seed = int.from_bytes(h[:8], "little")
        tasks.append((r, row_seed, args.timeout_s, idx in opp_indices))

    out_jsonl = ROOT / "results" / "s1g_mutated_64bit.jsonl"
    out_summary = ROOT / "results" / "s1g_mutated_64bit_summary.json"

    discarded = Counter()
    mut_counts = Counter()
    arm_verdicts: Dict[str, Counter] = defaultdict(Counter)
    arm_in_verdicts: Dict[str, Counter] = defaultdict(Counter)
    arm_out_verdicts: Dict[str, Counter] = defaultdict(Counter)
    arm_in_unk_reasons: Dict[str, Counter] = defaultdict(Counter)
    arm_out_unk_reasons: Dict[str, Counter] = defaultdict(Counter)
    arm_times: Dict[str, List[float]] = defaultdict(list)
    false_proved: List[dict] = []
    cex_failures: List[dict] = []
    in_unknown_rows_a6: List[dict] = []
    in_unabstracted_a6 = Counter()
    confirmed_in = 0
    confirmed_out = 0
    opp_confirmed = 0

    with out_jsonl.open("w", encoding="utf-8") as fout:
        with mp.Pool(processes=args.workers) as pool:
            for rec in pool.imap(_eval_mut_row, tasks, chunksize=8):
                fout.write(json.dumps(rec, separators=(",", ":")) + "\n")
                mut_counts[rec["mutation"]] += 1
                if not rec["confirmed_noneq"]:
                    discarded[rec["orig_class"]] += 1
                    continue
                cls = rec["mut_class"]
                if cls == "IN":
                    confirmed_in += 1
                else:
                    confirmed_out += 1
                if "A0_default" in rec["arms"]:
                    opp_confirmed += 1

                for arm, info in rec["arms"].items():
                    v = info["verdict"]
                    arm_verdicts[arm][v] += 1
                    arm_times[arm].append(info["ms"])
                    if cls == "IN":
                        arm_in_verdicts[arm][v] += 1
                        if v == "UNKNOWN":
                            arm_in_unk_reasons[arm][str(info.get("reason"))] += 1
                    else:
                        arm_out_verdicts[arm][v] += 1
                        if v == "UNKNOWN":
                            arm_out_unk_reasons[arm][str(info.get("reason"))] += 1
                    if v == "PROVED_EQUAL":
                        false_proved.append({"arm": arm, "dataset_id": rec["dataset_id"], "row_idx": rec["row_idx"], "mutation": rec["mutation"]})
                    if v == "REFUTED" and not info.get("cex_ok", False):
                        cex_failures.append({"arm": arm, "dataset_id": rec["dataset_id"], "row_idx": rec["row_idx"]})

                if cls == "IN":
                    a6 = rec["arms"]["A6"]
                    if a6["verdict"] == "UNKNOWN":
                        in_unknown_rows_a6.append(
                            {
                                "dataset_id": rec["dataset_id"],
                                "row_idx": rec["row_idx"],
                                "mutation": rec["mutation"],
                                "reason": a6["reason"],
                                "n_abs": a6["n_abs"],
                                "max_q": a6["max_q"],
                                "ms": a6["ms"],
                            }
                        )
                    if a6["n_abs"] == 0 and a6["reason"] not in ("state_cap", "alphabet_cap", "timeout"):
                        in_unabstracted_a6[a6["verdict"]] += 1

    elapsed_s = time.perf_counter() - t0
    a6_in_ref_rate = round(100.0 * arm_in_verdicts["A6"]["REFUTED"] / confirmed_in, 4) if confirmed_in else 0.0
    a5_in_ref_rate = round(100.0 * arm_in_verdicts["A5"]["REFUTED"] / confirmed_in, 4) if confirmed_in else 0.0

    summary = {
        "gate": "S1(g)",
        "seed": args.seed,
        "sampled_in": len(sampled_in),
        "sampled_out": len(sampled_out),
        "discarded_possibly_equivalent": dict(sorted(discarded.items())),
        "discarded_total": sum(discarded.values()),
        "confirmed_noneq_in": confirmed_in,
        "confirmed_noneq_out": confirmed_out,
        "confirmed_noneq_total": confirmed_in + confirmed_out,
        "opponent_subset_confirmed": opp_confirmed,
        "mutation_counts": dict(sorted(mut_counts.items())),
        "false_proved_equal_count": len(false_proved),
        "false_proved_equal_samples": false_proved[:20],
        "cex_failures_count": len(cex_failures),
        "cex_failures_samples": cex_failures[:20],
        "pass_s1g": (len(false_proved) == 0 and len(cex_failures) == 0),
        "a6_in_refuted_rate_pct": a6_in_ref_rate,
        "a5_in_refuted_rate_pct": a5_in_ref_rate,
        "a6_in_unabstracted_verdicts": dict(sorted(in_unabstracted_a6.items())),
        "a6_in_unknown_rows_count": len(in_unknown_rows_a6),
        "a6_in_unknown_rows": in_unknown_rows_a6[:100],
        "arm_verdicts_all": {k: dict(sorted(v.items())) for k, v in sorted(arm_verdicts.items())},
        "arm_verdicts_in": {k: dict(sorted(v.items())) for k, v in sorted(arm_in_verdicts.items())},
        "arm_verdicts_out": {k: dict(sorted(v.items())) for k, v in sorted(arm_out_verdicts.items())},
        "arm_in_unknown_reasons": {k: dict(sorted(v.items())) for k, v in sorted(arm_in_unk_reasons.items())},
        "arm_out_unknown_reasons": {k: dict(sorted(v.items())) for k, v in sorted(arm_out_unk_reasons.items())},
        "arm_timings_ms": {
            k: {"median": _pct(v, 0.5), "p90": _pct(v, 0.9), "p99": _pct(v, 0.99)}
            for k, v in sorted(arm_times.items())
        },
        "elapsed_s": round(elapsed_s, 2),
        "jsonl_path": "results/s1g_mutated_64bit.jsonl",
        "jsonl_sha256": hashlib.sha256(out_jsonl.read_bytes()).hexdigest(),
    }
    out_summary.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(
        f"S1(g) DONE in {elapsed_s:.1f}s: confirmed={confirmed_in} IN + {confirmed_out} OUT "
        f"(discarded={sum(discarded.values())}), opp={opp_confirmed}, "
        f"false_PROVED_EQUAL={len(false_proved)}, cex_fail={len(cex_failures)}, pass={summary['pass_s1g']}"
    )
    print(f"  A6 IN REFUTED: {arm_in_verdicts['A6']['REFUTED']}/{confirmed_in} ({a6_in_ref_rate}%), UNK reasons={dict(arm_in_unk_reasons['A6'])}")
    print(f"  A5 IN REFUTED: {arm_in_verdicts['A5']['REFUTED']}/{confirmed_in} ({a5_in_ref_rate}%), UNK reasons={dict(arm_in_unk_reasons['A5'])}")
    for arm in ("A0_default", "A7b_msb_fix"):
        print(f"  {arm:12s} (subset={opp_confirmed}): all={dict(arm_verdicts[arm])}, IN={dict(arm_in_verdicts[arm])}, OUT={dict(arm_out_verdicts[arm])}")
    return 0 if summary["pass_s1g"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
