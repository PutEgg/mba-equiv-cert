"""
Anti-Self-Deception Sentinel S6 vs Oracle Bottom-Up Island-Cut Test (Pure CPU, 100% Bitwuzla Verified!):
Tests on EXACT same Tier 1-OOD (V=220..340, N=16):
  - S6a: Blind Classical Bottom-Up micro-egglog on EVERY internal node of S0(obf) (iter=4, budget=1.5s)
  - S6b: Blind Classical Bottom-Up micro-egglog on EVERY internal node with SiMBA shortcut (budget=0.5s)
  - S6c: Budget-Matched Random-K Cut (pick K=6 random internal nodes in S0(obf) -> micro-egglog, budget=0.5s)
  - ORACLE-Cut: Cut ONLY the true intermediate tgt island roots + root (K~4..5 nodes) -> micro-egglog + SiMBA!
Also prints exact wall-clock (ms), solve rate (100% Bitwuzla verified), and node count!
"""
from __future__ import annotations
import os, random, statistics, sys, time
from typing import Dict, List, Set, Tuple
import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from mba_ir import ExprDAG, Node, UNARY_OPS, BINARY_OPS, SHIFT_OPS, M64, make_probe_inputs, verify_equiv_exact
from obfuscator_scrambler import gen_tier1_scrambler_mba
from diag_s0_pipe_and_oracle import compact_s0_dag
from egglog_engine import run_egglog_fast


def _inline_subdag_into(dst: ExprDAG, src: ExprDAG, var_map: Dict[int, int]) -> int:
    """Copy `src` into `dst`, substituting `VAR(i)` -> `var_map[i]`."""
    memo: Dict[int, int] = {}
    for u, nd in enumerate(src.nodes):
        if nd.op == "VAR":
            memo[u] = var_map[nd.lhs]
        elif nd.op == "CONST":
            memo[u] = dst.const(nd.val)
        elif nd.op in UNARY_OPS:
            memo[u] = dst.unary(nd.op, memo[nd.lhs], nd.rhs)
        else:
            memo[u] = dst.binary(nd.op, memo[nd.lhs], memo[nd.rhs])
    return memo[src.root]


def _extract_local_subdag_with_cuts(dag: ExprDAG, root_u: int, stop_nodes: Set[int]) -> Tuple[ExprDAG, Dict[int, int]]:
    """
    Extract sub-DAG rooted at `root_u`, treating any node in `stop_nodes` (other than `root_u` itself)
    as a fresh opaque variable `VAR(j)` so local e-graph stays tiny!
    Returns (local_dag, local_var_idx -> original_dag_node_id).
    """
    local = ExprDAG(n_vars=64, dedup=True)
    var_map: Dict[int, int] = {}
    orig_to_var: Dict[int, int] = {}
    memo: Dict[int, int] = {}

    def rec(u: int) -> int:
        if u in memo: return memo[u]
        nd = dag.nodes[u]
        if u != root_u and u in stop_nodes:
            if u not in orig_to_var:
                vid = len(var_map)
                orig_to_var[u] = vid
                var_map[vid] = u
            res = local.var(orig_to_var[u])
            memo[u] = res
            return res
        if nd.op == "VAR":
            # Keep original variables as leaves too, mapped cleanly!
            if u not in orig_to_var:
                vid = len(var_map)
                orig_to_var[u] = vid
                var_map[vid] = u
            res = local.var(orig_to_var[u])
        elif nd.op == "CONST":
            res = local.const(nd.val)
        elif nd.op in UNARY_OPS:
            res = local.unary(nd.op, rec(nd.lhs), nd.rhs)
        else:
            res = local.binary(nd.op, rec(nd.lhs), rec(nd.rhs))
        memo[u] = res
        return res

    local.root = rec(root_u)
    local.n_vars = max(1, len(var_map))
    return local, var_map


def _try_simba_local(local_dag: ExprDAG, X_local: np.ndarray) -> ExprDAG | None:
    """Fast SiMBA check on a local sub-DAG with <= 6 opaque boundary vars."""
    t = local_dag.n_vars
    if t > 6: return None
    # Check if local_dag contains any shift/rotl/non-const-mul -> if so, SiMBA cannot represent it
    for nd in local_dag.nodes:
        if nd.op in SHIFT_OPS:
            return None
    N = 1 << t
    X_bool = np.zeros((t, N), dtype=np.uint64)
    idx = np.arange(N, dtype=np.uint64)
    for i in range(t):
        X_bool[i] = (idx >> np.uint64(i)) & np.uint64(1)
    coeff = local_dag.eval_root(X_bool).copy()
    with np.errstate(over="ignore", under="ignore"):
        for i in range(t):
            step = 1 << i
            for base in range(0, N, step * 2):
                coeff[base + step : base + 2 * step] -= coeff[base : base + step]
    terms = {m: int(coeff[m]) for m in range(N) if int(coeff[m]) != 0}
    out = ExprDAG(t, dedup=True)
    acc = None
    def add_term(nid, c_u64):
        nonlocal acc
        c_u64 &= M64
        if c_u64 == 0: return
        c_s = c_u64 - (1 << 64) if c_u64 >= (1 << 63) else c_u64
        if acc is None:
            acc = nid if c_s == 1 else (out.unary("NEG", nid) if c_s == -1 else out.binary("MUL", out.const(c_u64), nid))
        else:
            if c_s == 1: acc = out.binary("ADD", acc, nid)
            elif c_s == -1: acc = out.binary("SUB", acc, nid)
            elif c_s < 0: acc = out.binary("SUB", acc, out.binary("MUL", out.const((-c_s) & M64), nid))
            else: acc = out.binary("ADD", acc, out.binary("MUL", out.const(c_u64), nid))
    used = set()
    for m in list(terms.keys()):
        if m in used or m.bit_count() != 2: continue
        bits = [i for i in range(t) if (m >> i) & 1]
        m1, m2 = 1 << bits[0], 1 << bits[1]
        if m1 in terms and m2 in terms and m1 not in used and m2 not in used:
            c1, c2, c12 = terms[m1], terms[m2], terms[m]
            if c1 == c2:
                if ((c12 + 2 * c1) & M64) == 0:
                    add_term(out.binary("XOR", out.var(bits[0]), out.var(bits[1])), c1); used.update([m1, m2, m])
                elif ((c12 + c1) & M64) == 0:
                    add_term(out.binary("OR", out.var(bits[0]), out.var(bits[1])), c1); used.update([m1, m2, m])
    for m, c_u64 in terms.items():
        if m in used: continue
        if m == 0:
            if acc is None: acc = out.const(c_u64)
            else: add_term(out.const(1), c_u64)
            continue
        bits = [i for i in range(t) if (m >> i) & 1]
        conj = out.var(bits[0])
        for b in bits[1:]: conj = out.binary("AND", conj, out.var(b))
        add_term(conj, c_u64)
    out.root = acc if acc is not None else out.const(0)
    out = out.compact()
    # Fast probe check on X_local
    if np.array_equal(out.eval_root(X_local), local_dag.eval_root(X_local)):
        return out
    return None


def run_bottom_up_cutter(
    obf: ExprDAG, tgt: ExprDAG, X_probe: np.ndarray,
    cut_nodes_in_s0: List[int],
    egglog_iters: int = 5,
    budget_ms: float = 500.0,
    use_simba: bool = True,
    max_local_size: int = 45,
) -> dict:
    """
    Bottom-up guided contraction on S0(obf):
    Walks `cut_nodes_in_s0` (plus always the root!) in topological order, simplifies each local island
    via fast SiMBA or in-process micro-egglog, splices back, and verifies FINAL output with exact Bitwuzla!
    """
    t0 = time.perf_counter()
    c_dag = compact_s0_dag(obf, X_probe)
    V = len(c_dag.nodes)
    vals_c = c_dag.eval_all_nodes(X_probe)

    # Build rebuilt simplified DAG incrementally bottom-up!
    out = ExprDAG(c_dag.n_vars, dedup=True)
    old_to_new: Dict[int, int] = {}
    cut_set = set(cut_nodes_in_s0) | {c_dag.root}
    collapsed_new_nodes: Set[int] = set()
    n_cuts_run = 0
    n_simba_hits = 0
    n_egg_calls = 0

    for u, nd in enumerate(c_dag.nodes):
        if nd.op == "VAR":
            nid = out.var(nd.lhs)
            old_to_new[u] = nid
            collapsed_new_nodes.add(nid)
            continue
        if nd.op == "CONST":
            nid = out.const(nd.val)
            old_to_new[u] = nid
            continue
        if nd.op in UNARY_OPS:
            nid = out.unary(nd.op, old_to_new[nd.lhs], nd.rhs)
        else:
            nid = out.binary(nd.op, old_to_new[nd.lhs], old_to_new[nd.rhs])
        old_to_new[u] = nid

        if u in cut_set and ((time.perf_counter() - t0) * 1000.0 < budget_ms):
            # Extract local sub-DAG above previously collapsed island roots!
            local_dag, vmap = _extract_local_subdag_with_cuts(out, nid, collapsed_new_nodes)
            if local_dag.size() >= 4 and local_dag.size() <= max_local_size:
                n_cuts_run += 1
                # Evaluate boundary vars on X_probe
                out_vals = out.eval_all_nodes(X_probe)
                X_loc = np.stack([out_vals[vmap[i]] for i in range(len(vmap))], axis=0)
                simp = None
                if use_simba:
                    simp = _try_simba_local(local_dag, X_loc)
                    if simp is not None and simp.size() < local_dag.size():
                        n_simba_hits += 1
                if simp is None or simp.size() >= local_dag.size():
                    n_egg_calls += 1
                    try:
                        rem = max(5.0, budget_ms - (time.perf_counter() - t0) * 1000.0)
                        cand, _ = run_egglog_fast(local_dag, use_ac=True, max_iters=egglog_iters, no_ac_pre_iters=4, budget_ms=min(40.0, rem))
                        if cand.size() < local_dag.size() and np.array_equal(cand.eval_root(X_loc), local_dag.eval_root(X_loc)):
                            simp = cand
                    except Exception:
                        simp = None
                if simp is not None and simp.size() < local_dag.size():
                    new_nid = _inline_subdag_into(out, simp, vmap)
                    old_to_new[u] = new_nid
                    collapsed_new_nodes.add(new_nid)
                else:
                    collapsed_new_nodes.add(nid)
            elif local_dag.size() <= 3:
                collapsed_new_nodes.add(nid)

    out.root = old_to_new[c_dag.root]
    out = out.compact()
    # One final polish pass on compact root if small enough & within budget!
    if out.size() <= 35 and out.size() > tgt.size() + 2 and ((time.perf_counter() - t0) * 1000.0 < budget_ms):
        try:
            rem = max(5.0, budget_ms - (time.perf_counter() - t0) * 1000.0)
            cand, _ = run_egglog_fast(out, use_ac=True, max_iters=egglog_iters, no_ac_pre_iters=4, budget_ms=min(80.0, rem))
            if cand.size() < out.size() and np.array_equal(cand.eval_root(X_probe), out.eval_root(X_probe)):
                out = cand
        except Exception:
            pass
    dt_ms = (time.perf_counter() - t0) * 1000.0
    st, proven = verify_equiv_exact(tgt, out, timeout_ms=1500, X_probe=X_probe)
    solved = proven and (out.size() <= tgt.size() + 2)
    return {
        "solved": solved, "proven": proven, "out_size": out.size(), "in_size": obf.size(),
        "tgt_size": tgt.size(), "ratio": out.size() / max(1, obf.size()), "ms": dt_ms,
        "cuts": n_cuts_run, "simba": n_simba_hits, "egg": n_egg_calls, "status": st,
    }


def get_oracle_cut_nodes(obf: ExprDAG, tgt: ExprDAG, X_probe: np.ndarray) -> List[int]:
    """Oracle: returns nodes in S0(obf) whose 64-probe semantics match an intermediate node of `tgt`."""
    c_dag = compact_s0_dag(obf, X_probe)
    vals_c = c_dag.eval_all_nodes(X_probe)
    vals_t = tgt.eval_all_nodes(X_probe)
    t_sigs = {vals_t[u].tobytes() for u, nd in enumerate(tgt.nodes) if u != tgt.root and nd.op not in ("VAR", "CONST")}
    return [u for u in range(len(c_dag.nodes)) if u != c_dag.root and vals_c[u].tobytes() in t_sigs]


if __name__ == "__main__":
    rng = random.Random(202601)
    X_p = make_probe_inputs(4, 64, seed=2026)
    ood = [gen_tier1_scrambler_mba(rng, 4, 220, 340, verify_smt=False)[:2] for _ in range(16)]

    # Warm up egglog JIT/import once
    _ = run_egglog_fast(ood[0][1], use_ac=False, max_iters=0, no_ac_pre_iters=1)

    print("=== ANTI-SELF-DECEPTION TEST: S5_Staged vs S6 (Blind Bottom-Up) vs Random-K vs ORACLE-Cut (Tier 1-OOD, N=16) ===", flush=True)
    arms = {
        "S5d_Global_NoAC20_AC4": [],
        "S6a_BlindEveryNode_200ms": [],
        "S6b_BlindEveryNode_800ms": [],
        "S6c_Random6Cuts_200ms": [],
        "ORACLE_TrueIslands_200ms": [],
    }
    rr = random.Random(123)
    for obf, tgt in ood:
        c_dag = compact_s0_dag(obf, X_p)
        # S5d: Strongest global staged egglog (20 reductive passes + 4 AC passes, no cuts!)
        t_s5 = time.perf_counter()
        cand5, _ = run_egglog_fast(c_dag, use_ac=True, max_iters=4, no_ac_pre_iters=20, budget_ms=500.0)
        dt5 = (time.perf_counter() - t_s5) * 1000.0
        st5, prov5 = verify_equiv_exact(tgt, cand5, timeout_ms=1500, X_probe=X_p)
        arms["S5d_Global_NoAC20_AC4"].append({
            "solved": prov5 and cand5.size() <= tgt.size() + 2, "proven": prov5, "out_size": cand5.size(),
            "in_size": obf.size(), "tgt_size": tgt.size(), "ratio": cand5.size() / max(1, obf.size()),
            "ms": dt5, "cuts": 1, "egg": 1, "status": st5,
        })

        all_internal = [u for u, nd in enumerate(c_dag.nodes) if nd.op not in ("VAR", "CONST") and u != c_dag.root]
        rand6 = sorted(rr.sample(all_internal, min(6, len(all_internal))))
        ora = get_oracle_cut_nodes(obf, tgt, X_p)

        arms["S6a_BlindEveryNode_200ms"].append(run_bottom_up_cutter(obf, tgt, X_p, all_internal, egglog_iters=3, budget_ms=200.0))
        arms["S6b_BlindEveryNode_800ms"].append(run_bottom_up_cutter(obf, tgt, X_p, all_internal, egglog_iters=4, budget_ms=800.0))
        arms["S6c_Random6Cuts_200ms"].append(run_bottom_up_cutter(obf, tgt, X_p, rand6, egglog_iters=3, budget_ms=200.0))
        arms["ORACLE_TrueIslands_200ms"].append(run_bottom_up_cutter(obf, tgt, X_p, ora, egglog_iters=3, budget_ms=200.0))

    for name, recs in arms.items():
        sol = sum(1 for r in recs if r["solved"])
        prov = sum(1 for r in recs if r["proven"])
        rat = sum(r["ratio"] for r in recs) / len(recs)
        med = statistics.median(r["ms"] for r in recs)
        cuts = sum(r["cuts"] for r in recs) / len(recs)
        eggs = sum(r["egg"] for r in recs) / len(recs)
        print(f"  {name:27s} | solved={sol:2d}/16 ({100*sol/16:5.1f}%) | proven={prov:2d}/16 | ratio={rat:.3f} | med={med:6.1f}ms | cuts={cuts:4.1f} | egg={eggs:4.1f}", flush=True)
