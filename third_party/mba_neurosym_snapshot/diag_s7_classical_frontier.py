"""
Ultimate Classical Anti-Strawman Stress Test (Pure CPU, 100% Bitwuzla Verified!):
Tests TWO much stronger classical baselines on Tier 1-OOD (V=220..340, N=16) BEFORE any neural training:
  - S5e: Upgraded Global Staged egglog (adds ALL 63 power-of-2 MUL->SHL rules + extra MBA identities!)
  - S7 : Classical Syntactic Frontier-SiMBA + egglog (treats non-linear shift/rotl nodes as opaque frontier
         variables, runs exact 64-bit SiMBA on linear-MBA shells [allowing SHL(.,1) == 2*(.) ONLY when
         fed to arithmetic ops, verified by 64-probe!], plus egglog on shift/rotl merges!)
  - ORACLE_FS: Same Frontier-SiMBA + micro-egglog engine guided ONLY by true semantic island cuts!
"""
from __future__ import annotations
import os, random, statistics, sys, time
from typing import Dict, List, Set, Tuple
import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from mba_ir import ExprDAG, Node, UNARY_OPS, BINARY_OPS, SHIFT_OPS, M64, make_probe_inputs, verify_equiv_exact
from obfuscator_scrambler import gen_tier1_scrambler_mba
from diag_s0_pipe_and_oracle import compact_s0_dag
from diag_s6_vs_oracle import _extract_local_subdag_with_cuts, _inline_subdag_into, get_oracle_cut_nodes
from egglog_engine import E, RS_NO_AC, RS_FULL, run_egglog_fast, parse_egglog_str_to_dag
from egglog import BigInt, rewrite, ruleset, EGraph

# Upgrade egglog with ALL 63 exact power-of-2 MUL->SHL rules + missing linear-MBA reductions!
RS_UPG_NO_AC = ruleset()
RS_UPG_FULL = ruleset()

def _add_upgraded_rules(rs):
    from egglog_engine import _register_reductive_rules, M64_B, TWO_B
    _register_reductive_rules(rs)
    @rs.register
    def _(a: E, b: E):
        # All 63 exact mod-2^64 power-of-2 MUL -> SHL rules!
        for k in range(1, 64):
            pk = BigInt.from_string(str(1 << k))
            yield rewrite(E.mul(E(pk), a)).to(E.shl(a, k))
            yield rewrite(E.mul(a, E(pk))).to(E.shl(a, k))
        # Extra algebraic reductions observed in Sample 1-3 residuals!
        yield rewrite(E.sub(E.bor(a, b), a)).to(E.band(E.bnot(a), b))
        yield rewrite(E.sub(E.bor(a, b), b)).to(E.band(a, E.bnot(b)))
        yield rewrite(E.add(E.band(a, b), E.band(a, E.bnot(b)))).to(a)
        yield rewrite(E.bor(E.band(a, b), E.band(a, E.bnot(b)))).to(a)
        yield rewrite(E.bxor(E.band(a, b), E.band(a, E.bnot(b)))).to(a)
        yield rewrite(E.bnot(E.neg(a))).to(E.sub(a, E(BigInt.from_string("1"))))
        yield rewrite(E.neg(E.bnot(a))).to(E.add(a, E(BigInt.from_string("1"))))

_add_upgraded_rules(RS_UPG_NO_AC)
_add_upgraded_rules(RS_UPG_FULL)
from egglog_engine import _register_ac_rules
_register_ac_rules(RS_UPG_FULL)


def run_upgraded_egglog(dag: ExprDAG, no_ac_iters: int = 20, ac_iters: int = 4, budget_ms: float = 300.0) -> Tuple[ExprDAG, float]:
    t0 = time.perf_counter()
    eg = EGraph()
    exprs = [None] * len(dag.nodes)
    for u, nd in enumerate(dag.nodes):
        if nd.op == "VAR":     exprs[u] = E.var(f"x{nd.lhs}")
        elif nd.op == "CONST": exprs[u] = E(BigInt.from_string(str(int(nd.val) & M64)))
        elif nd.op == "NOT":   exprs[u] = E.bnot(exprs[nd.lhs])
        elif nd.op == "NEG":   exprs[u] = E.neg(exprs[nd.lhs])
        elif nd.op == "SHL":   exprs[u] = E.shl(exprs[nd.lhs], nd.rhs)
        elif nd.op == "LSHR":  exprs[u] = E.lshr(exprs[nd.lhs], nd.rhs)
        elif nd.op == "ROTL":  exprs[u] = E.rotl(exprs[nd.lhs], nd.rhs)
        elif nd.op == "ADD":   exprs[u] = E.add(exprs[nd.lhs], exprs[nd.rhs])
        elif nd.op == "SUB":   exprs[u] = E.sub(exprs[nd.lhs], exprs[nd.rhs])
        elif nd.op == "MUL":   exprs[u] = E.mul(exprs[nd.lhs], exprs[nd.rhs])
        elif nd.op == "XOR":   exprs[u] = E.bxor(exprs[nd.lhs], exprs[nd.rhs])
        elif nd.op == "AND":   exprs[u] = E.band(exprs[nd.lhs], exprs[nd.rhs])
        elif nd.op == "OR":    exprs[u] = E.bor(exprs[nd.lhs], exprs[nd.rhs])
        exprs[u] = eg.let(f"n{u}", exprs[u])
    if no_ac_iters > 0:
        eg.run(RS_UPG_NO_AC * no_ac_iters)
    for _ in range(ac_iters):
        if (time.perf_counter() - t0) * 1000.0 >= budget_ms:
            break
        eg.run(RS_UPG_FULL * 1)
    ext = str(eg.extract(exprs[dag.root]))
    return parse_egglog_str_to_dag(ext, dag.n_vars), (time.perf_counter() - t0) * 1000.0


def try_simba_general(local_dag: ExprDAG, X_local: np.ndarray, max_vars: int = 8) -> ExprDAG | None:
    """
    EXACT Frontier-SiMBA: allows SHL(., k) inside linear arithmetic (verified against 64 full-width
    uint64 probes X_local, so any non-linear shift-into-bitwise expression is REJECTED cleanly!).
    """
    t = local_dag.n_vars
    if t == 0 or t > max_vars:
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
    if len(terms) > 16:
        return None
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
    # Check exact match on full 64-bit random probes X_local!
    if np.array_equal(out.eval_root(X_local), local_dag.eval_root(X_local)):
        return out
    return None


def run_frontier_simba_plus_egglog(obf: ExprDAG, tgt: ExprDAG, X_probe: np.ndarray,
                                   frontier_mode: str = "syntactic_shift",
                                   oracle_cuts: List[int] | None = None,
                                   budget_ms: float = 300.0) -> dict:
    """
    Iterative Frontier-SiMBA + Upgraded egglog:
      - `syntactic_shift` (Classical Sentinel S7): treats every ROTL / LSHR / SHL(k>1) node as an opaque
        frontier boundary, collapses linear-MBA shells around them via Frontier-SiMBA, then runs upgraded egglog!
      - `oracle_cuts`: treats true semantic island roots as frontier boundaries + runs Frontier-SiMBA & micro-egglog!
    """
    t0 = time.perf_counter()
    curr = compact_s0_dag(obf, X_probe)

    for _round in range(3):
        if (time.perf_counter() - t0) * 1000.0 >= budget_ms:
            break
        # 1) Determine frontier boundary nodes in `curr`
        if frontier_mode == "syntactic_shift":
            # Any ROTL, LSHR, or SHL with k >= 2 (note SHL(e,1)==2*e is linear!)
            boundaries = {u for u, nd in enumerate(curr.nodes)
                          if nd.op in ("ROTL", "LSHR") or (nd.op == "SHL" and nd.rhs >= 2)}
            cut_targets = sorted(boundaries | {curr.root})
        else:
            # Oracle: match semantic signatures of intermediate tgt nodes inside `curr`
            vals_c = curr.eval_all_nodes(X_probe)
            vals_t = tgt.eval_all_nodes(X_probe)
            t_sigs = {vals_t[u].tobytes() for u, nd in enumerate(tgt.nodes) if u != tgt.root and nd.op not in ("VAR", "CONST")}
            boundaries = {u for u in range(len(curr.nodes)) if u != curr.root and vals_c[u].tobytes() in t_sigs}
            cut_targets = sorted(boundaries | {curr.root})

        # 2) Rebuild DAG bottom-up collapsing each island between boundaries via Frontier-SiMBA!
        out = ExprDAG(curr.n_vars, dedup=True)
        old_to_new: Dict[int, int] = {}
        new_boundaries: Set[int] = set()
        for u, nd in enumerate(curr.nodes):
            if nd.op == "VAR":
                nid = out.var(nd.lhs); old_to_new[u] = nid; new_boundaries.add(nid); continue
            if nd.op == "CONST":
                nid = out.const(nd.val); old_to_new[u] = nid; continue
            if nd.op in UNARY_OPS:
                nid = out.unary(nd.op, old_to_new[nd.lhs], nd.rhs)
            else:
                nid = out.binary(nd.op, old_to_new[nd.lhs], old_to_new[nd.rhs])
            old_to_new[u] = nid

            if u in cut_targets:
                # For syntactic_shift on ROTL/LSHR/SHL, collapse the CHILD first (linear MBA inside ROTL(...))!
                target_u = old_to_new[nd.lhs] if (frontier_mode == "syntactic_shift" and u != curr.root and nd.op in SHIFT_OPS) else nid
                local_dag, vmap = _extract_local_subdag_with_cuts(out, target_u, new_boundaries)
                if local_dag.size() >= 4:
                    out_vals = out.eval_all_nodes(X_probe)
                    X_loc = np.stack([out_vals[vmap[i]] for i in range(len(vmap))], axis=0)
                    simp = try_simba_general(local_dag, X_loc, max_vars=8)
                    if simp is not None and simp.size() < local_dag.size():
                        new_t = _inline_subdag_into(out, simp, vmap)
                        if frontier_mode == "syntactic_shift" and u != curr.root and nd.op in SHIFT_OPS:
                            nid = out.unary(nd.op, new_t, nd.rhs)
                            old_to_new[u] = nid
                        else:
                            nid = new_t
                            old_to_new[u] = nid
                new_boundaries.add(nid)

        out.root = old_to_new[curr.root]
        curr = compact_s0_dag(out.compact(), X_probe)

        # 3) Run fast upgraded egglog (merges ROTL/SHL/LSHR/bitslice/involution once linear MBA fog is gone!)
        rem = max(10.0, budget_ms - (time.perf_counter() - t0) * 1000.0)
        cand, _ = run_upgraded_egglog(curr, no_ac_iters=12, ac_iters=3, budget_ms=min(80.0, rem))
        if cand.size() < curr.size() and np.array_equal(cand.eval_root(X_probe), curr.eval_root(X_probe)):
            curr = compact_s0_dag(cand, X_probe)
        if curr.size() <= tgt.size() + 2:
            break

    dt_ms = (time.perf_counter() - t0) * 1000.0
    st, proven = verify_equiv_exact(tgt, curr, timeout_ms=1500, X_probe=X_probe)
    solved = proven and (curr.size() <= tgt.size() + 2)
    return {"solved": solved, "proven": proven, "out_size": curr.size(), "in_size": obf.size(),
            "tgt_size": tgt.size(), "ratio": curr.size() / max(1, obf.size()), "ms": dt_ms, "status": st}


if __name__ == "__main__":
    rng = random.Random(202601)
    X_p = make_probe_inputs(4, 64, seed=2026)
    ood = [gen_tier1_scrambler_mba(rng, 4, 220, 340, verify_smt=False)[:2] for _ in range(16)]
    _ = run_upgraded_egglog(ood[0][1], no_ac_iters=1, ac_iters=0)

    print("=== ULTIMATE CLASSICAL ANTI-STRAWMAN TEST on Tier 1-OOD (V=220..340, N=16) ===", flush=True)
    arms = {"S5e_UpgradedEgglog_Global": [], "S7_ClassicalFrontierSiMBA": [], "ORACLE_FrontierSiMBA": []}
    for obf, tgt in ood:
        c = compact_s0_dag(obf, X_p)
        t0 = time.perf_counter()
        cand, _ = run_upgraded_egglog(c, no_ac_iters=20, ac_iters=4, budget_ms=300.0)
        dt = (time.perf_counter() - t0) * 1000.0
        st, prov = verify_equiv_exact(tgt, cand, timeout_ms=1500, X_probe=X_p)
        arms["S5e_UpgradedEgglog_Global"].append({
            "solved": prov and cand.size() <= tgt.size() + 2, "proven": prov,
            "out_size": cand.size(), "in_size": obf.size(), "ratio": cand.size() / max(1, obf.size()), "ms": dt,
        })
        arms["S7_ClassicalFrontierSiMBA"].append(run_frontier_simba_plus_egglog(obf, tgt, X_p, "syntactic_shift", budget_ms=300.0))
        arms["ORACLE_FrontierSiMBA"].append(run_frontier_simba_plus_egglog(obf, tgt, X_p, "oracle_cuts", budget_ms=300.0))

    for name, recs in arms.items():
        sol = sum(1 for r in recs if r["solved"])
        prov = sum(1 for r in recs if r["proven"])
        rat = sum(r["ratio"] for r in recs) / len(recs)
        med = statistics.median(r["ms"] for r in recs)
        print(f"  {name:27s} | solved={sol:2d}/16 ({100*sol/16:5.1f}%) | proven={prov:2d}/16 | ratio={rat:.3f} | med={med:6.1f}ms", flush=True)
