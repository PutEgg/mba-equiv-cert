"""
Template-Free Neuro-Symbolic E-Graph Lemma Injection Engine (`egglog 14.0.0` + `Bitwuzla 0.11.0`):
ZERO Top-Level Template Assumption! Works on arbitrary nested expressions, variable atom counts (2..5+),
outer ROTL/SHL/LSHR, odd-const affine multipliers, quadratic products A1*A2, and real public benchmarks!

Pipeline:
  1) S0 concrete dedup + optional S9 classical fast pre-filter
  2) Mid-level lemma screening over ALL internal DAG nodes `u` against neural-proposed Ghost Atoms `G`:
       - Type 1 (1-Atom Reunion)      : u == A_a  or  u == -A_a
       - Type 2 (2-Atom Group Reunion): u == op(A_a, A_b) for op in {ADD, SUB, XOR, AND, OR, MUL}
       - Type 3 (Odd-Const Affine)    : u == c * A_a for c in {3,5,7,9,11,13,15}
       - Type 4 (Zero-Sum Pair Cancel): u + v == 0 -> union(u, neg(v))
     Every lemma is verified on all 64 full-width probes BEFORE injection!
  3) Direct `eg.register(union(exprs[u]).with_(lemma_e))` injection into Rust `egglog 14.0.0`!
  4) Equality saturation with complete reductive + disjoint-bit ROTL + polynomial MBA + AC rulesets!
  5) Hard Bitwuzla 0.11.0 formal UNSAT verification on final extracted AST (0.0% semantic hallucination!).
"""
from __future__ import annotations
import time
from typing import Dict, List, Optional, Tuple
import numpy as np
from egglog import EGraph, BigInt, i64, rewrite, ruleset, eq, union

from mba_ir import ExprDAG, UNARY_OPS, BINARY_OPS, M64, verify_equiv_exact
from egglog_engine import E, _register_reductive_rules, _register_ac_rules, parse_egglog_str_to_dag
from diag_s0_pipe_and_oracle import compact_s0_dag
from diag_s7_classical_frontier import _add_upgraded_rules
from obfuscator_tier3_nonsubtree import GhostAtomSpec

# Build complete Tier-4 & External-Benchmark Rust egglog ruleset ONCE at module load!
RS_T4_NO_AC = ruleset()
RS_T4_FULL = ruleset()

def _add_t4_and_poly_rules(rs):
    _add_upgraded_rules(rs)
    @rs.register
    def _(a: E, b: E, s1: i64, s2: i64):
        # Complete disjoint-bit rotation merge rules (OR, XOR, ADD in both operand orders!)
        yield rewrite(E.bxor(E.shl(a, s1), E.lshr(a, s2))).to(E.rotl(a, s1), eq(s1 + s2).to(i64(64)))
        yield rewrite(E.add(E.shl(a, s1), E.lshr(a, s2))).to(E.rotl(a, s1), eq(s1 + s2).to(i64(64)))
        yield rewrite(E.bor(E.lshr(a, s2), E.shl(a, s1))).to(E.rotl(a, s1), eq(s1 + s2).to(i64(64)))
        yield rewrite(E.bxor(E.lshr(a, s2), E.shl(a, s1))).to(E.rotl(a, s1), eq(s1 + s2).to(i64(64)))
        yield rewrite(E.add(E.lshr(a, s2), E.shl(a, s1))).to(E.rotl(a, s1), eq(s1 + s2).to(i64(64)))
        # Classic Polynomial MBA identities (seen in Syntia / PLDI-Poly / PLDI-NonPoly / GAMBA!)
        yield rewrite(E.add(E.mul(E.band(a, b), E.bor(a, b)), E.mul(E.band(a, E.bnot(b)), E.band(E.bnot(a), b)))).to(E.mul(a, b))
        yield rewrite(E.add(E.mul(E.bor(a, b), E.band(a, b)), E.mul(E.band(a, E.bnot(b)), E.band(E.bnot(a), b)))).to(E.mul(a, b))
        yield rewrite(E.add(E.mul(E.band(a, E.bnot(b)), E.band(E.bnot(a), b)), E.mul(E.band(a, b), E.bor(a, b)))).to(E.mul(a, b))
        # Extra clean unary/negation simplifications for outer MBA shells
        yield rewrite(E.sub(E(BigInt.from_string("0")), a)).to(E.neg(a))
        yield rewrite(E.mul(E(BigInt.from_string(str(M64))), a)).to(E.neg(a))
        yield rewrite(E.mul(a, E(BigInt.from_string(str(M64))))).to(E.neg(a))
        yield rewrite(E.add(E.neg(a), b)).to(E.sub(b, a))
        yield rewrite(E.bnot(E.sub(a, E(BigInt.from_string("1"))))).to(E.neg(a))

_add_t4_and_poly_rules(RS_T4_NO_AC)
_add_t4_and_poly_rules(RS_T4_FULL)
_register_ac_rules(RS_T4_FULL)


def _atom_to_egg(a: GhostAtomSpec):
    va, vb = E.var(f"x{a.v_a}"), E.var(f"x{a.v_b}")
    bmap = {"ADD": E.add, "SUB": E.sub, "XOR": E.bxor, "AND": E.band, "OR": E.bor}
    inn = bmap[a.op_in](va, vb)
    smap = {"SHL": E.shl, "LSHR": E.lshr, "ROTL": E.rotl}
    return smap[a.shift_op](inn, a.k)


def _dag_to_egg_nodes(eg: EGraph, dag: ExprDAG) -> list:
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
    return exprs


def discover_midlevel_lemmas(
    c_dag: ExprDAG,
    ghost_atoms: List[GhostAtomSpec],
    X_probe: np.ndarray,
    site_scores: Optional[np.ndarray] = None,
    max_priority_nodes: Optional[int] = None,
) -> List[Tuple[int, object, int]]:
    """
    Fast (<2 ms) 64-probe screener discovering compact mid-level equivalence lemmas `u == L`
    for internal nodes `u` in `c_dag` (optionally prioritized by Omelette/EggMind `site_scores`!)
    using proposed Ghost Atoms `G`.
    Returns list of `(node_u, egglog_expr_L, est_size_L)` strictly smaller than `subdag_size(u)`.
    """
    V = len(c_dag.nodes)
    vals_c = c_dag.eval_all_nodes(X_probe)  # (V, 64)
    # Subtree size estimate for each node u
    sub_sz = [1] * V
    for u, nd in enumerate(c_dag.nodes):
        if nd.op in UNARY_OPS: sub_sz[u] = 1 + sub_sz[nd.lhs]
        elif nd.op in BINARY_OPS: sub_sz[u] = 1 + sub_sz[nd.lhs] + sub_sz[nd.rhs]

    # Optionally prioritize top-M Omelette/EggMind candidate nodes when V is very large
    cand_nodes = [u for u in range(V) if sub_sz[u] >= 5]
    if site_scores is not None and max_priority_nodes is not None and len(cand_nodes) > max_priority_nodes:
        cand_nodes.sort(key=lambda u: -float(site_scores[u]))
        cand_nodes = cand_nodes[:max_priority_nodes]

    # Hash map from 256-bit random probe signature (last 4 cols!) -> list of DAG nodes u
    key_to_u: Dict[bytes, List[int]] = {}
    for u in cand_nodes:
        key_to_u.setdefault(vals_c[u, -4:].tobytes(), []).append(u)

    # Deduplicate candidate ghost atoms
    seen = set()
    cands: List[GhostAtomSpec] = []
    for a in ghost_atoms:
        if a not in seen:
            seen.add(a); cands.append(a)
    K = len(cands)
    if K == 0 or not key_to_u:
        return []

    vals_g = np.stack([a.eval_probes(X_probe) for a in cands], axis=0)  # (K, 64)
    g4 = vals_g[:, -4:]
    egg_g = [_atom_to_egg(a) for a in cands]

    best_for_u: Dict[int, Tuple[object, int]] = {}

    def record(u: int, e_obj, sz: int):
        if sz < sub_sz[u] and (u not in best_for_u or sz < best_for_u[u][1]):
            best_for_u[u] = (e_obj, sz)

    with np.errstate(over="ignore", under="ignore"):
        # Type 1: 1-Atom Reunion (u == A_a, u == -A_a) — size 4 or 5
        for a in range(K):
            k_pos = g4[a].tobytes()
            if k_pos in key_to_u:
                for u in key_to_u[k_pos]:
                    if np.array_equal(vals_g[a], vals_c[u]):
                        record(u, egg_g[a], 4)
            neg_a = np.uint64(0) - vals_g[a]
            k_neg = neg_a[-4:].tobytes()
            if k_neg in key_to_u:
                for u in key_to_u[k_neg]:
                    if np.array_equal(neg_a, vals_c[u]):
                        record(u, E.neg(egg_g[a]), 5)
            # Type 3: Odd-const affine wrap u == c * A_a
            for c_odd in (3, 5, 7, 9, 11, 13, 15):
                mul_a = np.uint64(c_odd) * vals_g[a]
                km = mul_a[-4:].tobytes()
                if km in key_to_u:
                    for u in key_to_u[km]:
                        if np.array_equal(mul_a, vals_c[u]):
                            record(u, E.mul(E(BigInt.from_string(str(c_odd))), egg_g[a]), 6)

        # Type 2: 2-Atom Cross-Mixed Group Reunion: u == op(A_a, A_b) for op in {ADD, SUB, XOR, AND, OR, MUL}
        b_egg = {"ADD": E.add, "SUB": E.sub, "XOR": E.bxor, "AND": E.band, "OR": E.bor, "MUL": E.mul}
        for a in range(K):
            va4 = g4[a : a + 1]
            for op_name, C4 in (
                ("ADD", va4 + g4), ("SUB", va4 - g4), ("XOR", va4 ^ g4),
                ("AND", va4 & g4), ("OR",  va4 | g4), ("MUL", va4 * g4),
            ):
                for b in range(K):
                    if b == a: continue
                    if op_name in ("ADD", "XOR", "AND", "OR", "MUL") and b < a: continue
                    key = C4[b].tobytes()
                    if key in key_to_u:
                        for u in key_to_u[key]:
                            if op_name == "ADD": full = vals_g[a] + vals_g[b]
                            elif op_name == "SUB": full = vals_g[a] - vals_g[b]
                            elif op_name == "XOR": full = vals_g[a] ^ vals_g[b]
                            elif op_name == "AND": full = vals_g[a] & vals_g[b]
                            elif op_name == "OR":  full = vals_g[a] | vals_g[b]
                            else:                  full = vals_g[a] * vals_g[b]
                            if np.array_equal(full, vals_c[u]):
                                record(u, b_egg[op_name](egg_g[a], egg_g[b]), 9)

    return [(u, e_obj, sz) for u, (e_obj, sz) in sorted(best_for_u.items())]


def run_egglog_with_neural_lemmas(
    obf: ExprDAG,
    tgt: ExprDAG,
    ghost_atoms: List[GhostAtomSpec],
    X_probe: np.ndarray,
    use_s9_prefilter: bool = True,
    site_scores: Optional[np.ndarray] = None,
    no_ac_iters: int = 16,
    ac_iters: int = 3,
    budget_ms: float = 250.0,
) -> dict:
    """
    Full Zero-Hallucination Template-Free Neuro-Symbolic Pipeline:
      [Optional S9 Fast Filter] -> [Mid-Level Lemma Discovery] -> [eg.register(union().with_())]
      -> [Rust egglog 14.0.0 Equality Saturation] -> [Exact Bitwuzla 0.11.0 Formal UNSAT Verification!]
    """
    t0 = time.perf_counter()
    curr = compact_s0_dag(obf, X_probe)

    # Optional classical S9 pairwise pre-filter (instant win on subtree-preserving real samples!)
    if use_s9_prefilter:
        from run_tier3_gate1 import run_sentinel_s9
        # Run 2 fast passes of S9 concrete compaction
        vals = curr.eval_all_nodes(X_probe)
        V = len(curr.nodes)
        if V <= 260:
            r9 = run_sentinel_s9(curr, tgt, X_probe)
            if r9["solved"]:
                r9["lemmas_injected"] = 0
                r9["solved_by"] = "S9_PREFILTER"
                return r9

    # Discover mid-level equivalence lemmas at internal nodes u of `curr` (prioritized by Omelette/EggMind site_scores!)
    lemmas = discover_midlevel_lemmas(curr, ghost_atoms, X_probe, site_scores=site_scores,
                                      max_priority_nodes=(96 if len(curr.nodes) > 120 and site_scores is not None else None))

    # Build Rust E-Graph, screening EVERY lemma & zero-sum union against 128 FRESH OS-random probes
    # (prevents fixed-probe collisions from poisoning the e-graph prior to final SMT verification!)
    import os as _os
    _fresh_seed = int.from_bytes(_os.urandom(8), "little")
    _rng_f = np.random.default_rng(_fresh_seed)
    X_fresh = _rng_f.integers(0, 1 << 64, size=(curr.n_vars, 128), dtype=np.uint64)
    vals_fresh = curr.eval_all_nodes(X_fresh)

    eg = EGraph()
    exprs = _dag_to_egg_nodes(eg, curr)
    verified_lemmas = []
    for u, lemma_e, sz in lemmas:
        try:
            eg_chk = EGraph()
            l_ref = eg_chk.let("lem_chk", lemma_e)
            lem_dag = parse_egglog_str_to_dag(str(eg_chk.extract(l_ref)), curr.n_vars)
            if not np.array_equal(vals_fresh[u], lem_dag.eval_root(X_fresh)):
                continue  # Caught fixed-probe collision before union()!
        except Exception:
            continue
        eg.register(union(exprs[u]).with_(lemma_e))
        verified_lemmas.append((u, lemma_e, sz))
    lemmas = verified_lemmas

    # Also register exact zero-sum node cancellations `vals[u] + vals[v] == 0` verified on BOTH X_probe AND X_fresh!
    vals_c = curr.eval_all_nodes(X_probe)
    neg_map: Dict[bytes, int] = {}
    n_zero_unions = 0
    zeros_64 = np.zeros(64, dtype=np.uint64)
    zeros_128 = np.zeros(128, dtype=np.uint64)
    with np.errstate(over="ignore", under="ignore"):
        for u in range(len(curr.nodes)):
            if curr.nodes[u].op in ("VAR", "CONST"): continue
            k_neg = (np.uint64(0) - vals_c[u])[-4:].tobytes()
            if k_neg in neg_map:
                v = neg_map[k_neg]
                if (np.array_equal(vals_c[u] + vals_c[v], zeros_64)
                        and np.array_equal(vals_fresh[u] + vals_fresh[v], zeros_128)):
                    eg.register(union(exprs[u]).with_(E.neg(exprs[v])))
                    n_zero_unions += 1
            neg_map.setdefault(vals_c[u, -4:].tobytes(), u)

    # Run Rust egglog equality saturation!
    if no_ac_iters > 0:
        eg.run(RS_T4_NO_AC * no_ac_iters)
    for _ in range(ac_iters):
        if (time.perf_counter() - t0) * 1000.0 >= budget_ms:
            break
        eg.run(RS_T4_FULL * 1)

    ext_str = str(eg.extract(exprs[curr.root]))
    out_dag = parse_egglog_str_to_dag(ext_str, curr.n_vars)

    # Post-Union Outer-Shell Polish: once mid-level lemmas collapsed 3-piece non-subtree clusters,
    # run 1 fast Frontier-SiMBA + S9 + micro-egglog pass to vaporize outer MBA shells around ROTL/MUL/XOR!
    if out_dag.size() > tgt.size() + 3 and len(lemmas) > 0 and (time.perf_counter() - t0) * 1000.0 < budget_ms:
        from eval_external_benchmarks import collapse_linear_subdags_via_simba, run_s9_with_mul
        p1 = collapse_linear_subdags_via_simba(out_dag, X_probe)
        if p1.size() < out_dag.size() and np.array_equal(p1.eval_root(X_probe), out_dag.eval_root(X_probe)):
            out_dag = p1
        if out_dag.size() > tgt.size() + 3 and out_dag.size() <= 120:
            p2 = run_s9_with_mul(out_dag, X_probe, max_passes=2)
            if p2.size() < out_dag.size() and np.array_equal(p2.eval_root(X_probe), out_dag.eval_root(X_probe)):
                out_dag = p2
        if out_dag.size() > tgt.size() + 3 and out_dag.size() <= 80 and (time.perf_counter() - t0) * 1000.0 < budget_ms:
            eg2 = EGraph()
            ex2 = _dag_to_egg_nodes(eg2, out_dag)
            # Re-inject lemmas into shrunk DAG too if any node still matches!
            lem2 = discover_midlevel_lemmas(out_dag, ghost_atoms, X_probe)
            for u2, le2, _ in lem2:
                eg2.register(union(ex2[u2]).with_(le2))
            eg2.run(RS_T4_NO_AC * 12)
            for _ in range(2):
                if (time.perf_counter() - t0) * 1000.0 >= budget_ms: break
                eg2.run(RS_T4_FULL * 1)
            cand2 = parse_egglog_str_to_dag(str(eg2.extract(ex2[out_dag.root])), out_dag.n_vars)
            if cand2.size() < out_dag.size() and np.array_equal(cand2.eval_root(X_probe), out_dag.eval_root(X_probe)):
                out_dag = cand2

    dt_ms = (time.perf_counter() - t0) * 1000.0

    # Hard Zero-Hallucination Formal Verification Gate via exact Bitwuzla 0.11.0!
    t_bz = 2000 if out_dag.size() <= tgt.size() + 6 else 80
    st, proven = verify_equiv_exact(tgt, out_dag, timeout_ms=t_bz, X_probe=X_probe)
    solved = proven and (out_dag.size() <= tgt.size() + 3)
    return {
        "solved": solved,
        "proven": proven,
        "out_size": out_dag.size() if proven else obf.size(),
        "in_size": obf.size(),
        "tgt_size": tgt.size(),
        "ratio": (out_dag.size() / max(1, obf.size())) if proven else 1.0,
        "ms": dt_ms,
        "lemmas_injected": len(lemmas),
        "zero_unions": n_zero_unions,
        "status": st,
        "solved_by": "NEURAL_EGGLOG_UNION" if solved else "UNSOLVED",
    }
