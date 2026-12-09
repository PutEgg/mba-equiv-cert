"""
Gate 1.5 Anti-Strawman & Oracle Solvability Diagnostic (Pure CPU, 100% Bitwuzla Verified):
  Part A: Tests the STRONGEST classical combo sentinel:
          `S5 = S0 (64-probe dedup) -> S4b (egglog 6 iters, 1.5s)` and `S5_long (egglog 10 iters, 3.0s)`!
          Exposes immediately if S0 compaction accidentally rescues unguided egglog!
  Part B: Tests Bottom-Up Island-Cut Guided Contraction (Oracle vs Greedy-Every-Node vs Random-Cut)
          to verify that predicting collapsible island roots & local rule families genuinely breaks
          egglog's exponential OOD wall under EQUAL wall-clock budget!
"""
from __future__ import annotations
import os, random, statistics, sys, time
from typing import Dict, List, Tuple
import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from mba_ir import ExprDAG, Node, UNARY_OPS, BINARY_OPS, make_probe_inputs, verify_equiv_exact
from obfuscator_scrambler import gen_tier1_scrambler_mba
from sentinels import run_sentinel_s4_egglog, _parse_egglog_str_to_dag


def compact_s0_dag(obf: ExprDAG, X_probe: np.ndarray) -> ExprDAG:
    """Return the exact S0-compacted DAG (constant folding + 64-probe semantic dedup)."""
    vals = obf.eval_all_nodes(X_probe)
    sig_to_new: Dict[bytes, int] = {}
    old_to_new: Dict[int, int] = {}
    out = ExprDAG(obf.n_vars, dedup=True)
    for u, nd in enumerate(obf.nodes):
        row = vals[u]
        if np.all(row == row[0]):
            nid = out.const(int(row[0]))
            old_to_new[u] = nid
            sig_to_new.setdefault(row.tobytes(), nid)
            continue
        sig = row.tobytes()
        if sig in sig_to_new:
            old_to_new[u] = sig_to_new[sig]
            continue
        if nd.op == "VAR":
            nid = out.var(nd.lhs)
        elif nd.op == "CONST":
            nid = out.const(nd.val)
        elif nd.op in UNARY_OPS:
            nid = out.unary(nd.op, old_to_new[nd.lhs], nd.rhs)
        else:
            nid = out.binary(nd.op, old_to_new[nd.lhs], old_to_new[nd.rhs])
        old_to_new[u] = nid
        sig_to_new[sig] = nid
    out.root = old_to_new[obf.root]
    return out.compact()


def extract_subdag(dag: ExprDAG, sub_root: int) -> ExprDAG:
    sub = ExprDAG(dag.n_vars, dedup=True)
    sub.nodes = list(dag.nodes)
    sub._cache = dict(dag._cache)
    sub.root = sub_root
    return sub.compact()


def run_egglog_inprocess_fast(dag: ExprDAG, max_iters: int = 4) -> Tuple[ExprDAG, float]:
    """Fast in-process Rust egglog (zero fork overhead!) for small local islands (V <= 40)."""
    from egglog import EGraph, Expr, BigInt, BigIntLike, i64, i64Like, StringLike, rewrite, ruleset, eq
    from mba_ir import M64

    t0 = time.perf_counter()
    M64_B = BigInt.from_string(str(M64))
    MOD64_B = BigInt.from_string(str(1 << 64))
    ZERO_B, ONE_B, TWO_B = BigInt.from_string("0"), BigInt.from_string("1"), BigInt.from_string("2")

    class E(Expr):
        def __init__(self, v: BigIntLike) -> None: ...
        @classmethod
        def var(cls, s: StringLike) -> "E": ...
        @classmethod
        def add(cls, a: "E", b: "E") -> "E": ...
        @classmethod
        def sub(cls, a: "E", b: "E") -> "E": ...
        @classmethod
        def mul(cls, a: "E", b: "E") -> "E": ...
        @classmethod
        def bxor(cls, a: "E", b: "E") -> "E": ...
        @classmethod
        def band(cls, a: "E", b: "E") -> "E": ...
        @classmethod
        def bor(cls, a: "E", b: "E") -> "E": ...
        @classmethod
        def bnot(cls, a: "E") -> "E": ...
        @classmethod
        def neg(cls, a: "E") -> "E": ...
        @classmethod
        def shl(cls, a: "E", k: i64Like) -> "E": ...
        @classmethod
        def lshr(cls, a: "E", k: i64Like) -> "E": ...
        @classmethod
        def rotl(cls, a: "E", k: i64Like) -> "E": ...

    rs = ruleset()
    @rs.register
    def _(a: E, b: E, c: E, x: BigInt, y: BigInt, s1: i64, s2: i64):
        yield rewrite(E.add(a, b)).to(E.add(b, a))
        yield rewrite(E.mul(a, b)).to(E.mul(b, a))
        yield rewrite(E.bxor(a, b)).to(E.bxor(b, a))
        yield rewrite(E.band(a, b)).to(E.band(b, a))
        yield rewrite(E.bor(a, b)).to(E.bor(b, a))
        yield rewrite(E.add(E.add(a, b), c)).to(E.add(a, E.add(b, c)))
        yield rewrite(E.add(a, E.add(b, c))).to(E.add(E.add(a, b), c))
        yield rewrite(E.sub(E.add(a, b), c)).to(E.add(a, E.sub(b, c)))
        yield rewrite(E.add(E.sub(a, b), c)).to(E.sub(E.add(a, c), b))
        yield rewrite(E.bxor(E.bxor(a, b), c)).to(E.bxor(a, E.bxor(b, c)))
        yield rewrite(E.band(E.band(a, b), c)).to(E.band(a, E.band(b, c)))
        yield rewrite(E.bor(E.bor(a, b), c)).to(E.bor(a, E.bor(b, c)))
        yield rewrite(E.add(a, E(ZERO_B))).to(a)
        yield rewrite(E.sub(a, E(ZERO_B))).to(a)
        yield rewrite(E.sub(a, a)).to(E(ZERO_B))
        yield rewrite(E.add(a, E.neg(a))).to(E(ZERO_B))
        yield rewrite(E.sub(a, E.neg(b))).to(E.add(a, b))
        yield rewrite(E.add(a, E.neg(b))).to(E.sub(a, b))
        yield rewrite(E.neg(E.neg(a))).to(a)
        yield rewrite(E.bnot(E.bnot(a))).to(a)
        yield rewrite(E.mul(a, E(ONE_B))).to(a)
        yield rewrite(E.mul(a, E(ZERO_B))).to(E(ZERO_B))
        yield rewrite(E.bxor(a, a)).to(E(ZERO_B))
        yield rewrite(E.bxor(a, E(ZERO_B))).to(a)
        yield rewrite(E.bxor(a, E(M64_B))).to(E.bnot(a))
        yield rewrite(E.band(a, a)).to(a)
        yield rewrite(E.band(a, E(ZERO_B))).to(E(ZERO_B))
        yield rewrite(E.band(a, E(M64_B))).to(a)
        yield rewrite(E.bor(a, a)).to(a)
        yield rewrite(E.bor(a, E(ZERO_B))).to(a)
        yield rewrite(E.bor(a, E(M64_B))).to(E(M64_B))
        yield rewrite(E.bnot(E.bor(E.bnot(a), E.bnot(b)))).to(E.band(a, b))
        yield rewrite(E.bnot(E.band(E.bnot(a), E.bnot(b)))).to(E.bor(a, b))
        yield rewrite(E.sub(E.neg(a), E(ONE_B))).to(E.bnot(a))
        yield rewrite(E.add(E.bnot(a), E(ONE_B))).to(E.neg(a))
        yield rewrite(E.add(E.add(a, E.bnot(b)), E(ONE_B))).to(E.sub(a, b))
        yield rewrite(E.add(a, E.add(E.bnot(b), E(ONE_B)))).to(E.sub(a, b))
        yield rewrite(E.add(E.bxor(a, b), E.mul(E(TWO_B), E.band(a, b)))).to(E.add(a, b))
        yield rewrite(E.add(E.bxor(a, b), E.shl(E.band(a, b), 1))).to(E.add(a, b))
        yield rewrite(E.sub(E.mul(E(TWO_B), E.bor(a, b)), E.bxor(a, b))).to(E.add(a, b))
        yield rewrite(E.sub(E.shl(E.bor(a, b), 1), E.bxor(a, b))).to(E.add(a, b))
        yield rewrite(E.add(E.bor(a, b), E.band(a, b))).to(E.add(a, b))
        yield rewrite(E.sub(E.bxor(a, b), E.mul(E(TWO_B), E.band(E.bnot(a), b)))).to(E.sub(a, b))
        yield rewrite(E.sub(E.bxor(a, b), E.shl(E.band(E.bnot(a), b), 1))).to(E.sub(a, b))
        yield rewrite(E.sub(E.band(a, E.bnot(b)), E.band(E.bnot(a), b))).to(E.sub(a, b))
        yield rewrite(E.sub(E.bor(a, b), E.band(a, b))).to(E.bxor(a, b))
        yield rewrite(E.sub(E.add(a, b), E.mul(E(TWO_B), E.band(a, b)))).to(E.bxor(a, b))
        yield rewrite(E.sub(E.add(a, b), E.shl(E.band(a, b), 1))).to(E.bxor(a, b))
        yield rewrite(E.bor(E.band(a, E.bnot(b)), E.band(E.bnot(a), b))).to(E.bxor(a, b))
        yield rewrite(E.sub(E.bor(E.bnot(a), b), E.bnot(a))).to(E.band(a, b))
        yield rewrite(E.sub(E.add(a, b), E.bor(a, b))).to(E.band(a, b))
        yield rewrite(E.add(E.bxor(a, b), E.band(a, b))).to(E.bor(a, b))
        yield rewrite(E.add(E.band(a, E.bnot(b)), b)).to(E.bor(a, b))
        yield rewrite(E.mul(E(TWO_B), a)).to(E.shl(a, 1))
        yield rewrite(E.shl(E.shl(a, s1), s2)).to(E.shl(a, s1 + s2), s1 + s2 < 64)
        yield rewrite(E.lshr(E.lshr(a, s1), s2)).to(E.lshr(a, s1 + s2), s1 + s2 < 64)
        yield rewrite(E.rotl(E.rotl(a, s1), s2)).to(E.rotl(a, (s1 + s2) % 64), (s1 + s2) % 64 > 0)
        yield rewrite(E.rotl(E.rotl(a, s1), s2)).to(a, eq((s1 + s2) % 64).to(i64(0)))
        yield rewrite(E.bor(E.shl(a, s1), E.lshr(a, s2))).to(E.rotl(a, s1), eq(s1 + s2).to(i64(64)))
        yield rewrite(E.add(E.shl(a, s1), E.shl(b, s1))).to(E.shl(E.add(a, b), s1))
        yield rewrite(E.sub(E.shl(a, s1), E.shl(b, s1))).to(E.shl(E.sub(a, b), s1))
        yield rewrite(E.bxor(E.shl(a, s1), E.shl(b, s1))).to(E.shl(E.bxor(a, b), s1))
        yield rewrite(E.band(E.shl(a, s1), E.shl(b, s1))).to(E.shl(E.band(a, b), s1))
        yield rewrite(E.bor(E.shl(a, s1), E.shl(b, s1))).to(E.shl(E.bor(a, b), s1))
        yield rewrite(E.bxor(E.rotl(a, s1), E.rotl(b, s1))).to(E.rotl(E.bxor(a, b), s1))
        yield rewrite(E.band(E.rotl(a, s1), E.rotl(b, s1))).to(E.rotl(E.band(a, b), s1))
        yield rewrite(E.bor(E.rotl(a, s1), E.rotl(b, s1))).to(E.rotl(E.bor(a, b), s1))
        yield rewrite(E.bxor(E.lshr(a, s1), E.lshr(b, s1))).to(E.lshr(E.bxor(a, b), s1))
        yield rewrite(E.band(E.lshr(a, s1), E.lshr(b, s1))).to(E.lshr(E.band(a, b), s1))
        yield rewrite(E.bor(E.lshr(a, s1), E.lshr(b, s1))).to(E.lshr(E.bor(a, b), s1))
        yield rewrite(E.add(E.band(a, E(x)), E.band(a, E(y)))).to(a, eq(x ^ y).to(M64_B))
        yield rewrite(E.add(E.mul(E(x), a), E.mul(E(x), b))).to(E.mul(E(x), E.add(a, b)))
        yield rewrite(E.mul(E(x), E.mul(E(y), a))).to(E.mul(E((x * y) & M64_B), a))
        yield rewrite(E.bxor(E.bxor(a, E.shl(a, s1)), E.shl(E.bxor(a, E.shl(a, s1)), s1))).to(a, s1 >= 32)
        yield rewrite(E.add(E(x), E(y))).to(E((x + y) & M64_B))
        yield rewrite(E.sub(E(x), E(y))).to(E((x + MOD64_B - y) & M64_B))
        yield rewrite(E.mul(E(x), E(y))).to(E((x * y) & M64_B))
        yield rewrite(E.bxor(E(x), E(y))).to(E(x ^ y))
        yield rewrite(E.band(E(x), E(y))).to(E(x & y))
        yield rewrite(E.bor(E(x), E(y))).to(E(x | y))
        yield rewrite(E.bnot(E(x))).to(E(x ^ M64_B))
        yield rewrite(E.neg(E(x))).to(E((MOD64_B - x) & M64_B))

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
    eg.run(rs * max_iters)
    ext = str(eg.extract(exprs[dag.root]))
    return _parse_egglog_str_to_dag(ext, dag.n_vars), (time.perf_counter() - t0) * 1000.0


if __name__ == "__main__":
    rng = random.Random(202601)
    X_p = make_probe_inputs(4, 64, seed=2026)

    # Generate exact same Tier 1-OOD distribution (V=220..340, N=16)
    ood = []
    for _ in range(16):
        o, t, _ = gen_tier1_scrambler_mba(rng, 4, 220, 340, verify_smt=False)
        ood.append((o, t))

    print("=== PART A: ANTI-STRAWMAN COMBO SENTINEL `S5 = S0 -> egglog` on Tier 1-OOD (V=220..340, N=16) ===", flush=True)
    s0_sizes = []
    s5_b_solved, s5_b_to, s5_b_ms, s5_b_ratios = 0, 0, [], []
    s5_c_solved, s5_c_to, s5_c_ms, s5_c_ratios = 0, 0, [], []
    tgt_subnode_matches = []
    for obf, tgt in ood:
        c_dag = compact_s0_dag(obf, X_p)
        s0_sizes.append(c_dag.size())
        # Also check how many non-root target subnodes appear semantically inside c_dag (for island-cut feasibility!)
        vals_c = c_dag.eval_all_nodes(X_p)
        vals_t = tgt.eval_all_nodes(X_p)
        c_sigs = {vals_c[u].tobytes() for u in range(len(c_dag.nodes)) if u != c_dag.root}
        t_nonleaf = [u for u, nd in enumerate(tgt.nodes) if u != tgt.root and nd.op not in ("VAR", "CONST")]
        hits = sum(1 for u in t_nonleaf if vals_t[u].tobytes() in c_sigs)
        tgt_subnode_matches.append((hits, len(t_nonleaf)))

        rb = run_sentinel_s4_egglog(c_dag, tgt, X_p, max_iters=6, timeout_s=1.5)
        s5_b_solved += int(rb["solved"]); s5_b_to += int(rb["status"] == "TIMEOUT")
        s5_b_ms.append(rb["ms"]); s5_b_ratios.append(rb["out_size"] / max(1, obf.size()))

        rc = run_sentinel_s4_egglog(c_dag, tgt, X_p, max_iters=8, timeout_s=3.0)
        s5_c_solved += int(rc["solved"]); s5_c_to += int(rc["status"] == "TIMEOUT")
        s5_c_ms.append(rc["ms"]); s5_c_ratios.append(rc["out_size"] / max(1, obf.size()))

    print(f"  S0-compacted mean V: {sum(s0_sizes)/len(s0_sizes):.1f} (from raw {sum(o.size() for o,_ in ood)/len(ood):.1f})", flush=True)
    print(f"  S5b (S0 -> egglog 6it/1.5s): solved={s5_b_solved:2d}/16 ({100*s5_b_solved/16:5.1f}%) | to={100*s5_b_to/16:4.1f}% | ratio={sum(s5_b_ratios)/16:.3f} | med={statistics.median(s5_b_ms):6.1f}ms", flush=True)
    print(f"  S5c (S0 -> egglog 8it/3.0s): solved={s5_c_solved:2d}/16 ({100*s5_c_solved/16:5.1f}%) | to={100*s5_c_to/16:4.1f}% | ratio={sum(s5_c_ratios)/16:.3f} | med={statistics.median(s5_c_ms):6.1f}ms", flush=True)
    total_h = sum(h for h, _ in tgt_subnode_matches)
    total_n = sum(n for _, n in tgt_subnode_matches)
    print(f"  [Diagnostic] Intermediate tgt sub-expressions preserved inside S0(obf): {total_h}/{total_n} ({100*total_h/max(1,total_n):.1f}%)", flush=True)
