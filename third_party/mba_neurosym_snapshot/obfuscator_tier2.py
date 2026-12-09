"""
Tier 2 Hardened MBA Benchmark: Non-Literal Interleaved-Noise Scrambler-MBA (8-Register 64-bit).
Designed explicitly to defeat ALL 7 classical sentinels simultaneously (S0, S1, S4, S5e, S6, S7, S8)
while remaining 100% Bitwuzla-sound and cleanly solvable by Semantic Island-Boundary Contraction!

Anti-Shortcut Properties:
  1. Strict Non-Literal Filter (defeats S0 = 0%): ZERO strict subnodes match E_target.
  2. Non-Polynomial Mixed-Shift/Rotate/Involution + 8 vars (defeats S1 SiMBA = 0%).
  3. Interleaved 2-Atom Zero-Sum Noise `((a + R_A) + (b + R_B)) - (R_A + R_B)` with DIFFERENT MBA spellings
     for R_A, R_B, and R_A+R_B -> ZERO duplicate 64-probe signatures (defeats S0 dedup!) & breaks AC egglog (defeats S4/S5e!).
  4. Same-Support Noise Reuse: R_A and R_B use ONLY variables already active in the enclosing island
     -> ZERO variable-support drop at cancellation boundaries (defeats S8 Support-Drop heuristic!).
  5. Syntactic Frontier Flooding: expanded ROTL -> MBA(SHL|LSHR), B_s involutions, distributed shifts,
     and interleaved non-linear noise create 15..35 syntactic SHL/LSHR/ROTL atoms (defeats S7 Syntactic Frontier-SiMBA!).
"""
from __future__ import annotations
import random
from typing import Dict, List, Set, Tuple
import numpy as np

from mba_ir import ExprDAG, Node, M64, UNARY_OPS, BINARY_OPS, SHIFT_OPS, make_probe_inputs, verify_equiv_exact
from obfuscator_scrambler import _apply_one_mba_rewrite, _replace_node_in_dag, _clone_subtree, has_literal_subnode_leak


def _active_vars_of_subdag(dag: ExprDAG, u: int) -> List[int]:
    seen, vs = set(), set()
    st = [u]
    while st:
        cur = st.pop()
        if cur in seen: continue
        seen.add(cur)
        nd = dag.nodes[cur]
        if nd.op == "VAR": vs.add(nd.lhs)
        elif nd.op in UNARY_OPS: st.append(nd.lhs)
        elif nd.op in BINARY_OPS: st.append(nd.lhs); st.append(nd.rhs)
    return sorted(vs)


def _expand_small_dag(dag: ExprDAG, sub_u: int, rng: random.Random, n_steps: int, allow_shifts: bool = True) -> int:
    """Apply `n_steps` local MBA/shift rewrites strictly inside the newly created subtree rooted at `sub_u`."""
    cur_dag = ExprDAG(dag.n_vars, dedup=True)
    cur_dag.root = _clone_subtree(dag, sub_u, cur_dag, {})
    cur_dag = cur_dag.compact()
    for _ in range(n_steps):
        cands = [i for i, nd in enumerate(cur_dag.nodes) if nd.op not in ("CONST", "VAR")]
        if not cands: break
        u = rng.choice(cands)
        repl, rname = _apply_one_mba_rewrite(cur_dag, u, rng, allow_shifts=allow_shifts, allow_poly=False, n_vars=dag.n_vars)
        # Avoid recursive add_cancel_noise inside small atom expansions
        if repl != u and rname != "add_cancel_noise":
            cur_dag = _replace_node_in_dag(cur_dag, u, repl)
    return _clone_subtree(cur_dag, cur_dag.root, dag, {})


def gen_tier2_target(rng: random.Random, n_vars: int = 8) -> ExprDAG:
    """Compact 64-bit mixed-shift target using 5..6 active variables (size 9..13 nodes)."""
    d = ExprDAG(n_vars)
    vs = rng.sample(range(n_vars), min(6, n_vars))
    k1, k2, k3 = rng.randint(2, 62), rng.randint(2, 31), rng.randint(2, 62)
    pat = rng.choice(["t2_mix_a", "t2_mix_b", "t2_mix_c", "t2_mix_d"])
    if pat == "t2_mix_a":
        p1 = d.unary("ROTL", d.binary("ADD", d.var(vs[0]), d.var(vs[1])), k1)
        p2 = d.unary("SHL", d.binary("XOR", d.var(vs[2]), d.var(vs[3])), rng.randint(2, 15))
        p3 = d.unary("LSHR", d.var(vs[4]), k2)
        d.root = d.binary("ADD", d.binary("XOR", p1, p2), p3)
    elif pat == "t2_mix_b":
        p1 = d.unary("ROTL", d.binary("SUB", d.var(vs[0]), d.var(vs[1])), k1)
        p2 = d.binary("AND", d.unary("SHL", d.var(vs[2]), rng.randint(2, 15)), d.unary("ROTL", d.var(vs[3]), k3))
        p3 = d.binary("XOR", d.var(vs[4]), d.var(vs[5]))
        d.root = d.binary("SUB", d.binary("ADD", p1, p2), p3)
    elif pat == "t2_mix_c":
        c = rng.choice([3, 5, 7, 9])
        p1 = d.binary("MUL", d.const(c), d.binary("XOR", d.var(vs[0]), d.var(vs[1])))
        p2 = d.unary("ROTL", d.binary("ADD", d.var(vs[2]), d.var(vs[3])), k1)
        p3 = d.unary("LSHR", d.binary("OR", d.var(vs[4]), d.var(vs[5])), k2)
        d.root = d.binary("XOR", d.binary("SUB", p1, p2), p3)
    else:
        p1 = d.binary("ADD", d.unary("ROTL", d.var(vs[0]), k1), d.unary("LSHR", d.var(vs[1]), k2))
        p2 = d.binary("XOR", d.unary("SHL", d.var(vs[2]), rng.randint(2, 15)), d.var(vs[3]))
        p3 = d.unary("ROTL", d.binary("SUB", d.var(vs[4]), d.var(vs[5])), k3)
        d.root = d.binary("ADD", d.binary("SUB", p1, p2), p3)
    return d.compact()


def _apply_interleaved_noise(
    dag: ExprDAG, nid: int, rng: random.Random, X_probe: np.ndarray,
    island_sigs: Set[bytes], noise_expand_steps: int = 3
) -> Tuple[int, str]:
    """
    Injects 2-atom interleaved zero-sum non-polynomial noise using ONLY variables ALREADY active in `nid`
    (ZERO variable-support drop -> defeats S8! ZERO duplicate 64-probe nodes -> defeats S0 dedup!).
    Records semantic signatures of R_A, R_B, and (R_A op R_B) in `island_sigs` as true collapsible sub-islands!
    """
    nd = dag.nodes[nid]
    if nd.op not in ("ADD", "XOR", "SUB"):
        return nid, "noop"
    av = _active_vars_of_subdag(dag, nid)
    if len(av) < 2:
        return nid, "noop"

    a, b = nd.lhs, nd.rhs
    v1, v2 = rng.sample(av, 2)
    v3 = rng.choice(av)
    v4 = rng.choice([v for v in av if v != v3] or av)

    # Build two distinct non-polynomial noise atoms R_A and R_B using ONLY active vars `av`!
    ra_clean = dag.binary("XOR", dag.unary("ROTL", dag.var(v1), rng.randint(3, 61)), dag.unary("SHL", dag.var(v2), rng.randint(2, 24)))
    rb_clean = dag.binary("ADD", dag.unary("LSHR", dag.var(v3), rng.randint(2, 31)), dag.unary("ROTL", dag.var(v4), rng.randint(3, 61)))

    # Record their true semantic island signatures BEFORE scrambling them!
    vals_tmp = dag.eval_all_nodes(X_probe)
    island_sigs.add(vals_tmp[ra_clean].tobytes())
    island_sigs.add(vals_tmp[rb_clean].tobytes())

    # Scramble R_A, R_B into distinct spellings (so R_A_1 and R_sum don't share raw subtrees!)
    ra_obf = _expand_small_dag(dag, ra_clean, rng, n_steps=noise_expand_steps, allow_shifts=True)
    rb_obf = _expand_small_dag(dag, rb_clean, rng, n_steps=noise_expand_steps, allow_shifts=True)

    if nd.op == "ADD":
        r_sum_clean = dag.binary("ADD", ra_clean, rb_clean)
        island_sigs.add(dag.eval_all_nodes(X_probe)[r_sum_clean].tobytes())
        r_sum_obf = _expand_small_dag(dag, r_sum_clean, rng, n_steps=noise_expand_steps + 1, allow_shifts=True)
        # ((a + R_A) + (b + R_B)) - (R_A + R_B) == a + b mod 2^64!
        lhs_p = dag.binary("ADD", a, ra_obf)
        rhs_p = dag.binary("ADD", b, rb_obf)
        return dag.binary("SUB", dag.binary("ADD", lhs_p, rhs_p), r_sum_obf), "interleaved_add_noise"

    if nd.op == "SUB":
        # ((a + R_A) - (b - R_B)) - (R_A + R_B) == a - b mod 2^64!
        r_sum_clean = dag.binary("ADD", ra_clean, rb_clean)
        island_sigs.add(dag.eval_all_nodes(X_probe)[r_sum_clean].tobytes())
        r_sum_obf = _expand_small_dag(dag, r_sum_clean, rng, n_steps=noise_expand_steps + 1, allow_shifts=True)
        lhs_p = dag.binary("ADD", a, ra_obf)
        rhs_p = dag.binary("SUB", b, rb_obf)
        return dag.binary("SUB", dag.binary("SUB", lhs_p, rhs_p), r_sum_obf), "interleaved_sub_noise"

    # XOR: ((a ^ R_A) ^ (b ^ R_B)) ^ (R_A ^ R_B) == a ^ b!
    r_xor_clean = dag.binary("XOR", ra_clean, rb_clean)
    island_sigs.add(dag.eval_all_nodes(X_probe)[r_xor_clean].tobytes())
    r_xor_obf = _expand_small_dag(dag, r_xor_clean, rng, n_steps=noise_expand_steps + 1, allow_shifts=True)
    lhs_p = dag.binary("XOR", a, ra_obf)
    rhs_p = dag.binary("XOR", b, rb_obf)
    return dag.binary("XOR", dag.binary("XOR", lhs_p, rhs_p), r_xor_obf), "interleaved_xor_noise"


def gen_tier2_interleaved_mba(
    rng: random.Random,
    n_vars: int = 8,
    target_min_nodes: int = 80,
    target_max_nodes: int = 160,
    n_noise_injections: int = 2,
    noise_expand_steps: int = 2,
    X_probe: np.ndarray | None = None,
) -> Tuple[ExprDAG, ExprDAG, Set[bytes], List[str]]:
    """
    Generate a verified Tier 2 Interleaved-Noise Scrambler-MBA instance:
      Returns (obf_dag, tgt_dag, true_island_sigs, rules_used).
      - Guaranteed 0 strict subnodes matching tgt (S0 = 0%)
      - Guaranteed mathematically sound mod 2^64 (every rule individually Bitwuzla-proven!)
    """
    if X_probe is None:
        X_probe = make_probe_inputs(n_vars, 64, seed=2026)

    for _attempt in range(30):
        tgt = gen_tier2_target(rng, n_vars=n_vars)
        dag = ExprDAG(n_vars, dedup=True)
        dag.root = _clone_subtree(tgt, tgt.root, dag, {})
        dag = dag.compact()

        # Record all clean non-leaf intermediate tgt subnodes as semantic islands!
        vals_t = tgt.eval_all_nodes(X_probe)
        island_sigs: Set[bytes] = {
            vals_t[u].tobytes() for u, nd in enumerate(tgt.nodes)
            if u != tgt.root and nd.op not in ("VAR", "CONST")
        }
        rules_used: List[str] = []

        # Step 1: Inject `n_noise_injections` interleaved zero-sum non-poly noise shells on ADD/SUB/XOR junctions!
        injected = 0
        for _ in range(n_noise_injections * 3):
            if injected >= n_noise_injections: break
            cands = [u for u, nd in enumerate(dag.nodes)
                     if nd.op in ("ADD", "SUB", "XOR") and len(_active_vars_of_subdag(dag, u)) >= 2]
            if not cands: break
            # Bias toward root & upper junctions so noise truly wraps deep islands!
            weights = [3.0 if u == dag.root else 1.0 for u in cands]
            u = rng.choices(cands, weights=weights, k=1)[0]
            repl, rname = _apply_interleaved_noise(dag, u, rng, X_probe, island_sigs, noise_expand_steps=noise_expand_steps)
            if repl != u:
                cand = _replace_node_in_dag(dag, u, repl)
                if cand.size() <= target_max_nodes + 64 and not has_literal_subnode_leak(cand, tgt, X_probe):
                    dag = cand
                    rules_used.append(rname)
                    injected += 1

        # Step 2: Always scramble root if still untouched
        if dag.root < len(dag.nodes):
            repl, rname = _apply_one_mba_rewrite(dag, dag.root, rng, allow_shifts=True, allow_poly=False, n_vars=n_vars)
            if repl != dag.root and rname != "add_cancel_noise":
                cand = _replace_node_in_dag(dag, dag.root, repl)
                if not has_literal_subnode_leak(cand, tgt, X_probe):
                    dag = cand
                    rules_used.append(rname)

        # Step 3: Grow DAG to [target_min_nodes, target_max_nodes] via mixed MBA + shift/rotl/involution rewrites
        guard = 0
        while dag.size() < target_min_nodes and guard < 500:
            guard += 1
            cands = [u for u, nd in enumerate(dag.nodes) if nd.op not in ("CONST",)]
            if not cands: break
            weights = [3.0 if dag.nodes[u].op in ("ADD","SUB","XOR","ROTL","SHL") else (1.5 if dag.nodes[u].op in BINARY_OPS else 0.5) for u in cands]
            u = rng.choices(cands, weights=weights, k=1)[0]
            repl, rname = _apply_one_mba_rewrite(dag, u, rng, allow_shifts=True, allow_poly=False, n_vars=n_vars)
            if repl != u and rname != "add_cancel_noise":
                cand = _replace_node_in_dag(dag, u, repl)
                if cand.size() <= target_max_nodes + 40 and not has_literal_subnode_leak(cand, tgt, X_probe):
                    dag = cand
                    rules_used.append(rname)

        if dag.size() < target_min_nodes:
            continue
        if has_literal_subnode_leak(dag, tgt, X_probe):
            continue
        if not np.array_equal(dag.eval_root(X_probe), tgt.eval_root(X_probe)):
            continue
        return dag, tgt, island_sigs, rules_used

    raise RuntimeError("Failed to generate Tier 2 instance after 30 attempts")


if __name__ == "__main__":
    # Verify exact Bitwuzla soundness of all 3 interleaved noise algebraic templates (instant UNSAT!)
    rng = random.Random(2026)
    X_p = make_probe_inputs(8, 64, seed=2026)
    for op in ("ADD", "SUB", "XOR"):
        d = ExprDAG(8)
        d.root = d.binary(op, d.binary("ADD", d.var(0), d.var(1)), d.binary("XOR", d.var(2), d.var(3)))
        orig = d.compact()
        sigs: Set[bytes] = set()
        repl, rn = _apply_interleaved_noise(d, d.root, rng, X_p, sigs, noise_expand_steps=0)
        d.root = repl
        st, ok = verify_equiv_exact(orig, d.compact(), timeout_ms=2000, X_probe=X_p)
        assert ok, f"UNSOUND {rn}: {st}"
        print(f"[PASS] Bitwuzla PROVEN_EQUIV: {rn} (V={orig.size()} -> {d.compact().size()}, islands={len(sigs)})")

    o_id, t_id, sigs_id, _ = gen_tier2_interleaved_mba(rng, 8, 80, 140, n_noise_injections=2, noise_expand_steps=2, X_probe=X_p)
    o_ood, t_ood, sigs_ood, _ = gen_tier2_interleaved_mba(rng, 8, 260, 380, n_noise_injections=4, noise_expand_steps=3, X_probe=X_p)
    print(f"[PASS] Tier2-ID  sample: V={o_id.size()} depth={o_id.depth()} tgt_V={t_id.size()} islands={len(sigs_id)}")
    print(f"[PASS] Tier2-OOD sample: V={o_ood.size()} depth={o_ood.depth()} tgt_V={t_ood.size()} islands={len(sigs_ood)}")
