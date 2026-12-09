"""
Tier 0 (Classical Linear/Poly MBA Anchor) & Tier 1 (Scrambler/SaMBA-Style Non-Literal Deep Mixed-Shift MBA)
Sound 64-bit Obfuscator with Strict Non-Literal Filter (S0=0%) & Exact Bitwuzla Verification!
"""
from __future__ import annotations
import random
from typing import Dict, List, Optional, Tuple
import numpy as np
from mba_ir import ExprDAG, Node, M64, UNARY_OPS, BINARY_OPS, SHIFT_OPS, make_probe_inputs, verify_equiv_exact

def modinv64(c_odd: int) -> int:
    assert c_odd & 1 == 1
    return pow(c_odd & M64, -1, 1 << 64)

# ==============================================================================
# TIER 0: CLASSICAL LINEAR & POLY MBA ANCHOR (MUST BE ~100% SOLVED BY SENTINEL S1!)
# ==============================================================================
def gen_tier0_linear_mba(rng: random.Random, n_vars: int = 4, depth: int = 3) -> Tuple[ExprDAG, ExprDAG]:
    """Generate classic linear MBA (only ADD, SUB, MUL-const, XOR, AND, OR, NOT) -> S1 SiMBA must solve 100%!"""
    # Ground truth: simple linear combination of 2-3 vars (e.g. a + b, a - b, a ^ b, 2*a + b - c)
    tgt = ExprDAG(n_vars)
    v0, v1, v2 = rng.sample(range(n_vars), 3)
    kind = rng.choice(["add", "sub", "xor", "and", "or", "lin3"])
    if kind == "add":   tgt.root = tgt.binary("ADD", tgt.var(v0), tgt.var(v1))
    elif kind == "sub": tgt.root = tgt.binary("SUB", tgt.var(v0), tgt.var(v1))
    elif kind == "xor": tgt.root = tgt.binary("XOR", tgt.var(v0), tgt.var(v1))
    elif kind == "and": tgt.root = tgt.binary("AND", tgt.var(v0), tgt.var(v1))
    elif kind == "or":  tgt.root = tgt.binary("OR",  tgt.var(v0), tgt.var(v1))
    else:
        t1 = tgt.binary("ADD", tgt.var(v0), tgt.var(v1))
        tgt.root = tgt.binary("SUB", t1, tgt.var(v2))

    # Expand via purely linear-MBA rewrites (NO shifts/rotates, NO var*var)
    obf = _expand_linear_only(tgt, rng, n_rewrites=depth * 3)
    return obf.compact(), tgt.compact()

def _clone_subtree(src: ExprDAG, nid: int, dst: ExprDAG, memo: Dict[int, int]) -> int:
    if nid in memo: return memo[nid]
    nd = src.nodes[nid]
    if nd.op == "VAR": res = dst.var(nd.lhs)
    elif nd.op == "CONST": res = dst.const(nd.val)
    elif nd.op in UNARY_OPS:
        res = dst.unary(nd.op, _clone_subtree(src, nd.lhs, dst, memo), nd.rhs)
    else:
        res = dst.binary(nd.op, _clone_subtree(src, nd.lhs, dst, memo), _clone_subtree(src, nd.rhs, dst, memo))
    memo[nid] = res
    return res

def _apply_one_mba_rewrite(dag: ExprDAG, nid: int, rng: random.Random, allow_shifts: bool, allow_poly: bool,
                           n_vars: int) -> Tuple[int, str]:
    """Return (new_nid, rule_name) mathematically equivalent mod 2^64 to `nid` inside `dag`."""
    nd = dag.nodes[nid]
    op = nd.op
    a, b = nd.lhs, nd.rhs

    if op == "ADD":
        choices = ["add_xor_and", "add_or_xor", "add_or_and", "add_sub_neg"]
        if allow_shifts:
            choices.extend(["add_xor_shl_and", "add_shl_or_xor", "add_cancel_noise"])
        if allow_poly:
            choices.append("add_affine_wrap")
        r = rng.choice(choices)
        if r == "add_xor_and":
            return dag.binary("ADD", dag.binary("XOR", a, b), dag.binary("MUL", dag.const(2), dag.binary("AND", a, b))), r
        if r == "add_or_xor":
            return dag.binary("SUB", dag.binary("MUL", dag.const(2), dag.binary("OR", a, b)), dag.binary("XOR", a, b)), r
        if r == "add_or_and":
            return dag.binary("ADD", dag.binary("OR", a, b), dag.binary("AND", a, b)), r
        if r == "add_sub_neg":
            return dag.binary("SUB", a, dag.unary("NEG", b)), r
        if r == "add_xor_shl_and":
            return dag.binary("ADD", dag.binary("XOR", a, b), dag.unary("SHL", dag.binary("AND", a, b), 1)), r
        if r == "add_shl_or_xor":
            return dag.binary("SUB", dag.unary("SHL", dag.binary("OR", a, b), 1), dag.binary("XOR", a, b)), r
        if r == "add_affine_wrap":
            c = (rng.randint(1, 50) * 2 + 1) & M64
            ci = modinv64(c)
            inner = dag.binary("ADD", dag.binary("MUL", dag.const(c), a), dag.binary("MUL", dag.const(c), b))
            return dag.binary("MUL", dag.const(ci), inner), r
        if r == "add_cancel_noise":
            # Cross-subtree reassociated non-polynomial noise cancellation: ((a + R_1) + b) - R_2 where R_1 == R_2!
            vi, vj = rng.sample(range(n_vars), 2)
            k1 = rng.randint(1, 63)
            r_base = dag.unary("ROTL", dag.var(vi), k1)
            r_extra = dag.unary("SHL", dag.var(vj), rng.randint(1, 31))
            # Two DIFFERENT MBA spellings of R = r_base ^ r_extra!
            r1 = dag.binary("SUB", dag.binary("OR", r_base, r_extra), dag.binary("AND", r_base, r_extra))
            r2 = dag.binary("SUB", dag.binary("ADD", r_base, r_extra), dag.unary("SHL", dag.binary("AND", r_base, r_extra), 1))
            return dag.binary("SUB", dag.binary("ADD", dag.binary("ADD", a, r1), b), r2), r

    if op == "SUB":
        choices = ["sub_xor_andnot", "sub_andnot_split", "sub_add_not1"]
        if allow_shifts:
            choices.append("sub_xor_shl_andnot")
        r = rng.choice(choices)
        if r == "sub_xor_andnot":
            return dag.binary("SUB", dag.binary("XOR", a, b), dag.binary("MUL", dag.const(2), dag.binary("AND", dag.unary("NOT", a), b))), r
        if r == "sub_xor_shl_andnot":
            return dag.binary("SUB", dag.binary("XOR", a, b), dag.unary("SHL", dag.binary("AND", dag.unary("NOT", a), b), 1)), r
        if r == "sub_andnot_split":
            return dag.binary("SUB", dag.binary("AND", a, dag.unary("NOT", b)), dag.binary("AND", dag.unary("NOT", a), b)), r
        if r == "sub_add_not1":
            return dag.binary("ADD", dag.binary("ADD", a, dag.unary("NOT", b)), dag.const(1)), r

    if op == "XOR":
        choices = ["xor_or_sub_and", "xor_add_sub_2and", "xor_andnot_or"]
        if allow_shifts:
            choices.extend(["xor_add_sub_shl_and", "xor_involution_wrap"])
        r = rng.choice(choices)
        if r == "xor_or_sub_and":
            return dag.binary("SUB", dag.binary("OR", a, b), dag.binary("AND", a, b)), r
        if r == "xor_add_sub_2and":
            return dag.binary("SUB", dag.binary("ADD", a, b), dag.binary("MUL", dag.const(2), dag.binary("AND", a, b))), r
        if r == "xor_add_sub_shl_and":
            return dag.binary("SUB", dag.binary("ADD", a, b), dag.unary("SHL", dag.binary("AND", a, b), 1)), r
        if r == "xor_andnot_or":
            return dag.binary("OR", dag.binary("AND", a, dag.unary("NOT", b)), dag.binary("AND", dag.unary("NOT", a), b)), r
        if r == "xor_involution_wrap":
            # Non-polynomial bitwise involution B_s(x) = x ^ SHL(x, s) for s >= 32 (B_s(B_s(x)) == x!)
            # Since B_s is linear over XOR: a ^ b == B_s(B_s(a) ^ B_s(b)), expand outer B_s via MBA!
            s = rng.randint(32, 62)
            ba = dag.binary("XOR", a, dag.unary("SHL", a, s))
            bb = dag.binary("XOR", b, dag.unary("SHL", b, s))
            u = dag.binary("XOR", ba, bb)
            us = dag.unary("SHL", u, s)
            # Expand u ^ us into (u + us) - SHL(u & us, 1) so no child == a ^ b!
            return dag.binary("SUB", dag.binary("ADD", u, us), dag.unary("SHL", dag.binary("AND", u, us), 1)), r

    if op == "AND":
        r = rng.choice(["and_ornot_sub_not", "and_add_sub_or", "and_demorgan"])
        if r == "and_ornot_sub_not":
            return dag.binary("SUB", dag.binary("OR", dag.unary("NOT", a), b), dag.unary("NOT", a)), r
        if r == "and_add_sub_or":
            return dag.binary("SUB", dag.binary("ADD", a, b), dag.binary("OR", a, b)), r
        if r == "and_demorgan":
            return dag.unary("NOT", dag.binary("OR", dag.unary("NOT", a), dag.unary("NOT", b))), r

    if op == "OR":
        r = rng.choice(["or_xor_add_and", "or_andnot_add_b", "or_demorgan"])
        if r == "or_xor_add_and":
            return dag.binary("ADD", dag.binary("XOR", a, b), dag.binary("AND", a, b)), r
        if r == "or_andnot_add_b":
            return dag.binary("ADD", dag.binary("AND", a, dag.unary("NOT", b)), b), r
        if r == "or_demorgan":
            return dag.unary("NOT", dag.binary("AND", dag.unary("NOT", a), dag.unary("NOT", b))), r

    if op == "NOT":
        r = rng.choice(["not_neg_sub1", "not_xor_m1"])
        if r == "not_neg_sub1": return dag.binary("SUB", dag.unary("NEG", a), dag.const(1)), r
        return dag.binary("XOR", a, dag.const(M64)), r

    if op == "NEG":
        return dag.binary("ADD", dag.unary("NOT", a), dag.const(1)), "neg_not_add1"

    if op == "SHL" and allow_shifts:
        k = b
        ch = dag.nodes[a]
        choices = []
        if ch.op in ("ADD", "SUB", "XOR", "AND", "OR"): choices.append("shl_dist")
        if k >= 2: choices.append("shl_split")
        choices.append("shl_mul_pow2")
        r = rng.choice(choices)
        if r == "shl_dist":
            return dag.binary(ch.op, dag.unary("SHL", ch.lhs, k), dag.unary("SHL", ch.rhs, k)), r
        if r == "shl_split":
            k1 = rng.randint(1, k - 1)
            return dag.unary("SHL", dag.unary("SHL", a, k1), k - k1), r
        return dag.binary("MUL", a, dag.const(1 << k)), r

    if op == "ROTL" and allow_shifts:
        k = b
        ch = dag.nodes[a]
        choices = ["rotl_split", "rotl_to_shl_lshr"]
        if ch.op in ("XOR", "AND", "OR"): choices.append("rotl_dist")
        r = rng.choice(choices)
        if r == "rotl_dist":
            return dag.binary(ch.op, dag.unary("ROTL", ch.lhs, k), dag.unary("ROTL", ch.rhs, k)), r
        if r == "rotl_split":
            k1 = rng.randint(1, 63)
            k2 = (k - k1) % 64
            if k2 == 0: k1 = (k1 % 63) + 1; k2 = (k - k1) % 64
            return dag.unary("ROTL", dag.unary("ROTL", a, k1), k2), r
        # ROTL(a, k) == SHL(a, k) | LSHR(a, 64-k) -> immediately expands ROTL into mixed SHL/LSHR/OR!
        return dag.binary("OR", dag.unary("SHL", a, k), dag.unary("LSHR", a, 64 - k)), r

    if op == "LSHR" and allow_shifts:
        k = b
        ch = dag.nodes[a]
        choices = []
        if ch.op in ("XOR", "AND", "OR"): choices.append("lshr_dist")
        if k >= 2: choices.append("lshr_split")
        if choices:
            r = rng.choice(choices)
            if r == "lshr_dist":
                return dag.binary(ch.op, dag.unary("LSHR", ch.lhs, k), dag.unary("LSHR", ch.rhs, k)), r
            k1 = rng.randint(1, k - 1)
            return dag.unary("LSHR", dag.unary("LSHR", a, k1), k - k1), r

    if op == "VAR" and allow_shifts:
        # Bit-slice split: x == (x & M) + (x & ~M) (zero literal child == x!)
        mask = rng.getrandbits(64)
        if mask in (0, M64): mask = 0x0F0F0F0F0F0F0F0F
        return dag.binary("ADD", dag.binary("AND", nid, dag.const(mask)), dag.binary("AND", nid, dag.const(M64 ^ mask))), "var_bitslice"

    return nid, "noop"

def _replace_node_in_dag(dag: ExprDAG, target_id: int, repl_id: int) -> ExprDAG:
    """Rebuild DAG substituting every reference to `target_id` with `repl_id`."""
    out = ExprDAG(dag.n_vars, dedup=dag.dedup)
    # Build mapping bottom-up; note repl_id may already depend on nodes < target_id or new nodes added after target_id
    # Easiest exact approach: copy all nodes, remapping edges pointing to target_id -> repl_id!
    # Wait: if repl_id depends on target_id (like var_bitslice!), only parents of target_id (NOT descendants of repl_id!)
    # should point to repl_id! Compute ancestors of repl_id first so we don't create cycles!
    repl_deps = set()
    st = [repl_id]
    while st:
        u = st.pop()
        if u in repl_deps: continue
        repl_deps.add(u)
        nd = dag.nodes[u]
        if nd.op in UNARY_OPS: st.append(nd.lhs)
        elif nd.op in BINARY_OPS: st.append(nd.lhs); st.append(nd.rhs)

    memo: Dict[Tuple[int, bool], int] = {}
    def rec(u: int, allow_sub: bool) -> int:
        if allow_sub and u == target_id:
            return rec(repl_id, False)
        key = (u, allow_sub)
        if key in memo: return memo[key]
        nd = dag.nodes[u]
        if nd.op == "VAR": res = out.var(nd.lhs)
        elif nd.op == "CONST": res = out.const(nd.val)
        elif nd.op in UNARY_OPS:
            res = out.unary(nd.op, rec(nd.lhs, allow_sub), nd.rhs)
        else:
            res = out.binary(nd.op, rec(nd.lhs, allow_sub), rec(nd.rhs, allow_sub))
        memo[key] = res
        return res

    out.root = rec(dag.root, True)
    return out.compact()

def _expand_linear_only(tgt: ExprDAG, rng: random.Random, n_rewrites: int) -> ExprDAG:
    dag = tgt.compact()
    for _ in range(n_rewrites):
        cands = [u for u, nd in enumerate(dag.nodes) if nd.op in ("ADD", "SUB", "XOR", "AND", "OR", "NOT", "NEG")]
        if not cands: break
        u = rng.choice(cands)
        repl, rule = _apply_one_mba_rewrite(dag, u, rng, allow_shifts=False, allow_poly=False, n_vars=dag.n_vars)
        if repl != u:
            dag = _replace_node_in_dag(dag, u, repl)
    return dag

# ==============================================================================
# TIER 1: NON-LITERAL SCRAMBLER/SAMBA-STYLE DEEP MIXED-SHIFT MBA GENERATOR
# ==============================================================================
def gen_tier1_target(rng: random.Random, n_vars: int = 4) -> ExprDAG:
    """Compact non-polynomial mixed-shift ground-truth target (size 4..9 nodes)."""
    d = ExprDAG(n_vars)
    vs = rng.sample(range(n_vars), min(4, n_vars))
    pattern = rng.choice(["rotl_add_xor_shl", "shl_xor_add_lshr", "rotl_sub_and", "mul_add_rotl", "bitmix_4var"])
    k1, k2 = rng.randint(1, 63), rng.randint(1, 31)
    if pattern == "rotl_add_xor_shl":
        a = d.unary("ROTL", d.binary("ADD", d.var(vs[0]), d.var(vs[1])), k1)
        b = d.unary("SHL", d.var(vs[2]), k2)
        d.root = d.binary("XOR", a, b)
    elif pattern == "shl_xor_add_lshr":
        a = d.unary("SHL", d.binary("XOR", d.var(vs[0]), d.var(vs[1])), rng.randint(1, 15))
        b = d.unary("LSHR", d.binary("ADD", d.var(vs[2]), d.var(vs[3 % len(vs)])), rng.randint(1, 31))
        d.root = d.binary("ADD", a, b)
    elif pattern == "rotl_sub_and":
        a = d.unary("ROTL", d.binary("SUB", d.var(vs[0]), d.var(vs[1])), k1)
        b = d.binary("AND", d.var(vs[2]), d.unary("SHL", d.var(vs[3 % len(vs)]), rng.randint(1, 15)))
        d.root = d.binary("ADD", a, b)
    elif pattern == "mul_add_rotl":
        c = rng.choice([3, 5, 7, 9, 11])
        a = d.binary("MUL", d.const(c), d.binary("XOR", d.var(vs[0]), d.var(vs[1])))
        b = d.unary("ROTL", d.var(vs[2]), k1)
        d.root = d.binary("SUB", a, b)
    else:
        a = d.binary("XOR", d.unary("ROTL", d.var(vs[0]), k1), d.unary("LSHR", d.var(vs[1]), k2))
        b = d.binary("ADD", d.var(vs[2]), d.unary("SHL", d.var(vs[3 % len(vs)]), rng.randint(1, 15)))
        d.root = d.binary("SUB", a, b)
    return d.compact()

def has_literal_subnode_leak(obf: ExprDAG, tgt: ExprDAG, X_probe: np.ndarray) -> bool:
    """True iff ANY strict sub-node u != obf.root evaluates identically to tgt.root on X_probe!"""
    y_tgt = tgt.eval_root(X_probe)
    vals = obf.eval_all_nodes(X_probe)
    for u in range(len(obf.nodes)):
        if u == obf.root: continue
        if np.array_equal(vals[u], y_tgt):
            return True
    return False

def gen_tier1_scrambler_mba(
    rng: random.Random, n_vars: int = 4, target_min_nodes: int = 40, target_max_nodes: int = 96,
    dedup: bool = True, verify_smt: bool = True
) -> Tuple[ExprDAG, ExprDAG, List[str]]:
    """
    Generate a verified Scrambler/SaMBA-style non-literal deep mixed-shift MBA expression:
      - Guaranteed size in [target_min_nodes, target_max_nodes] (or >= target_min_nodes)
      - Guaranteed 0 strict sub-node matches with E_target (defeats Sentinel S0 = 0%!)
      - Guaranteed 100% Bitwuzla PROVEN_EQUIV!
    """
    X_probe = make_probe_inputs(n_vars, 64, seed=2026)
    for _attempt in range(30):
        tgt = gen_tier1_target(rng, n_vars=n_vars)
        dag = ExprDAG(n_vars, dedup=dedup)
        dag.root = _clone_subtree(tgt, tgt.root, dag, {})
        dag = dag.compact()
        rules_used: List[str] = []

        # Step 1: Always apply a top-level root split FIRST so root itself is structurally scrambled!
        repl, rname = _apply_one_mba_rewrite(dag, dag.root, rng, allow_shifts=True, allow_poly=True, n_vars=n_vars)
        if repl != dag.root:
            dag = _replace_node_in_dag(dag, dag.root, repl)
            rules_used.append(rname)

        # Step 2: Iteratively grow DAG via non-polynomial MBA + shift + affine + involution scrambling
        guard = 0
        n_affine = 0
        while dag.size() < target_min_nodes and guard < 400:
            guard += 1
            cands = [u for u, nd in enumerate(dag.nodes) if nd.op not in ("CONST",)]
            if not cands: break
            weights = [3.0 if dag.nodes[u].op in ("ADD","SUB","XOR","ROTL","SHL") else (1.5 if dag.nodes[u].op in BINARY_OPS else 0.6) for u in cands]
            u = rng.choices(cands, weights=weights, k=1)[0]
            # Cap arbitrary odd-const affine wraps to <=2 so Bitwuzla can formally verify OOD V=256..512 cleanly!
            repl, rname = _apply_one_mba_rewrite(dag, u, rng, allow_shifts=True, allow_poly=(n_affine < 2), n_vars=n_vars)
            if repl != u:
                cand_dag = _replace_node_in_dag(dag, u, repl)
                if cand_dag.size() <= target_max_nodes + 32 and not has_literal_subnode_leak(cand_dag, tgt, X_probe):
                    dag = cand_dag
                    rules_used.append(rname)
                    if rname == "add_affine_wrap":
                        n_affine += 1

        if dag.size() < target_min_nodes:
            continue
        if has_literal_subnode_leak(dag, tgt, X_probe):
            continue
        if verify_smt:
            st, ok = verify_equiv_exact(dag, tgt, timeout_ms=4000, X_probe=X_probe)
            if not ok:
                continue
        return dag, tgt, rules_used
    raise RuntimeError("Failed to generate valid non-literal Tier 1 instance after 30 attempts")

if __name__ == "__main__":
    rng = random.Random(2026)
    X_p = make_probe_inputs(4, 64, seed=2026)
    # Test 5 Tier 0 + 5 Tier 1 ID + 2 Tier 1 OOD (V=256..400) with 100% Bitwuzla proof!
    for i in range(5):
        obf, tgt = gen_tier0_linear_mba(rng, 4, depth=3)
        st, ok = verify_equiv_exact(obf, tgt, X_probe=X_p)
        assert ok, f"Tier 0 failed: {st}"
    print("[PASS] Tier 0 Linear MBA (5/5 Bitwuzla PROVEN_EQUIV)")

    for i in range(5):
        obf, tgt, rules = gen_tier1_scrambler_mba(rng, 4, 48, 96, verify_smt=True)
        assert not has_literal_subnode_leak(obf, tgt, X_p)
        print(f"  [Tier1-ID #{i+1}] V={obf.size():3d} depth={obf.depth():2d} | tgt_V={tgt.size()} ({tgt.to_str()}) | rules={len(rules)} | PROVEN_EQUIV & ZERO S0 leak")

    for i in range(2):
        obf, tgt, rules = gen_tier1_scrambler_mba(rng, 4, 256, 360, verify_smt=True)
        assert not has_literal_subnode_leak(obf, tgt, X_p)
        print(f"  [Tier1-OOD #{i+1}] V={obf.size():3d} depth={obf.depth():2d} | tgt_V={tgt.size()} | PROVEN_EQUIV & ZERO S0 leak")
