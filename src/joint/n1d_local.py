"""Formalized DAG-memoized, width-parametric N1d bottom-up local Rule-1 simplifier (DIRECTIVE_04 §3.3).

All §3.3 formalization upgrades applied:
  1. Operates directly on hash-consed ExprDAG with per-node memoization (O(|V|) DAG walk,
     no exponential tree expansion and no ast.parse/ast.unparse fragility).
  2. Recognizes `**` natively (already lowered on ExprDAG by src.parser).
  3. Fully width-parametric (`1 <= w <= 64`, no hardcoded MASK64 / SIGN64 / eval_dag_batch64).
  4. Collision-free fresh temporary variable names strictly avoiding ALL original variable names.
  5. Rejects negative constant shifts cleanly without transforming them.
  6. Non-destructive: constructs a brand-new simplified ExprDAG while preserving original DAG untouched.
"""

from __future__ import annotations

import time
from dataclasses import dataclass
from typing import Dict, List, Optional, Sequence, Set, Tuple

import numpy as np

from src.automata import (
    AlphabetCapExceeded,
    BitMachine,
    ProverConfig,
    ProverTimeout,
    StateCapExceeded,
    WeightedExpr,
    _make_const_bit,
    _make_var_bit,
    bit_binary_op,
    bit_not,
    weighted_to_bit,
)
from src.eval_ref import eval_dag_batch_w
from src.ir import BINARY_OPS, UNARY_OPS, ExprDAG
from src.joint.common import eval_const_z, make_probes_w


@dataclass
class N1dSimplifyResult:
    simplified_dag: ExprDAG
    replacements_made: int
    subtrees_attempted: int
    probe_checks_run: int
    probe_failures: int
    timed_out: bool


class _LocalCapError(Exception):
    pass


def _signed_w(v: int, w: int) -> int:
    mask = (1 << w) - 1
    u = v & mask
    sign = 1 << (w - 1)
    return u - (1 << w) if u >= sign else u


def _poly_add(p1: Dict[Tuple[int, ...], int], p2: Dict[Tuple[int, ...], int], mask: int, sign: int = 1) -> Dict[Tuple[int, ...], int]:
    out = dict(p1)
    for mon, c in p2.items():
        nv = (out.get(mon, 0) + sign * c) & mask
        if nv == 0:
            out.pop(mon, None)
        else:
            out[mon] = nv
    return out


def _poly_scale(p: Dict[Tuple[int, ...], int], fac: int, mask: int) -> Dict[Tuple[int, ...], int]:
    f = fac & mask
    if f == 0:
        return {}
    out: Dict[Tuple[int, ...], int] = {}
    for mon, c in p.items():
        nv = (c * f) & mask
        if nv != 0:
            out[mon] = nv
    return out


def _poly_mul(p1: Dict[Tuple[int, ...], int], p2: Dict[Tuple[int, ...], int], mask: int, poly_cap: int) -> Dict[Tuple[int, ...], int]:
    if not p1 or not p2:
        return {}
    out: Dict[Tuple[int, ...], int] = {}
    for m1, c1 in p1.items():
        for m2, c2 in p2.items():
            mon = tuple(sorted(m1 + m2))
            nv = (out.get(mon, 0) + c1 * c2) & mask
            if nv == 0:
                out.pop(mon, None)
            else:
                out[mon] = nv
                if len(out) > poly_cap:
                    raise _LocalCapError("poly_term_cap")
    return out


def _extract_subdag(src: ExprDAG, root_u: int) -> Tuple[ExprDAG, List[int], Dict[int, int]]:
    """Extract reachable sub-DAG rooted at `root_u` over compact active vars.

    Returns (subdag, active_orig_var_indices, orig_node_to_sub_node).
    """
    vis = [False] * len(src.nodes)
    stk = [root_u]
    vis[root_u] = True
    active_set: Set[int] = set()
    while stk:
        u = stk.pop()
        nd = src.nodes[u]
        if nd.op == "VAR":
            active_set.add(nd.lhs)
        elif nd.op in UNARY_OPS:
            if not vis[nd.lhs]:
                vis[nd.lhs] = True
                stk.append(nd.lhs)
        elif nd.op in BINARY_OPS:
            if not vis[nd.lhs]:
                vis[nd.lhs] = True
                stk.append(nd.lhs)
            if not vis[nd.rhs]:
                vis[nd.rhs] = True
                stk.append(nd.rhs)

    active_orig = sorted(active_set)
    vmap = {old: new for new, old in enumerate(active_orig)}
    sub = ExprDAG([src.var_names[i] for i in active_orig])
    o2s: Dict[int, int] = {}
    for u, seen in enumerate(vis):
        if not seen:
            continue
        nd = src.nodes[u]
        if nd.op == "VAR":
            o2s[u] = sub.var(vmap[nd.lhs])
        elif nd.op == "CONST":
            o2s[u] = sub.const(nd.val)
        elif nd.op in UNARY_OPS:
            o2s[u] = sub.unary(nd.op, o2s[nd.lhs])
        else:
            o2s[u] = sub.binary(nd.op, o2s[nd.lhs], o2s[nd.rhs])
    sub.root = o2s[root_u]
    return sub, active_orig, o2s


def _copy_subdag_into(dst: ExprDAG, src: ExprDAG, root_u: int, var_remap: Dict[int, int]) -> int:
    """Copy reachable nodes from `src` rooted at `root_u` into `dst`, mapping VAR idx via var_remap -> dst node id."""
    vis = [False] * len(src.nodes)
    stk = [root_u]
    vis[root_u] = True
    while stk:
        u = stk.pop()
        nd = src.nodes[u]
        if nd.op in UNARY_OPS:
            if not vis[nd.lhs]:
                vis[nd.lhs] = True
                stk.append(nd.lhs)
        elif nd.op in BINARY_OPS:
            if not vis[nd.lhs]:
                vis[nd.lhs] = True
                stk.append(nd.lhs)
            if not vis[nd.rhs]:
                vis[nd.rhs] = True
                stk.append(nd.rhs)
    s2d: Dict[int, int] = {}
    for u, seen in enumerate(vis):
        if not seen:
            continue
        nd = src.nodes[u]
        if nd.op == "VAR":
            s2d[u] = var_remap[nd.lhs]
        elif nd.op == "CONST":
            s2d[u] = dst.const(nd.val)
        elif nd.op in UNARY_OPS:
            s2d[u] = dst.unary(nd.op, s2d[nd.lhs])
        else:
            s2d[u] = dst.binary(nd.op, s2d[nd.lhs], s2d[nd.rhs])
    return s2d[root_u]


def _build_bool_sigs_dag(dst: ExprDAG, sigs: Tuple[int, ...], var_nodes: Sequence[int]) -> int:
    """Build compact Boolean DAG node in `dst` whose truth table is 1 on sig in sigs (all sig > 0)."""
    t = len(var_nodes)
    S = 1 << t
    sig_set = set(sigs)
    if not sig_set:
        return dst.const(0)
    if len(sig_set) == S - 1:
        acc = var_nodes[0]
        for vn in var_nodes[1:]:
            acc = dst.binary("OR", acc, vn)
        return acc
    for i in range(t):
        v_sigs = {s for s in range(1, S) if (s >> i) & 1}
        if sig_set == v_sigs:
            return var_nodes[i]
    for i in range(t):
        for j in range(i + 1, t):
            si = {s for s in range(1, S) if (s >> i) & 1}
            sj = {s for s in range(1, S) if (s >> j) & 1}
            if sig_set == (si & sj):
                return dst.binary("AND", var_nodes[i], var_nodes[j])
            if sig_set == (si | sj):
                return dst.binary("OR", var_nodes[i], var_nodes[j])
            if sig_set == (si ^ sj):
                return dst.binary("XOR", var_nodes[i], var_nodes[j])
            if sig_set == (si - sj):
                return dst.binary("AND", var_nodes[i], dst.unary("NOT", var_nodes[j]))
            if sig_set == (sj - si):
                return dst.binary("AND", dst.unary("NOT", var_nodes[i]), var_nodes[j])
    # Disjoint minterms SOP
    m_nodes: List[int] = []
    for sig in sorted(sig_set):
        cur: Optional[int] = None
        for i in range(t):
            lit = var_nodes[i] if ((sig >> i) & 1) else dst.unary("NOT", var_nodes[i])
            cur = lit if cur is None else dst.binary("AND", cur, lit)
        assert cur is not None
        m_nodes.append(cur)
    acc = m_nodes[0]
    for mn in m_nodes[1:]:
        acc = dst.binary("OR", acc, mn)
    return acc


def _compile_inner_bit_dag(
    dag: ExprDAG,
    root_u: int,
    cfg: ProverConfig,
    deadline: float,
    w_memo: Dict[int, WeightedExpr],
    b_memo: Dict[int, BitMachine],
) -> BitMachine:
    if root_u in b_memo:
        return b_memo[root_u]
    w = cfg.w
    mask = (1 << w) - 1
    vis = [False] * len(dag.nodes)
    stk = [root_u]
    vis[root_u] = True
    while stk:
        cur = stk.pop()
        if cur in w_memo:
            continue
        nd = dag.nodes[cur]
        if nd.op in UNARY_OPS:
            if not vis[nd.lhs]:
                vis[nd.lhs] = True
                stk.append(nd.lhs)
        elif nd.op in BINARY_OPS:
            if not vis[nd.lhs]:
                vis[nd.lhs] = True
                stk.append(nd.lhs)
            if not vis[nd.rhs]:
                vis[nd.rhs] = True
                stk.append(nd.rhs)

    def get_b(u: int) -> BitMachine:
        b = b_memo.get(u)
        if b is not None:
            return b
        b = weighted_to_bit(w_memo[u], cfg, deadline)
        b_memo[u] = b
        return b

    for u, seen in enumerate(vis):
        if not seen or u in w_memo:
            continue
        if time.perf_counter() > deadline:
            raise ProverTimeout()
        nd = dag.nodes[u]
        op = nd.op
        if op == "VAR":
            b = _make_var_bit(nd.lhs, w)
            b_memo[u] = b
            w_memo[u] = WeightedExpr.from_bit(b)
        elif op == "CONST":
            c = nd.val & mask
            b_memo[u] = _make_const_bit(c, w)
            w_memo[u] = WeightedExpr.const(w, c)
        elif op == "NEG":
            w_memo[u] = w_memo[nd.lhs].neg()
        elif op == "NOT":
            w_memo[u] = w_memo[nd.lhs].bit_not_weighted()
            if nd.lhs in b_memo:
                b_memo[u] = bit_not(b_memo[nd.lhs])
        elif op == "ADD":
            w_memo[u] = w_memo[nd.lhs].add(w_memo[nd.rhs])
        elif op == "SUB":
            w_memo[u] = w_memo[nd.lhs].sub(w_memo[nd.rhs])
        elif op == "MUL":
            wl, wr = w_memo[nd.lhs], w_memo[nd.rhs]
            if wl.is_pure_const():
                w_memo[u] = wr.scale(wl.K)
            elif wr.is_pure_const():
                w_memo[u] = wl.scale(wr.K)
            else:
                raise _LocalCapError("mul_inside_bitwise")
        elif op == "SHL":
            wl, wr = w_memo[nd.lhs], w_memo[nd.rhs]
            if not wr.is_pure_const():
                raise _LocalCapError("nonconst_shl")
            sv = eval_const_z(dag, nd.rhs)
            if sv is None or sv < 0:
                raise _LocalCapError("negative_shift")
            w_memo[u] = WeightedExpr.const(w, 0) if sv >= w else wl.scale(1 << sv)
        elif op in ("AND", "OR", "XOR"):
            b1 = get_b(nd.lhs)
            b2 = get_b(nd.rhs)
            b = bit_binary_op(op, b1, b2, cfg, deadline)
            b_memo[u] = b
            w_memo[u] = WeightedExpr.from_bit(b)
        else:
            raise _LocalCapError(f"unsupported:{op}")
    return get_b(root_u)


def _expand_subdag_rule1_linear(
    sub: ExprDAG,
    w: int,
    deadline: float,
    state_cap: int = 1024,
    alphabet_cap: int = 8,
    max_masked_minterms: int = 256,
    poly_cap: int = 80_000,
) -> Optional[ExprDAG]:
    """Expand a mul-outside-bitwise sub-DAG via constant-mask-aware Rule 1.

    Returns a brand-new linear ExprDAG over `sub.var_names` iff expanded degree <= 1; else None.
    """
    t = len(sub.var_names)
    if t > alphabet_cap:
        return None
    mask = (1 << w) - 1
    S = 1 << t
    cfg = ProverConfig(
        w=w, state_cap=state_cap, alphabet_cap=alphabet_cap, enable_carry_det=True, enable_masks=True, enable_abstraction=False, timeout_s=max(0.05, deadline - time.perf_counter())
    )

    atom_list: List[BitMachine] = []
    atom_orig_node: List[int] = []
    atom_to_id: Dict[BitMachine, int] = {}
    inner_w: Dict[int, WeightedExpr] = {}
    inner_b: Dict[int, BitMachine] = {}

    def intern_atom(b: BitMachine, u: int) -> Dict[Tuple[int, ...], int]:
        if b.is_const:
            assert b.const_val is not None
            v = b.const_val & mask
            return {} if v == 0 else {(): v}
        aid = atom_to_id.get(b)
        if aid is None:
            aid = len(atom_list)
            atom_to_id[b] = aid
            atom_list.append(b)
            atom_orig_node.append(u)
        return {(aid,): 1}

    outer: Set[int] = set()
    stk = [sub.root]
    while stk:
        u = stk.pop()
        if u in outer:
            continue
        outer.add(u)
        nd = sub.nodes[u]
        if nd.op in ("ADD", "SUB", "MUL"):
            stk.append(nd.lhs)
            stk.append(nd.rhs)
        elif nd.op in ("NEG", "NOT"):
            stk.append(nd.lhs)
        elif nd.op == "SHL":
            sv = eval_const_z(sub, nd.rhs)
            if sv is not None and sv >= 0:
                stk.append(nd.lhs)

    pmemo: Dict[int, Dict[Tuple[int, ...], int]] = {}
    try:
        for u in sub.reachable_nodes():
            if u not in outer:
                continue
            if time.perf_counter() > deadline:
                return None
            nd = sub.nodes[u]
            op = nd.op
            if op == "CONST":
                v = nd.val & mask
                pmemo[u] = {} if v == 0 else {(): v}
            elif op == "VAR":
                pmemo[u] = intern_atom(_make_var_bit(nd.lhs, w), u)
            elif op == "NEG":
                pmemo[u] = _poly_scale(pmemo[nd.lhs], -1, mask)
            elif op == "NOT":
                neg_p = _poly_scale(pmemo[nd.lhs], -1, mask)
                pmemo[u] = _poly_add(neg_p, {(): (-1) & mask}, mask, 1)
            elif op == "ADD":
                pmemo[u] = _poly_add(pmemo[nd.lhs], pmemo[nd.rhs], mask, 1)
            elif op == "SUB":
                pmemo[u] = _poly_add(pmemo[nd.lhs], pmemo[nd.rhs], mask, -1)
            elif op == "MUL":
                pmemo[u] = _poly_mul(pmemo[nd.lhs], pmemo[nd.rhs], mask, poly_cap=poly_cap)
            elif op == "SHL":
                sv = eval_const_z(sub, nd.rhs)
                if sv is None or sv < 0:
                    return None
                pmemo[u] = {} if sv >= w else _poly_scale(pmemo[nd.lhs], 1 << sv, mask)
            elif op in ("AND", "OR", "XOR"):
                b = _compile_inner_bit_dag(sub, u, cfg, deadline, inner_w, inner_b)
                pmemo[u] = intern_atom(b, u)
            else:
                return None
    except (ProverTimeout, StateCapExceeded, AlphabetCapExceeded, _LocalCapError):
        return None

    poly = pmemo[sub.root]
    if not poly:
        out_zero = ExprDAG(sub.var_names)
        out_zero.root = out_zero.const(0)
        return out_zero

    # Expand ALL 1-state atoms (including constant-masked layer-dependent atoms) into disjoint masked minterms
    one_state_ids = [aid for aid, b in enumerate(atom_list) if b.max_states == 1]

    def full_tt_at_layer(b: BitMachine, i: int) -> Tuple[int, ...]:
        om = b.outs[i][0]
        streams = b.streams
        row = [0] * S
        for sig in range(S):
            ss = 0
            for pos, vid in enumerate(streams):
                if (sig >> vid) & 1:
                    ss |= 1 << pos
            row[sig] = (om >> ss) & 1
        return tuple(row)

    if t > 0 and one_state_ids:
        slice_to_mask: Dict[Tuple[Tuple[int, ...], ...], int] = {}
        for i in range(w):
            sl = tuple(full_tt_at_layer(atom_list[aid], i) for aid in one_state_ids)
            slice_to_mask[sl] = slice_to_mask.get(sl, 0) | (1 << i)
        layer_classes = list(slice_to_mask.items())
        if len(layer_classes) * (S - 1) > max_masked_minterms:
            return None

        stateful_orig_nodes: List[int] = []
        old_to_poly: Dict[int, Dict[Tuple[int, ...], int]] = {}
        for aid, b in enumerate(atom_list):
            if b.max_states > 1:
                sid = len(stateful_orig_nodes)
                stateful_orig_nodes.append(atom_orig_node[aid])
                old_to_poly[aid] = {(sid,): 1}
        n_stateful = len(stateful_orig_nodes)

        mm_map: Dict[Tuple[int, int], int] = {}
        mm_info: List[Tuple[int, int]] = []

        def get_mm(bm: int, sig: int) -> int:
            k = (bm, sig)
            mid = mm_map.get(k)
            if mid is None:
                mid = n_stateful + len(mm_info)
                mm_map[k] = mid
                mm_info.append(k)
            return mid

        for pos, aid in enumerate(one_state_ids):
            p_at: Dict[Tuple[int, ...], int] = {}
            c0_acc = 0
            for joint_tt, bm in layer_classes:
                tt = joint_tt[pos]
                b0 = tt[0]
                if b0:
                    c0_acc = (c0_acc + bm) & mask
                for sig in range(1, S):
                    d = (tt[sig] - b0) & mask
                    if d != 0:
                        mid = get_mm(bm, sig)
                        p_at[(mid,)] = (p_at.get((mid,), 0) + d) & mask
                        if p_at[(mid,)] == 0:
                            p_at.pop((mid,), None)
            if c0_acc != 0:
                p_at[()] = c0_acc
            old_to_poly[aid] = p_at

        try:
            new_poly: Dict[Tuple[int, ...], int] = {}
            for mon, c in poly.items():
                if time.perf_counter() > deadline:
                    return None
                tp: Dict[Tuple[int, ...], int] = {(): c}
                for aid in mon:
                    tp = _poly_mul(tp, old_to_poly[aid], mask, poly_cap=poly_cap)
                new_poly = _poly_add(new_poly, tp, mask, 1)
        except _LocalCapError:
            return None
    else:
        n_stateful = len(atom_list)
        stateful_orig_nodes = list(atom_orig_node)
        mm_info = []
        new_poly = poly

    if not new_poly:
        out_zero = ExprDAG(sub.var_names)
        out_zero.root = out_zero.const(0)
        return out_zero
    if max(len(m) for m in new_poly.keys()) > 1:
        return None

    # Reconstruct compact linear ExprDAG over `sub.var_names`
    out = ExprDAG(sub.var_names)
    var_nodes = [out.var(i) for i in range(t)]
    id_vmap = {i: var_nodes[i] for i in range(t)}
    term_nodes: List[int] = []

    c0 = new_poly.get((), 0)
    if c0 != 0:
        term_nodes.append(out.const(_signed_w(c0, w)))

    def _scale_node(node_id: int, coeff_mod: int) -> int:
        sc = _signed_w(coeff_mod, w)
        if sc == 1:
            return node_id
        if sc == -1:
            return out.unary("NEG", node_id)
        return out.binary("MUL", out.const(sc), node_id)

    for mon, coeff in sorted(new_poly.items()):
        if len(mon) == 1 and mon[0] < n_stateful:
            cp = _copy_subdag_into(out, sub, stateful_orig_nodes[mon[0]], id_vmap)
            term_nodes.append(_scale_node(cp, coeff))

    coeff_sig_mask: Dict[Tuple[int, int], int] = {}
    for mon, coeff in new_poly.items():
        if len(mon) == 1 and mon[0] >= n_stateful:
            bm, sig = mm_info[mon[0] - n_stateful]
            sc = _signed_w(coeff, w)
            k = (sc, sig)
            coeff_sig_mask[k] = coeff_sig_mask.get(k, 0) | bm

    coeff_mask_sigs: Dict[Tuple[int, int], List[int]] = {}
    for (sc, sig), cmask in coeff_sig_mask.items():
        coeff_mask_sigs.setdefault((sc, cmask), []).append(sig)

    for (sc, cmask), sigs in sorted(coeff_mask_sigs.items()):
        bn = _build_bool_sigs_dag(out, tuple(sorted(sigs)), var_nodes)
        if cmask != mask:
            bn = out.binary("AND", out.const(_signed_w(cmask, w)), bn)
        term_nodes.append(_scale_node(bn, sc & mask))

    if not term_nodes:
        out.root = out.const(0)
        return out
    acc = term_nodes[0]
    for tn in term_nodes[1:]:
        acc = out.binary("ADD", acc, tn)
    out.root = acc
    return out


def _try_stateful_universal_linearize_dag(
    sub: ExprDAG,
    w: int,
    deadline: float,
    forbidden_names: Set[str],
    state_cap: int = 1024,
) -> Optional[ExprDAG]:
    """Universal-instantiation fallback directly on ExprDAG with guaranteed collision-free temp vars."""
    t = len(sub.var_names)
    if t > 8:
        return None
    c_flags = sub.is_const_flags()
    reach = sub.reachable_nodes()
    has_ar = [False] * len(sub.nodes)
    for u in reach:
        nd = sub.nodes[u]
        if c_flags[u]:
            has_ar[u] = False
        elif nd.op == "VAR":
            has_ar[u] = False
        elif nd.op == "NEG":
            has_ar[u] = True
        elif nd.op == "NOT":
            has_ar[u] = has_ar[nd.lhs]
        elif nd.op in ("ADD", "SUB", "MUL", "SHL"):
            has_ar[u] = True
        else:
            has_ar[u] = has_ar[nd.lhs] or has_ar[nd.rhs]

    # Collect direct non-const arithmetic operands of &, |, ^ (unwrapping leading NOT)
    cand_nodes: List[int] = []
    seen_cands: Set[int] = set()
    for u in reach:
        nd = sub.nodes[u]
        if nd.op in ("AND", "OR", "XOR"):
            for side in (nd.lhs, nd.rhs):
                core = sub.nodes[side].lhs if sub.nodes[side].op == "NOT" else side
                if (not c_flags[core]) and has_ar[core] and core not in seen_cands:
                    seen_cands.add(core)
                    cand_nodes.append(core)
    if not cand_nodes:
        return None

    cfg = ProverConfig(
        w=w, state_cap=state_cap, alphabet_cap=8, enable_carry_det=True, enable_masks=True, enable_abstraction=False, timeout_s=max(0.05, deadline - time.perf_counter())
    )
    inner_w: Dict[int, WeightedExpr] = {}
    inner_b: Dict[int, BitMachine] = {}
    atom_to_fresh_name: Dict[BitMachine, str] = {}
    node_to_fresh_name: Dict[int, str] = {}
    fresh_name_to_node: Dict[str, int] = {}
    used_names = set(forbidden_names) | set(sub.var_names)
    fresh_counter = 0

    for cn in cand_nodes:
        try:
            bm = _compile_inner_bit_dag(sub, cn, cfg, deadline, inner_w, inner_b)
        except Exception:
            return None
        fnm = atom_to_fresh_name.get(bm)
        if fnm is None:
            if len(atom_to_fresh_name) >= 4:
                return None
            # Guaranteed collision-free temp variable name (DIRECTIVE_04 §3.3)
            while True:
                cand_nm = f"__j1_n1d_u{fresh_counter}__"
                fresh_counter += 1
                if cand_nm not in used_names:
                    used_names.add(cand_nm)
                    fnm = cand_nm
                    break
            atom_to_fresh_name[bm] = fnm
            fresh_name_to_node[fnm] = cn
        node_to_fresh_name[cn] = fnm

    # Build abstracted DAG iteratively with memoization (no deep Python recursion)
    abs_dag = ExprDAG()
    memo_abs: Dict[Tuple[int, bool], int] = {}
    stack: List[Tuple[int, bool, bool]] = [(sub.root, False, False)]
    while stack:
        u, ubw, done = stack.pop()
        key = (u, ubw)
        if key in memo_abs:
            continue
        if ubw and u in node_to_fresh_name:
            memo_abs[key] = abs_dag.var(node_to_fresh_name[u])
            continue
        nd = sub.nodes[u]
        if nd.op == "VAR":
            memo_abs[key] = abs_dag.var(sub.var_names[nd.lhs])
        elif nd.op == "CONST":
            memo_abs[key] = abs_dag.const(nd.val)
        elif nd.op in UNARY_OPS:
            if not done:
                stack.append((u, ubw, True))
                stack.append((nd.lhs, ubw, False))
            else:
                memo_abs[key] = abs_dag.unary(nd.op, memo_abs[(nd.lhs, ubw)])
        else:
            child_ubw = True if nd.op in ("AND", "OR", "XOR") else ubw
            if not done:
                stack.append((u, ubw, True))
                stack.append((nd.rhs, child_ubw, False))
                stack.append((nd.lhs, child_ubw, False))
            else:
                memo_abs[key] = abs_dag.binary(nd.op, memo_abs[(nd.lhs, child_ubw)], memo_abs[(nd.rhs, child_ubw)])
    abs_dag.root = memo_abs[(sub.root, False)]

    lin_abs = _expand_subdag_rule1_linear(abs_dag, w=w, deadline=deadline, state_cap=state_cap)
    if lin_abs is None:
        return None

    # Substitute fresh variables back to their original sub-DAG nodes in a brand-new DAG over `sub.var_names`
    out = ExprDAG(sub.var_names)
    orig_var_nodes = {i: out.var(i) for i in range(len(sub.var_names))}
    var_remap_for_lin: Dict[int, int] = {}
    for vid, vnm in enumerate(lin_abs.var_names):
        if vnm in fresh_name_to_node:
            var_remap_for_lin[vid] = _copy_subdag_into(out, sub, fresh_name_to_node[vnm], orig_var_nodes)
        else:
            var_remap_for_lin[vid] = out.var(vnm)
    out.root = _copy_subdag_into(out, lin_abs, lin_abs.root, var_remap_for_lin)
    return out


def _verify_subdag_equiv_w(old_sub: ExprDAG, new_sub: ExprDAG, w: int) -> bool:
    """Width-parametric probe sanity guard verifying replacement equivalence at width w."""
    nv = max(old_sub.n_vars, new_sub.n_vars)
    if nv == 0:
        from src.eval_ref import eval_dag_scalar
        return eval_dag_scalar(old_sub, [], w) == eval_dag_scalar(new_sub, [], w)
    X = make_probes_w(nv, w, max_total=1024, seed=20261211)
    return bool(np.array_equal(eval_dag_batch_w(old_sub, X, w), eval_dag_batch_w(new_sub, X, w)))


def _node_flags(dag: ExprDAG, u: int, cache: Dict[int, Tuple[bool, bool, bool]]) -> Tuple[bool, bool, bool]:
    """Compute (is_const, has_nonconst_mul, has_mul_in_bw) iteratively with memoization on `dag`."""
    if u in cache:
        return cache[u]
    stk: List[Tuple[int, bool]] = [(u, False)]
    while stk:
        cur, done = stk.pop()
        if cur in cache:
            continue
        nd = dag.nodes[cur]
        if nd.op == "CONST":
            cache[cur] = (True, False, False)
        elif nd.op == "VAR":
            cache[cur] = (False, False, False)
        elif nd.op in UNARY_OPS:
            if not done:
                stk.append((cur, True))
                stk.append((nd.lhs, False))
            else:
                cache[cur] = cache[nd.lhs]
        else:
            if not done:
                stk.append((cur, True))
                stk.append((nd.rhs, False))
                stk.append((nd.lhs, False))
            else:
                lc, lm, lmb = cache[nd.lhs]
                rc, rm, rmb = cache[nd.rhs]
                is_c = lc and rc
                if nd.op == "MUL":
                    has_m = (not lc and not rc) or lm or rm
                    cache[cur] = (is_c, has_m, lmb or rmb)
                elif nd.op in ("AND", "OR", "XOR"):
                    cache[cur] = (is_c, lm or rm, lmb or rmb or lm or rm)
                else:
                    cache[cur] = (is_c, lm or rm, lmb or rmb)
    return cache[u]


def simplify_dag_n1d(
    src: ExprDAG,
    w: int = 64,
    timeout_s: float = 5.0,
    forbidden_names: Optional[Set[str]] = None,
) -> N1dSimplifyResult:
    """DAG-memoized bottom-up maximal mul-outside-bitwise local Rule-1 simplification (non-destructive)."""
    deadline = time.perf_counter() + timeout_s
    forb = set(src.var_names) | (set(forbidden_names) if forbidden_names else set())

    dst = ExprDAG(src.var_names)
    dst_flags: Dict[int, Tuple[bool, bool, bool]] = {}
    # Memoize simplification attempt per rebuilt dst node id so shared DAG nodes are NEVER simplified twice!
    simp_memo: Dict[int, int] = {}
    src_to_dst: Dict[int, int] = {}

    replacements = 0
    attempted = 0
    probes_run = 0
    probe_fails = 0
    timed_out = False

    def try_simplify_dst_node(d_u: int) -> Tuple[int, bool]:
        nonlocal replacements, attempted, probes_run, probe_fails, timed_out
        if d_u in simp_memo:
            res_u = simp_memo[d_u]
            return res_u, (res_u != d_u)
        if time.perf_counter() > deadline:
            timed_out = True
            return d_u, False

        sub, active_orig, _ = _extract_subdag(dst, d_u)
        attempted += 1
        new_sub = _expand_subdag_rule1_linear(sub, w=w, deadline=deadline)
        if new_sub is None and time.perf_counter() <= deadline:
            new_sub = _try_stateful_universal_linearize_dag(sub, w=w, deadline=deadline, forbidden_names=forb)
        if new_sub is None:
            simp_memo[d_u] = d_u
            return d_u, False

        probes_run += 1
        if not _verify_subdag_equiv_w(sub, new_sub, w):
            probe_fails += 1
            raise RuntimeError("SOUNDNESS FAILURE in N1d DAG subtree replacement")

        # Splice `new_sub` back into `dst` remapping compact vars -> original dst var nodes
        var_remap = {new_i: dst.var(orig_v) for new_i, orig_v in enumerate(active_orig)}
        new_du = _copy_subdag_into(dst, new_sub, new_sub.root, var_remap)
        simp_memo[d_u] = new_du
        simp_memo[new_du] = new_du
        replacements += 1
        return new_du, True

    # Bottom-up topological pass over src.reachable_nodes() — EVERY DAG node visited ONCE!
    for u in src.reachable_nodes():
        nd = src.nodes[u]
        op = nd.op
        if op == "VAR":
            src_to_dst[u] = dst.var(nd.lhs)
        elif op == "CONST":
            src_to_dst[u] = dst.const(nd.val)
        elif op in UNARY_OPS:
            src_to_dst[u] = dst.unary(op, src_to_dst[nd.lhs])
        else:
            dl = src_to_dst[nd.lhs]
            dr = src_to_dst[nd.rhs]
            lc, lm, lmb = _node_flags(dst, dl, dst_flags)
            rc, rm, rmb = _node_flags(dst, dr, dst_flags)
            is_bw = op in ("AND", "OR", "XOR")
            would_be_mb = (lmb or rmb or lm or rm) if is_bw else (lmb or rmb)
            if would_be_mb:
                if lm and not lmb:
                    dl, _ = try_simplify_dst_node(dl)
                if rm and not rmb:
                    dr, _ = try_simplify_dst_node(dr)
            src_to_dst[u] = dst.binary(op, dl, dr)

    root_d = src_to_dst[src.root]
    _c, m_root, mb_root = _node_flags(dst, root_d, dst_flags)
    if m_root and not mb_root:
        root_d, _ = try_simplify_dst_node(root_d)
    dst.root = root_d
    return N1dSimplifyResult(
        simplified_dag=dst,
        replacements_made=replacements,
        subtrees_attempted=attempted,
        probe_checks_run=probes_run,
        probe_failures=probe_fails,
        timed_out=timed_out,
    )
