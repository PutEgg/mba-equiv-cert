"""Production single-pass Stage 5 (`N1d`) certified local simplifier.

Mirrors `src/joint/n1d_local.py:simplify_dag_n1d` while constructing an explicit equational
proof step `src_root_nid == dst_root_nid` inside a shared `ProofTreeBuilder` (`EQUATIONAL_PROOF_TREE` v1).

Zero imports from `explore/` (DIRECTIVE_08A §3.1).
"""

from __future__ import annotations

import time
from typing import Dict, List, Optional, Sequence, Set, Tuple

from src.automata import BitMachine, ProverConfig, ProverTimeout, WeightedExpr, _make_var_bit
from src.ir import UNARY_OPS, ExprDAG
from src.joint import n1d_local as nl
from src.joint.a6_cert import prove_a6_certified
from src.joint.common import eval_const_z
from src.joint.n1_cert import parsed_graph_to_expr_dag
from src.joint.proof_tree import ProofTreeBuilder, ProofTreeEmitLimitError
from src.joint.rule2 import prove_rule2_certified
from tools.verify_cert_standalone import MAX_LEAF_EXPR_CHARS, parse_standalone


def _collect_outer_nodes(dag: ExprDAG) -> Set[int]:
    outer: Set[int] = set()
    stk = [dag.root]
    while stk:
        u = stk.pop()
        if u in outer:
            continue
        outer.add(u)
        nd = dag.nodes[u]
        if nd.op in ("ADD", "SUB", "MUL"):
            stk.append(nd.lhs)
            stk.append(nd.rhs)
        elif nd.op in ("NEG", "NOT"):
            stk.append(nd.lhs)
        elif nd.op == "SHL":
            sv = eval_const_z(dag, nd.rhs)
            if sv is not None and sv >= 0:
                stk.append(nd.lhs)
    return outer


def _emit_a6_leaf_between_nids(
    builder: ProofTreeBuilder,
    lhs_nid: int,
    rhs_nid: int,
    w: int,
    deadline: float,
) -> Optional[int]:
    """Emit an `A6_CARRY_AUTOMATON_POTENTIAL` leaf step proving `lhs_nid == rhs_nid`."""
    if lhs_nid == rhs_nid:
        return None
    rem = deadline - time.perf_counter()
    if rem <= 0:
        raise ProverTimeout()
    le = builder.to_infix_node(lhs_nid)
    re_s = builder.to_infix_node(rhs_nid)
    if len(le) > MAX_LEAF_EXPR_CHARS or len(re_s) > MAX_LEAF_EXPR_CHARS:
        raise ProofTreeEmitLimitError("leaf_expr_len_limit")
    gl = parse_standalone(le, w)
    gr = parse_standalone(re_s, w)
    vnames = sorted(gl.var_set | gr.var_set)
    dl = parsed_graph_to_expr_dag(gl, vnames)
    dr = parsed_graph_to_expr_dag(gr, vnames)
    res = prove_a6_certified(dl, dr, w=w, timeout_s=max(0.05, rem), emit_cert=True)
    if res.verdict != "PROVED_EQUAL" or res.cert_obj is None:
        raise ProofTreeEmitLimitError(f"a6_sublemma_failed:{res.reason}")
    return builder.add_leaf(lhs_nid, rhs_nid, res.cert_obj, lhs_expr=le, rhs_expr=re_s)


def _emit_rule2_leaf_between_nids(
    builder: ProofTreeBuilder,
    lhs_nid: int,
    rhs_nid: int,
    w: int,
    deadline: float,
) -> Optional[int]:
    """Emit a `RULE2_FALLING_FACTORIAL` leaf step proving `lhs_nid == rhs_nid`."""
    if lhs_nid == rhs_nid:
        return None
    rem = deadline - time.perf_counter()
    if rem <= 0:
        raise ProverTimeout()
    le = builder.to_infix_node(lhs_nid)
    re_s = builder.to_infix_node(rhs_nid)
    if len(le) > MAX_LEAF_EXPR_CHARS or len(re_s) > MAX_LEAF_EXPR_CHARS:
        raise ProofTreeEmitLimitError("leaf_expr_len_limit")
    gl = parse_standalone(le, w)
    gr = parse_standalone(re_s, w)
    vnames = sorted(gl.var_set | gr.var_set)
    dl = parsed_graph_to_expr_dag(gl, vnames)
    dr = parsed_graph_to_expr_dag(gr, vnames)
    res = prove_rule2_certified(dl, dr, w=w, timeout_s=max(0.05, rem), emit_cert=True)
    if res.verdict != "PROVED_EQUAL" or res.cert_obj is None:
        raise ProofTreeEmitLimitError(f"rule2_sublemma_failed:{res.reason}")
    return builder.add_leaf(lhs_nid, rhs_nid, res.cert_obj, lhs_expr=le, rhs_expr=re_s)


def _certify_expand_subdag_rule1_linear(
    builder: ProofTreeBuilder,
    sub: ExprDAG,
    w: int,
    deadline: float,
) -> Optional[Tuple[ExprDAG, int, int, Optional[int]]]:
    """Run `_expand_subdag_rule1_linear(sub, w, deadline)` and emit an exact proof step
    `sub_nid == new_sub_nid` over `sub.var_names` in `builder`.
    """
    t = len(sub.var_names)
    if t > 8:
        return None
    new_sub = nl._expand_subdag_rule1_linear(sub, w=w, deadline=deadline)
    if new_sub is None:
        return None

    mask = (1 << w) - 1
    S = 1 << t
    cfg = ProverConfig(
        w=w,
        state_cap=1024,
        alphabet_cap=8,
        enable_carry_det=True,
        enable_masks=True,
        enable_abstraction=False,
        timeout_s=max(0.05, deadline - time.perf_counter()),
    )
    outer = _collect_outer_nodes(sub)

    atom_list: List[BitMachine] = []
    atom_orig_node: List[int] = []
    atom_to_id: Dict[BitMachine, int] = {}
    inner_w: Dict[int, WeightedExpr] = {}
    inner_b: Dict[int, BitMachine] = {}
    node_to_atom_id: Dict[int, int] = {}

    def intern_atom(b: BitMachine, u: int) -> Dict[Tuple[int, ...], int]:
        if b.is_const:
            v = (b.const_val or 0) & mask
            return {} if v == 0 else {(): v}
        aid = atom_to_id.get(b)
        if aid is None:
            aid = len(atom_list)
            atom_to_id[b] = aid
            atom_list.append(b)
            atom_orig_node.append(u)
        node_to_atom_id[u] = aid
        return {(aid,): 1}

    pmemo: Dict[int, Dict[Tuple[int, ...], int]] = {}
    for u in sub.reachable_nodes():
        if u not in outer:
            continue
        if time.perf_counter() > deadline:
            raise ProverTimeout()
        nd = sub.nodes[u]
        op = nd.op
        if op == "CONST":
            v = nd.val & mask
            pmemo[u] = {} if v == 0 else {(): v}
        elif op == "VAR":
            pmemo[u] = intern_atom(_make_var_bit(nd.lhs, w), u)
        elif op == "NEG":
            pmemo[u] = nl._poly_scale(pmemo[nd.lhs], -1, mask)
        elif op == "NOT":
            pmemo[u] = nl._poly_add(nl._poly_scale(pmemo[nd.lhs], -1, mask), {(): (-1) & mask}, mask, 1)
        elif op == "ADD":
            pmemo[u] = nl._poly_add(pmemo[nd.lhs], pmemo[nd.rhs], mask, 1)
        elif op == "SUB":
            pmemo[u] = nl._poly_add(pmemo[nd.lhs], pmemo[nd.rhs], mask, -1)
        elif op == "MUL":
            pmemo[u] = nl._poly_mul(pmemo[nd.lhs], pmemo[nd.rhs], mask, poly_cap=80_000)
        elif op == "SHL":
            sv = eval_const_z(sub, nd.rhs)
            if sv is None or sv < 0:
                return None
            pmemo[u] = {} if sv >= w else nl._poly_scale(pmemo[nd.lhs], 1 << sv, mask)
        elif op in ("AND", "OR", "XOR"):
            b = nl._compile_inner_bit_dag(sub, u, cfg, deadline, inner_w, inner_b)
            pmemo[u] = intern_atom(b, u)
        else:
            return None

    sub_nid = builder.import_expr_dag(sub)
    new_sub_nid = builder.import_expr_dag(new_sub)
    if sub_nid == new_sub_nid:
        return new_sub, sub_nid, new_sub_nid, None

    poly = pmemo[sub.root]
    if not poly:
        n_stateful = len(atom_list)
        stateful_orig_nodes = list(atom_orig_node)
        mm_info: List[Tuple[int, int]] = []
        old_to_poly: Dict[int, Dict[Tuple[int, ...], int]] = {aid: {(aid,): 1} for aid in range(n_stateful)}
        new_poly: Dict[Tuple[int, ...], int] = {}
    else:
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

            stateful_orig_nodes = []
            old_to_poly = {}
            for aid, b in enumerate(atom_list):
                if b.max_states > 1:
                    sid = len(stateful_orig_nodes)
                    stateful_orig_nodes.append(atom_orig_node[aid])
                    old_to_poly[aid] = {(sid,): 1}
            n_stateful = len(stateful_orig_nodes)

            mm_map: Dict[Tuple[int, int], int] = {}
            mm_info = []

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

            new_poly = {}
            for mon, c in poly.items():
                tp: Dict[Tuple[int, ...], int] = {(): c}
                for aid in mon:
                    tp = nl._poly_mul(tp, old_to_poly[aid], mask, poly_cap=80_000)
                new_poly = nl._poly_add(new_poly, tp, mask, 1)
        else:
            n_stateful = len(atom_list)
            stateful_orig_nodes = list(atom_orig_node)
            mm_info = []
            old_to_poly = {aid: {(aid,): 1} for aid in range(len(atom_list))}
            new_poly = poly

    n_y = n_stateful + len(mm_info)
    y_names = [builder.fresh_var("__j3_y") for _ in range(n_y)]
    y_var_nids = [builder.var(nm) for nm in y_names]

    conc_dag = ExprDAG(sub.var_names)
    conc_vnodes = [conc_dag.var(i) for i in range(t)]
    y_conc_nids: List[int] = []
    for sid in range(n_stateful):
        y_conc_nids.append(builder.import_expr_dag(sub, root_u=stateful_orig_nodes[sid]))
    for bm, sig in mm_info:
        bn = nl._build_bool_sigs_dag(conc_dag, (sig,), conc_vnodes)
        if bm != mask:
            bn = conc_dag.binary("AND", conc_dag.const(nl._signed_w(bm, w)), bn)
        y_conc_nids.append(builder.import_expr_dag(conc_dag, root_u=bn))

    def build_linear_nid(y_nids: Sequence[int], ypoly: Dict[Tuple[int, ...], int]) -> int:
        terms: List[int] = []
        c0 = ypoly.get((), 0)
        if c0 != 0:
            terms.append(builder.const(nl._signed_w(c0, w)))
        for mon, coeff in sorted(ypoly.items()):
            if not mon:
                continue
            yn = y_nids[mon[0]]
            sc = nl._signed_w(coeff, w)
            if sc == 1:
                terms.append(yn)
            elif sc == -1:
                terms.append(builder.unary("NEG", yn))
            else:
                terms.append(builder.binary("MUL", builder.const(sc), yn))
        if not terms:
            return builder.const(0)
        acc = terms[0]
        for tm in terms[1:]:
            acc = builder.binary("ADD", acc, tm)
        return acc

    orig_nids: Dict[int, int] = {}
    cur_nids: Dict[int, int] = {}
    step_at: Dict[int, Optional[int]] = {}
    abs_nids: Dict[int, int] = {}

    for u in sub.reachable_nodes():
        if u not in outer:
            continue
        nd = sub.nodes[u]
        op = nd.op
        orig_u = builder.import_expr_dag(sub, root_u=u)
        orig_nids[u] = orig_u

        if op == "CONST":
            cur_nids[u] = orig_u
            step_at[u] = None
            abs_nids[u] = orig_u
        elif op in ("VAR", "AND", "OR", "XOR"):
            if u not in node_to_atom_id:
                c_val = pmemo[u].get((), 0)
                c_nid = builder.const(nl._signed_w(c_val, w))
                st_u = _emit_a6_leaf_between_nids(builder, orig_u, c_nid, w, deadline)
                cur_nids[u] = c_nid
                step_at[u] = st_u
                abs_nids[u] = c_nid
            else:
                aid = node_to_atom_id[u]
                yp = old_to_poly[aid]
                target_conc = build_linear_nid(y_conc_nids, yp)
                st_u = _emit_a6_leaf_between_nids(builder, orig_u, target_conc, w, deadline)
                cur_nids[u] = target_conc
                step_at[u] = st_u
                abs_nids[u] = build_linear_nid(y_var_nids, yp)
        elif op in ("NEG", "NOT"):
            ch = nd.lhs
            cnid, cstep = builder.lift_unary(op, orig_nids[ch], cur_nids[ch], step_at[ch])
            cur_nids[u] = cnid
            step_at[u] = cstep
            abs_nids[u] = builder.unary(op, abs_nids[ch])
        elif op == "SHL":
            ch = nd.lhs
            rhs_orig = builder.import_expr_dag(sub, root_u=nd.rhs)
            cnid, cstep = builder.lift_binary("SHL", orig_nids[ch], cur_nids[ch], step_at[ch], rhs_orig, rhs_orig, None)
            cur_nids[u] = cnid
            step_at[u] = cstep
            abs_nids[u] = builder.binary("SHL", abs_nids[ch], rhs_orig)
        elif op in ("ADD", "SUB", "MUL"):
            lc, rc = nd.lhs, nd.rhs
            cnid, cstep = builder.lift_binary(
                op,
                orig_nids[lc],
                cur_nids[lc],
                step_at[lc],
                orig_nids[rc],
                cur_nids[rc],
                step_at[rc],
            )
            cur_nids[u] = cnid
            step_at[u] = cstep
            abs_nids[u] = builder.binary(op, abs_nids[lc], abs_nids[rc])
        else:
            return None

    step_decomp = step_at[sub.root]
    p_lhs_nid = abs_nids[sub.root]
    p_rhs_nid = build_linear_nid(y_var_nids, new_poly)

    sigma_y = {y_names[j]: y_conc_nids[j] for j in range(n_y)}
    p_rhs_inst_nid = build_linear_nid(y_conc_nids, new_poly)
    if p_lhs_nid == p_rhs_nid:
        step_poly_inst: Optional[int] = None
    else:
        s_r2 = _emit_rule2_leaf_between_nids(builder, p_lhs_nid, p_rhs_nid, w, deadline)
        step_poly_inst = None if s_r2 is None else builder.add_subst(s_r2, sigma_y)

    if step_poly_inst is not None:
        sl_check, sr_check = builder.step_pairs[step_poly_inst]
        if sl_check != cur_nids[sub.root] or sr_check != p_rhs_inst_nid:
            raise RuntimeError("Internal node mismatch after Rule 2 SUBST in N1d factorization")

    step_reasm = _emit_a6_leaf_between_nids(builder, p_rhs_inst_nid, new_sub_nid, w, deadline)
    total_step = builder.add_trans(builder.add_trans(step_decomp, step_poly_inst), step_reasm)
    return new_sub, sub_nid, new_sub_nid, total_step


def _certify_stateful_universal_linearize(
    builder: ProofTreeBuilder,
    sub: ExprDAG,
    w: int,
    deadline: float,
    forbidden_names: Set[str],
) -> Optional[Tuple[ExprDAG, int, int, Optional[int]]]:
    """Run `_try_stateful_universal_linearize_dag` and emit exact proof step `sub_nid == out_nid`."""
    t = len(sub.var_names)
    if t > 8:
        return None
    c_flags = sub.is_const_flags()
    reach = sub.reachable_nodes()
    has_ar = [False] * len(sub.nodes)
    for u in reach:
        nd = sub.nodes[u]
        if c_flags[u] or nd.op == "VAR":
            has_ar[u] = False
        elif nd.op == "NEG":
            has_ar[u] = True
        elif nd.op == "NOT":
            has_ar[u] = has_ar[nd.lhs]
        elif nd.op in ("ADD", "SUB", "MUL", "SHL"):
            has_ar[u] = True
        else:
            has_ar[u] = has_ar[nd.lhs] or has_ar[nd.rhs]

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
        w=w,
        state_cap=1024,
        alphabet_cap=8,
        enable_carry_det=True,
        enable_masks=True,
        enable_abstraction=False,
        timeout_s=max(0.05, deadline - time.perf_counter()),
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
            bm = nl._compile_inner_bit_dag(sub, cn, cfg, deadline, inner_w, inner_b)
        except Exception:
            return None
        fnm = atom_to_fresh_name.get(bm)
        if fnm is None:
            if len(atom_to_fresh_name) >= 4:
                return None
            while True:
                cand_nm = f"__j1_n1d_u{fresh_counter}__"
                fresh_counter += 1
                if cand_nm not in used_names and cand_nm not in builder._used_vars:
                    used_names.add(cand_nm)
                    builder._used_vars.add(cand_nm)
                    fnm = cand_nm
                    break
            atom_to_fresh_name[bm] = fnm
            fresh_name_to_node[fnm] = cn
        node_to_fresh_name[cn] = fnm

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

    if nl._expand_subdag_rule1_linear(abs_dag, w=w, deadline=deadline) is None:
        return None

    cand_rep_nid: Dict[str, int] = {
        fnm: builder.import_expr_dag(sub, root_u=cn0) for fnm, cn0 in fresh_name_to_node.items()
    }
    cand_align_step: Dict[int, Optional[int]] = {}
    for cn, fnm in node_to_fresh_name.items():
        orig_cn_nid = builder.import_expr_dag(sub, root_u=cn)
        rep_nid = cand_rep_nid[fnm]
        cand_align_step[cn] = _emit_a6_leaf_between_nids(builder, orig_cn_nid, rep_nid, w, deadline)

    align_orig: Dict[Tuple[int, bool], int] = {}
    align_cur: Dict[Tuple[int, bool], int] = {}
    align_step: Dict[Tuple[int, bool], Optional[int]] = {}
    stk2: List[Tuple[int, bool, bool]] = [(sub.root, False, False)]
    while stk2:
        u, ubw, done = stk2.pop()
        key = (u, ubw)
        if key in align_cur:
            continue
        orig_u_nid = builder.import_expr_dag(sub, root_u=u)
        if ubw and u in node_to_fresh_name:
            fnm = node_to_fresh_name[u]
            align_orig[key] = orig_u_nid
            align_cur[key] = cand_rep_nid[fnm]
            align_step[key] = cand_align_step[u]
            continue
        nd = sub.nodes[u]
        if nd.op in ("VAR", "CONST"):
            align_orig[key] = orig_u_nid
            align_cur[key] = orig_u_nid
            align_step[key] = None
        elif nd.op in UNARY_OPS:
            ck = (nd.lhs, ubw)
            if not done:
                stk2.append((u, ubw, True))
                stk2.append((nd.lhs, ubw, False))
            else:
                cnid, cst = builder.lift_unary(nd.op, align_orig[ck], align_cur[ck], align_step[ck])
                align_orig[key] = orig_u_nid
                align_cur[key] = cnid
                align_step[key] = cst
        else:
            child_ubw = True if nd.op in ("AND", "OR", "XOR") else ubw
            lk = (nd.lhs, child_ubw)
            rk = (nd.rhs, child_ubw)
            if not done:
                stk2.append((u, ubw, True))
                stk2.append((nd.rhs, child_ubw, False))
                stk2.append((nd.lhs, child_ubw, False))
            else:
                cnid, cst = builder.lift_binary(
                    nd.op,
                    align_orig[lk],
                    align_cur[lk],
                    align_step[lk],
                    align_orig[rk],
                    align_cur[rk],
                    align_step[rk],
                )
                align_orig[key] = orig_u_nid
                align_cur[key] = cnid
                align_step[key] = cst

    sub_nid = align_orig[(sub.root, False)]
    step_align = align_step[(sub.root, False)]

    abs_res = _certify_expand_subdag_rule1_linear(builder, abs_dag, w, deadline)
    if abs_res is None:
        return None
    lin_abs, _abs_nid, _lin_abs_nid, step_abs = abs_res

    out = ExprDAG(sub.var_names)
    orig_var_nodes = {i: out.var(i) for i in range(len(sub.var_names))}
    var_remap_for_lin: Dict[int, int] = {}
    for vid, vnm in enumerate(lin_abs.var_names):
        if vnm in fresh_name_to_node:
            var_remap_for_lin[vid] = nl._copy_subdag_into(out, sub, fresh_name_to_node[vnm], orig_var_nodes)
        else:
            var_remap_for_lin[vid] = out.var(vnm)
    out.root = nl._copy_subdag_into(out, lin_abs, lin_abs.root, var_remap_for_lin)
    out_nid = builder.import_expr_dag(out)

    step_inst = None if step_abs is None else builder.add_subst(step_abs, cand_rep_nid)
    total_step = builder.add_trans(step_align, step_inst)
    return out, sub_nid, out_nid, total_step


def simplify_dag_n1d_certified(
    builder: ProofTreeBuilder,
    src: ExprDAG,
    w: int,
    deadline: float,
    forbidden_names: Set[str],
) -> Tuple[ExprDAG, int, int, Optional[int], int, bool]:
    """Bottom-up `simplify_dag_n1d` emitting an exact proof step `src_root_nid == dst_root_nid`.

    Returns `(dst_dag, src_root_nid, dst_root_nid, proof_step_or_None, replacements_made, hit_side_budget)`.
    """
    forb = set(src.var_names) | set(forbidden_names)
    dst = ExprDAG(src.var_names)
    dst_flags: Dict[int, Tuple[bool, bool, bool]] = {}
    simp_memo: Dict[int, Tuple[int, int, int, Optional[int]]] = {}

    src_to_dst: Dict[int, int] = {}
    src_orig_nid: Dict[int, int] = {}
    dst_nid_map: Dict[int, int] = {}
    src_step_map: Dict[int, Optional[int]] = {}
    replacements = 0
    hit_budget = False

    def get_dst_nid(d_u: int) -> int:
        nid = dst_nid_map.get(d_u)
        if nid is None:
            nid = builder.import_expr_dag(dst, root_u=d_u)
            dst_nid_map[d_u] = nid
        return nid

    def try_simplify_dst_node(d_u: int) -> Tuple[int, Optional[int]]:
        nonlocal replacements, hit_budget
        cached = simp_memo.get(d_u)
        if cached is not None:
            return cached[0], cached[3]
        if time.perf_counter() > deadline:
            hit_budget = True
            du_nid = get_dst_nid(d_u)
            simp_memo[d_u] = (d_u, du_nid, du_nid, None)
            return d_u, None

        sub, active_orig, _ = nl._extract_subdag(dst, d_u)
        try:
            cert_sub = _certify_expand_subdag_rule1_linear(builder, sub, w, deadline)
            if cert_sub is None and time.perf_counter() <= deadline:
                cert_sub = _certify_stateful_universal_linearize(builder, sub, w, deadline, forb)
        except ProverTimeout:
            hit_budget = True
            cert_sub = None

        if cert_sub is None:
            if time.perf_counter() > deadline:
                hit_budget = True
            du_nid = get_dst_nid(d_u)
            simp_memo[d_u] = (d_u, du_nid, du_nid, None)
            return d_u, None

        new_sub, sub_nid, new_sub_nid, step_sub = cert_sub
        var_remap = {new_i: dst.var(orig_v) for new_i, orig_v in enumerate(active_orig)}
        new_du = nl._copy_subdag_into(dst, new_sub, new_sub.root, var_remap)
        dst_nid_map[d_u] = sub_nid
        dst_nid_map[new_du] = new_sub_nid
        simp_memo[d_u] = (new_du, sub_nid, new_sub_nid, step_sub)
        simp_memo[new_du] = (new_du, new_sub_nid, new_sub_nid, None)
        replacements += 1
        return new_du, step_sub

    for u in src.reachable_nodes():
        nd = src.nodes[u]
        op = nd.op
        orig_u_nid = builder.import_expr_dag(src, root_u=u)
        src_orig_nid[u] = orig_u_nid

        if op == "VAR":
            du = dst.var(nd.lhs)
            src_to_dst[u] = du
            dst_nid_map[du] = orig_u_nid
            src_step_map[u] = None
        elif op == "CONST":
            du = dst.const(nd.val)
            src_to_dst[u] = du
            dst_nid_map[du] = orig_u_nid
            src_step_map[u] = None
        elif op in UNARY_OPS:
            ch = nd.lhs
            d_ch = src_to_dst[ch]
            du = dst.unary(op, d_ch)
            cnid, cst = builder.lift_unary(op, src_orig_nid[ch], get_dst_nid(d_ch), src_step_map[ch])
            src_to_dst[u] = du
            dst_nid_map[du] = cnid
            src_step_map[u] = cst
        else:
            l_u, r_u = nd.lhs, nd.rhs
            dl = src_to_dst[l_u]
            dr = src_to_dst[r_u]
            sl_step = src_step_map[l_u]
            sr_step = src_step_map[r_u]

            _lc, lm, lmb = nl._node_flags(dst, dl, dst_flags)
            _rc, rm, rmb = nl._node_flags(dst, dr, dst_flags)
            is_bw = op in ("AND", "OR", "XOR")
            would_be_mb = (lmb or rmb or lm or rm) if is_bw else (lmb or rmb)
            if would_be_mb:
                if lm and not lmb:
                    dl_new, s_simp_l = try_simplify_dst_node(dl)
                    if dl_new != dl:
                        sl_step = builder.add_trans(sl_step, s_simp_l)
                        dl = dl_new
                if rm and not rmb:
                    dr_new, s_simp_r = try_simplify_dst_node(dr)
                    if dr_new != dr:
                        sr_step = builder.add_trans(sr_step, s_simp_r)
                        dr = dr_new

            du = dst.binary(op, dl, dr)
            cnid, cst = builder.lift_binary(
                op,
                src_orig_nid[l_u],
                get_dst_nid(dl),
                sl_step,
                src_orig_nid[r_u],
                get_dst_nid(dr),
                sr_step,
            )
            src_to_dst[u] = du
            dst_nid_map[du] = cnid
            src_step_map[u] = cst

    root_d = src_to_dst[src.root]
    root_step = src_step_map[src.root]
    _c, m_root, mb_root = nl._node_flags(dst, root_d, dst_flags)
    if m_root and not mb_root:
        root_new, s_simp_root = try_simplify_dst_node(root_d)
        if root_new != root_d:
            root_step = builder.add_trans(root_step, s_simp_root)
            root_d = root_new

    dst.root = root_d
    return dst, src_orig_nid[src.root], get_dst_nid(root_d), root_step, replacements, hit_budget
