"""Formalized width-parametric N1 (2-regular / layered Howell linear representation) fallback stage.

Upgrades over explore/n1_regular/linear_rep.py per DIRECTIVE_04 §§3.1, 3.3:
  - Operates directly on aligned ExprDAG (supports **, arbitrary width 1 <= w <= 64).
  - Rejects negative constant shifts cleanly with UNKNOWN("negative_shift").
  - Strictly enforces §3.1 counterexample law: when Howell propagation proves non-zero,
    searches <= 10,000 structured + random inputs at width w and confirms via eval_dag_scalar;
    never returns REFUTED without a confirmed counterexample.
  - Marks proved output as `cert_type = "N1_uncertified"` (never falsely labeled certified).
"""

from __future__ import annotations

import time
from dataclasses import dataclass
from typing import Dict, List, Optional, Tuple

import numpy as np

from src.joint.howell import HowellSubmodule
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
from src.ir import UNARY_OPS, ExprDAG, align_var_names
from src.joint.common import (
    confirm_counterexample,
    eval_const_z,
    find_counterexample_probes,
    has_negative_const_shift,
)


@dataclass
class N1StageResult:
    verdict: str  # "PROVED_EQUAL", "REFUTED", "UNKNOWN"
    reason: Optional[str]
    cert_type: Optional[str] = None
    counterexample: Optional[Dict[str, int]] = None
    elapsed_ms: float = 0.0
    max_dim: int = 0
    max_howell_rows: int = 0


class _N1CapError(Exception):
    pass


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
                    raise _N1CapError("poly_term_cap")
    return out


def _bit_eval_layer(b: BitMachine, i: int, q: int, full_sig: int, t_active: int) -> Tuple[int, int]:
    """Evaluate BitMachine `b` (whose streams are in 0..t_active-1) at layer i, state q, full_sig."""
    sub_sig = 0
    for pos, vid in enumerate(b.streams):
        if (full_sig >> vid) & 1:
            sub_sig |= 1 << pos
    bit = (b.outs[i][q] >> sub_sig) & 1
    nq = 0 if (i == b.w - 1 or b.nexts[i] is None) else b.nexts[i][q][sub_sig]
    return bit, nq


def _is_layer_invariant_1state(b: BitMachine) -> bool:
    if b.max_states != 1:
        return False
    o0 = b.outs[0][0]
    return all(b.outs[i][0] == o0 for i in range(1, b.w))


def _compile_inner_to_bit(
    dag: ExprDAG,
    root_u: int,
    cfg: ProverConfig,
    deadline: float,
    inner_w_memo: Dict[int, WeightedExpr],
    inner_b_memo: Dict[int, BitMachine],
) -> BitMachine:
    """Compile a carry-bounded inner subtree rooted at `root_u` to a minimized BitMachine."""
    if root_u in inner_b_memo:
        return inner_b_memo[root_u]
    w = cfg.w
    mask = (1 << w) - 1

    # Gather reachable nodes from root_u
    vis = [False] * len(dag.nodes)
    stk = [root_u]
    vis[root_u] = True
    while stk:
        cur = stk.pop()
        if cur in inner_w_memo:
            continue
        nd = dag.nodes[cur]
        if nd.op in UNARY_OPS:
            if not vis[nd.lhs]:
                vis[nd.lhs] = True
                stk.append(nd.lhs)
        elif nd.op not in ("VAR", "CONST"):
            if not vis[nd.lhs]:
                vis[nd.lhs] = True
                stk.append(nd.lhs)
            if not vis[nd.rhs]:
                vis[nd.rhs] = True
                stk.append(nd.rhs)

    def get_b(u: int) -> BitMachine:
        b = inner_b_memo.get(u)
        if b is not None:
            return b
        b = weighted_to_bit(inner_w_memo[u], cfg, deadline)
        inner_b_memo[u] = b
        return b

    for u, seen in enumerate(vis):
        if not seen or u in inner_w_memo:
            continue
        if time.perf_counter() > deadline:
            raise ProverTimeout()
        nd = dag.nodes[u]
        op = nd.op
        if op == "VAR":
            b = _make_var_bit(nd.lhs, w)
            inner_b_memo[u] = b
            inner_w_memo[u] = WeightedExpr.from_bit(b)
        elif op == "CONST":
            c = nd.val & mask
            inner_b_memo[u] = _make_const_bit(c, w)
            inner_w_memo[u] = WeightedExpr.const(w, c)
        elif op == "NEG":
            inner_w_memo[u] = inner_w_memo[nd.lhs].neg()
        elif op == "NOT":
            inner_w_memo[u] = inner_w_memo[nd.lhs].bit_not_weighted()
            if nd.lhs in inner_b_memo:
                inner_b_memo[u] = bit_not(inner_b_memo[nd.lhs])
        elif op == "ADD":
            inner_w_memo[u] = inner_w_memo[nd.lhs].add(inner_w_memo[nd.rhs])
        elif op == "SUB":
            inner_w_memo[u] = inner_w_memo[nd.lhs].sub(inner_w_memo[nd.rhs])
        elif op == "MUL":
            wl, wr = inner_w_memo[nd.lhs], inner_w_memo[nd.rhs]
            if wl.is_pure_const():
                inner_w_memo[u] = wr.scale(wl.K)
            elif wr.is_pure_const():
                inner_w_memo[u] = wl.scale(wr.K)
            else:
                raise _N1CapError("mul_inside_bitwise")
        elif op == "SHL":
            wl, wr = inner_w_memo[nd.lhs], inner_w_memo[nd.rhs]
            if not wr.is_pure_const():
                raise _N1CapError("nonconst_shl")
            sv = eval_const_z(dag, nd.rhs)
            if sv is None or sv < 0:
                raise _N1CapError("negative_shift")
            inner_w_memo[u] = WeightedExpr.const(w, 0) if sv >= w else wl.scale(1 << sv)
        elif op in ("AND", "OR", "XOR"):
            b1 = get_b(nd.lhs)
            b2 = get_b(nd.rhs)
            b = bit_binary_op(op, b1, b2, cfg, deadline)
            inner_b_memo[u] = b
            inner_w_memo[u] = WeightedExpr.from_bit(b)
        else:
            raise _N1CapError(f"unsupported_op:{op}")

    return get_b(root_u)


def prove_n1_fallback(
    d1: ExprDAG,
    d2: ExprDAG,
    w: int = 64,
    dim_cap: int = 2048,
    state_cap: int = 1024,
    alphabet_cap: int = 8,
    timeout_s: float = 10.0,
) -> N1StageResult:
    """Prove or refute (with confirmed CEX only!) mul-outside-bitwise pair mod 2^w via Howell propagation."""
    t0 = time.perf_counter()
    deadline = t0 + timeout_s
    assert 1 <= w <= 64
    d1, d2, names = align_var_names(d1, d2)

    if has_negative_const_shift(d1) or has_negative_const_shift(d2):
        return N1StageResult("UNKNOWN", "negative_shift", elapsed_ms=(time.perf_counter() - t0) * 1000.0)

    # Compact to active variables only
    active = sorted(set(d1.active_var_indices()) | set(d2.active_var_indices()))
    t = len(active)
    if t > alphabet_cap:
        return N1StageResult("UNKNOWN", "alphabet_cap", elapsed_ms=(time.perf_counter() - t0) * 1000.0)

    act_names = [names[i] for i in active]
    old_to_act = {old: new for new, old in enumerate(active)}

    def compact(src: ExprDAG) -> ExprDAG:
        dst = ExprDAG(act_names)
        o2n: Dict[int, int] = {}
        for u in src.reachable_nodes():
            nd = src.nodes[u]
            if nd.op == "VAR":
                o2n[u] = dst.var(old_to_act[nd.lhs])
            elif nd.op == "CONST":
                o2n[u] = dst.const(nd.val)
            elif nd.op in UNARY_OPS:
                o2n[u] = dst.unary(nd.op, o2n[nd.lhs])
            else:
                o2n[u] = dst.binary(nd.op, o2n[nd.lhs], o2n[nd.rhs])
        dst.root = o2n[src.root]
        return dst

    c1 = compact(d1)
    c2 = compact(d2)
    mask = (1 << w) - 1
    S = 1 << t
    cfg = ProverConfig(
        w=w, state_cap=state_cap, alphabet_cap=alphabet_cap, enable_carry_det=True, enable_masks=True, enable_abstraction=False, timeout_s=timeout_s
    )

    atom_list: List[BitMachine] = []
    atom_to_id: Dict[BitMachine, int] = {}

    def intern_atom(b: BitMachine) -> Dict[Tuple[int, ...], int]:
        if b.is_const:
            assert b.const_val is not None
            v = b.const_val & mask
            return {} if v == 0 else {(): v}
        aid = atom_to_id.get(b)
        if aid is None:
            aid = len(atom_list)
            atom_list.append(b)
            atom_to_id[b] = aid
        return {(aid,): 1}

    def expand_outer(dag: ExprDAG) -> Dict[Tuple[int, ...], int]:
        outer: set[int] = set()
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

        inner_w: Dict[int, WeightedExpr] = {}
        inner_b: Dict[int, BitMachine] = {}
        pmemo: Dict[int, Dict[Tuple[int, ...], int]] = {}
        for u in dag.reachable_nodes():
            if u not in outer:
                continue
            if time.perf_counter() > deadline:
                raise ProverTimeout()
            nd = dag.nodes[u]
            op = nd.op
            if op == "CONST":
                v = nd.val & mask
                pmemo[u] = {} if v == 0 else {(): v}
            elif op == "VAR":
                pmemo[u] = intern_atom(_make_var_bit(nd.lhs, w))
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
                pmemo[u] = _poly_mul(pmemo[nd.lhs], pmemo[nd.rhs], mask, poly_cap=dim_cap * 8)
            elif op == "SHL":
                sv = eval_const_z(dag, nd.rhs)
                if sv is None or sv < 0:
                    raise _N1CapError("negative_shift")
                pmemo[u] = {} if sv >= w else _poly_scale(pmemo[nd.lhs], 1 << sv, mask)
            elif op in ("AND", "OR", "XOR"):
                b = _compile_inner_to_bit(dag, u, cfg, deadline, inner_w, inner_b)
                pmemo[u] = intern_atom(b)
            else:
                raise _N1CapError(f"unsupported_op:{op}")
        return pmemo[dag.root]

    try:
        p1 = expand_outer(c1)
        p2 = expand_outer(c2)
        poly = _poly_add(p1, p2, mask, -1)
    except ProverTimeout:
        return N1StageResult("UNKNOWN", "timeout", elapsed_ms=(time.perf_counter() - t0) * 1000.0)
    except (StateCapExceeded, AlphabetCapExceeded, _N1CapError) as exc:
        return N1StageResult("UNKNOWN", str(exc) or "cap", elapsed_ms=(time.perf_counter() - t0) * 1000.0)

    if not poly:
        return N1StageResult("PROVED_EQUAL", None, "N1_uncertified", None, (time.perf_counter() - t0) * 1000.0, 1, 0)

    # Minterm compression when stateless layer-invariant atoms outnumber 2^t - 1
    sl_ids = [aid for aid, b in enumerate(atom_list) if _is_layer_invariant_1state(b)]
    if t > 0 and len(sl_ids) > S - 1:
        new_atoms: List[BitMachine] = []
        old_to_poly: Dict[int, Dict[Tuple[int, ...], int]] = {}
        for aid, b in enumerate(atom_list):
            if not _is_layer_invariant_1state(b):
                nid = len(new_atoms)
                new_atoms.append(b)
                old_to_poly[aid] = {(nid,): 1}
        mt_ids: Dict[int, int] = {}
        all_streams = tuple(range(t))
        for aid in sl_ids:
            b = atom_list[aid]
            tt = [0] * S
            for sig in range(S):
                tt[sig] = _bit_eval_layer(b, 0, 0, sig, t)[0]
            b0 = tt[0]
            p_at: Dict[Tuple[int, ...], int] = {}
            if b0:
                p_at[()] = (-1) & mask
            for sig in range(1, S):
                coeff = (tt[sig] - b0) & mask
                if coeff != 0:
                    mid = mt_ids.get(sig)
                    if mid is None:
                        om = 1 << sig
                        ma = BitMachine(
                            w,
                            all_streams,
                            tuple((om,) for _ in range(w)),
                            tuple(((0,) * S,) for _ in range(w - 1)) + (None,),
                        )
                        mid = len(new_atoms)
                        new_atoms.append(ma)
                        mt_ids[sig] = mid
                    p_at[(mid,)] = coeff
            old_to_poly[aid] = p_at
        try:
            new_poly: Dict[Tuple[int, ...], int] = {}
            for mon, c in poly.items():
                term_p: Dict[Tuple[int, ...], int] = {(): c}
                for aid in mon:
                    term_p = _poly_mul(term_p, old_to_poly[aid], mask, poly_cap=dim_cap * 8)
                new_poly = _poly_add(new_poly, term_p, mask, 1)
        except _N1CapError as exc:
            return N1StageResult("UNKNOWN", str(exc), elapsed_ms=(time.perf_counter() - t0) * 1000.0)
        atom_list = new_atoms
        poly = new_poly
        if not poly:
            return N1StageResult("PROVED_EQUAL", None, "N1_uncertified", None, (time.perf_counter() - t0) * 1000.0, 1, 0)

    def _refute_with_confirmed_cex(max_dim_v: int, max_rows_v: int) -> N1StageResult:
        # DIRECTIVE_04 §3.1: MUST confirm counterexample via reference evaluator using <= 10,000 probes!
        cex = find_counterexample_probes(d1, d2, names, w=w, max_probes=10_000)
        ms = (time.perf_counter() - t0) * 1000.0
        if cex is not None:
            return N1StageResult("REFUTED", None, None, cex, ms, max_dim_v, max_rows_v)
        return N1StageResult("UNKNOWN", "n1_refuted_without_cex", None, None, ms, max_dim_v, max_rows_v)

    max_deg = max(len(m) for m in poly.keys())
    if max_deg == 0:
        cex0 = confirm_counterexample(d1, d2, names, {nm: 0 for nm in names}, w)
        if cex0 is not None:
            return N1StageResult("REFUTED", None, None, cex0, (time.perf_counter() - t0) * 1000.0, 1, 1)
        return _refute_with_confirmed_cex(1, 1)

    # Precompute dense bit/next lookup over full alphabet S for every atom in atom_list
    # (fast O(1) lookup inside propagation loop!)
    atom_outs_dense: List[List[List[Tuple[int, int]]]] = []
    for b in atom_list:
        per_layer = []
        for i in range(w):
            n_q = len(b.outs[i])
            layer_q = []
            for q in range(n_q):
                row = [_bit_eval_layer(b, i, q, sig, t) for sig in range(S)]
                layer_q.append(row)
            per_layer.append(layer_q)
        atom_outs_dense.append(per_layer)

    init_mons = sorted({tuple((aid, 0) for aid in mon) for mon in poly.keys()})
    cur_basis: List[Tuple[Tuple[int, int], ...]] = [()] + [m for m in init_mons if m != ()]
    cur_idx = {m: idx for idx, m in enumerate(cur_basis)}
    if len(cur_basis) > dim_cap:
        return N1StageResult("UNKNOWN", "dim_cap", elapsed_ms=(time.perf_counter() - t0) * 1000.0, max_dim=len(cur_basis))

    v0 = np.zeros(len(cur_basis), dtype=np.uint64)
    for mon, c in poly.items():
        v0[cur_idx[tuple((aid, 0) for aid in mon)]] = np.uint64(c & mask)

    sub = HowellSubmodule(len(cur_basis), w)
    sub.insert(v0)
    max_dim = len(cur_basis)
    max_rows = len(sub.pivots)
    mask_u64 = np.uint64(mask)

    for i in range(w):
        if time.perf_counter() > deadline:
            return N1StageResult("UNKNOWN", "timeout", elapsed_ms=(time.perf_counter() - t0) * 1000.0, max_dim=max_dim, max_howell_rows=max_rows)
        gen_rows = sub.generator_rows()
        if not gen_rows:
            return N1StageResult("PROVED_EQUAL", None, "N1_uncertified", None, (time.perf_counter() - t0) * 1000.0, max_dim, max_rows)

        for gr in gen_rows:
            if int(gr[0]) != 0 and not np.any(gr[1:]):
                return _refute_with_confirmed_cex(max_dim, max_rows)

        active_cols = [col for col in range(len(cur_basis)) if any(int(gr[col]) != 0 for gr in gen_rows)]
        is_last = i == w - 1
        next_step = i + 1
        next_basis: List[Tuple[Tuple[int, int], ...]] = [()]
        next_idx: Dict[Tuple[Tuple[int, int], ...], int] = {(): 0}
        trans_by_sig: List[Dict[int, List[Tuple[int, int]]]] = [{} for _ in range(S)]

        for col in active_cols:
            mon = cur_basis[col]
            if not mon:
                for sig in range(S):
                    trans_by_sig[sig][col] = [(0, 1)]
                continue
            for sig in range(S):
                terms_acc: Dict[Tuple[Tuple[int, int], ...], int] = {(): 1}
                for aid, q in mon:
                    bit, nq = atom_outs_dense[aid][i][q][sig]
                    nxt_acc: Dict[Tuple[Tuple[int, int], ...], int] = {}
                    for m_part, cp in terms_acc.items():
                        if bit:
                            nv = (nxt_acc.get(m_part, 0) + cp) & mask
                            if nv:
                                nxt_acc[m_part] = nv
                            else:
                                nxt_acc.pop(m_part, None)
                        if not is_last:
                            m2 = tuple(sorted(m_part + ((aid, nq),)))
                            if len(m2) * next_step < w:
                                nv2 = (nxt_acc.get(m2, 0) + (cp << 1)) & mask
                                if nv2:
                                    nxt_acc[m2] = nv2
                                else:
                                    nxt_acc.pop(m2, None)
                    terms_acc = nxt_acc
                    if not terms_acc:
                        break
                col_entries: List[Tuple[int, int]] = []
                for nm, nc in terms_acc.items():
                    nidx = next_idx.get(nm)
                    if nidx is None:
                        nidx = len(next_basis)
                        if nidx >= dim_cap:
                            return N1StageResult("UNKNOWN", "dim_cap", elapsed_ms=(time.perf_counter() - t0) * 1000.0, max_dim=nidx, max_howell_rows=max_rows)
                        next_idx[nm] = nidx
                        next_basis.append(nm)
                    col_entries.append((nidx, nc))
                if col_entries:
                    trans_by_sig[sig][col] = col_entries

        d_next = len(next_basis)
        if d_next > max_dim:
            max_dim = d_next
        next_sub = HowellSubmodule(d_next, w)
        G_act = np.vstack(gen_rows)[:, active_cols]
        act_pos = {col: pos for pos, col in enumerate(active_cols)}
        n_act = len(active_cols)

        for sig in range(S):
            if (sig & 7) == 0 and time.perf_counter() > deadline:
                return N1StageResult("UNKNOWN", "timeout", elapsed_ms=(time.perf_counter() - t0) * 1000.0, max_dim=max_dim, max_howell_rows=max_rows)
            tsig = trans_by_sig[sig]
            if not tsig:
                continue
            M_act = np.zeros((n_act, d_next), dtype=np.uint64)
            for col, entries in tsig.items():
                p = act_pos[col]
                for nidx, nc in entries:
                    M_act[p, nidx] = np.uint64(nc)
            out_mat = G_act @ M_act
            if w < 64:
                out_mat &= mask_u64
            for r_i in range(out_mat.shape[0]):
                row_vec = out_mat[r_i]
                if np.any(row_vec):
                    next_sub.insert(row_vec)

        cur_basis = next_basis
        sub = next_sub
        if len(sub.pivots) > max_rows:
            max_rows = len(sub.pivots)

    for gr in sub.generator_rows():
        if int(gr[0]) != 0:
            return _refute_with_confirmed_cex(max_dim, max_rows)
    return N1StageResult("PROVED_EQUAL", None, "N1_uncertified", None, (time.perf_counter() - t0) * 1000.0, max_dim, max_rows)
