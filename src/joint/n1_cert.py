"""Production single-pass Stage 6 (`N1_LAYERED_SUBMODULE`, Option 乙) prover and certificate emitter.

Conforms to `docs/CERTIFICATE_FORMAT.md` §8 and enforces DIRECTIVE_08A §§3.1–3.3:
  - Zero imports from `explore/`.
  - Single-pass proving and `N1_LAYERED_SUBMODULE` certificate emission.
  - Precomputes active-column transitions `T_{col, sig}` once per `(col, sig)` per layer while
    populating `next_basis` in exact `(g_idx, sig)` order, yielding byte-identical certificates
    with faster multi-generator propagation.
  - Enforces §3.2 counterexample discipline: `REFUTED` is returned ONLY when `confirm_cex_on_orig=True`
    (called directly on the original expression pair) AND a concrete counterexample is confirmed
    via `confirm_counterexample` on `(d1, d2)`. On any abstracted/healed subproblem
    (`confirm_cex_on_orig=False`), non-zero terminal submodules return `UNKNOWN`.
"""

from __future__ import annotations

from dataclasses import dataclass
import time
from typing import Any, Dict, List, Optional, Set, Tuple

import numpy as np

from src.automata import AlphabetCapExceeded, BitMachine, ProverConfig, ProverTimeout, StateCapExceeded
from src.ir import BINARY_OPS, UNARY_OPS, ExprDAG
from src.joint.a6_cert import AtomProofBuilder, compile_dag_with_proof
from src.joint.common import (
    confirm_counterexample,
    eval_const_z,
    find_counterexample_probes,
    has_negative_const_shift,
)
from src.joint.howell import HowellSubmodule
from tools.verify_cert_standalone import (
    ALLOWED_TREE_BINARY_OPS,
    ALLOWED_TREE_UNARY_OPS,
    CanonicalAstInterner,
    MAX_COORD_LEN,
    MAX_LAYER_BASIS,
    MAX_LAYER_GENS,
    MAX_N1_LAYERS,
    MAX_N1_VARS,
    MAX_TRANS_TERMS,
    POLY_CAP,
    ParsedGraph,
    StandaloneParseError,
    VerifierLimitError,
    _minterm_formula,
    _pure_bool_tts,
    _tt_to_minterm_poly,
    canonical_ast_key,
    parse_standalone,
)

StatePair = Tuple[int, int]
StateMon = Tuple[StatePair, ...]
Poly = Dict[Tuple[int, ...], int]


@dataclass
class N1CertResult:
    verdict: str  # "PROVED_EQUAL" | "REFUTED" | "UNKNOWN"
    emitted: bool
    reason: Optional[str]
    cert_obj: Optional[Dict[str, Any]]
    counterexample: Optional[Dict[str, int]] = None
    prove_ms: float = 0.0


def parsed_graph_to_expr_dag(g: ParsedGraph, var_names: List[str]) -> ExprDAG:
    """Convert a validated `ParsedGraph` into `ExprDAG` over `var_names`."""
    dag = ExprDAG(var_names)
    memo: Dict[int, int] = {}
    stk: List[Tuple[int, bool]] = [(g.root, False)]
    while stk:
        u, done = stk.pop()
        if u in memo:
            continue
        nd = g.nodes[u]
        op = nd.op
        if op == "VAR":
            memo[u] = dag.var(nd.var_name)
        elif op == "CONST":
            memo[u] = dag.const(nd.val)
        elif op in UNARY_OPS:
            if not done:
                stk.append((u, True))
                stk.append((nd.lhs, False))
            else:
                memo[u] = dag.unary(op, memo[nd.lhs])
        elif op in BINARY_OPS:
            if not done:
                stk.append((u, True))
                stk.append((nd.rhs, False))
                stk.append((nd.lhs, False))
            else:
                memo[u] = dag.binary(op, memo[nd.lhs], memo[nd.rhs])
        else:
            raise StandaloneParseError(f"[UNSUPPORTED_OP] {op}")
    dag.root = memo[g.root]
    return dag


def _export_subdag(dag: ExprDAG, root_u: int) -> Dict[str, Any]:
    vis = [False] * len(dag.nodes)
    stk = [root_u]
    vis[root_u] = True
    while stk:
        u = stk.pop()
        nd = dag.nodes[u]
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
    nodes = [
        {"id": u, "op": dag.nodes[u].op, "lhs": dag.nodes[u].lhs, "rhs": dag.nodes[u].rhs, "val": dag.nodes[u].val}
        for u, seen in enumerate(vis)
        if seen
    ]
    return {"root": root_u, "nodes": nodes}


def _poly_add(p1: Poly, p2: Poly, mask: int, sign: int = 1) -> Poly:
    out = dict(p1)
    for m, c in p2.items():
        nv = (out.get(m, 0) + sign * c) & mask
        if nv == 0:
            out.pop(m, None)
        else:
            out[m] = nv
    if len(out) > POLY_CAP:
        raise ValueError("poly_term_cap")
    return out


def _poly_scale(p: Poly, fac: int, mask: int) -> Poly:
    f = fac & mask
    if f == 0:
        return {}
    return {m: (c * f) & mask for m, c in p.items() if (c * f) & mask}


def _poly_mul(p1: Poly, p2: Poly, mask: int) -> Poly:
    if not p1 or not p2:
        return {}
    out: Poly = {}
    for m1, c1 in p1.items():
        for m2, c2 in p2.items():
            if len(m1) + len(m2) > MAX_COORD_LEN:
                raise ValueError("coord_len_cap")
            mon = tuple(sorted(m1 + m2))
            nv = (out.get(mon, 0) + c1 * c2) & mask
            if nv == 0:
                out.pop(mon, None)
            else:
                out[mon] = nv
                if len(out) > POLY_CAP:
                    raise ValueError("poly_term_cap")
    return out


def _is_1state_inv(b: BitMachine) -> bool:
    if b.max_states != 1:
        return False
    o0 = b.outs[0][0]
    return all(b.outs[i][0] == o0 for i in range(1, b.w))


def _bm_full_tt(b: BitMachine, total_t: int) -> Tuple[int, ...]:
    S = 1 << total_t
    o0 = b.outs[0][0]
    out = [0] * S
    for sig in range(S):
        ss = 0
        for pos, vid in enumerate(b.streams):
            if (sig >> vid) & 1:
                ss |= 1 << pos
        out[sig] = (o0 >> ss) & 1
    return tuple(out)


def _outer_nodes_dag(dag: ExprDAG) -> Set[int]:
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


def prove_n1_certified(
    obf: str,
    out_expr: str,
    w: int = 64,
    timeout_s: float = 10.0,
    confirm_cex_on_orig: bool = False,
    allow_nonzero_forgery: bool = False,
    force_empty_layers_forgery: bool = False,
) -> N1CertResult:
    """Single-pass Stage 6 (`N1`) prover + `N1_LAYERED_SUBMODULE` v1 certificate emitter."""
    t0 = time.perf_counter()
    deadline = t0 + timeout_s

    if not (1 <= w <= 64):
        return N1CertResult("UNKNOWN", False, "n1_width_gt_64", None, None, (time.perf_counter() - t0) * 1000.0)

    try:
        g1 = parse_standalone(obf, w)
        g2 = parse_standalone(out_expr, w)
    except (StandaloneParseError, VerifierLimitError) as exc:
        return N1CertResult(
            "UNKNOWN", False, f"standalone_parse_rejected:{exc}", None, None, (time.perf_counter() - t0) * 1000.0
        )

    for g_chk in (g1, g2):
        for u in g_chk.reachable():
            op = g_chk.nodes[u].op
            if op not in ("VAR", "CONST") and op not in ALLOWED_TREE_UNARY_OPS and op not in ALLOWED_TREE_BINARY_OPS:
                return N1CertResult(
                    "UNKNOWN", False, f"unsupported_op:{op}", None, None, (time.perf_counter() - t0) * 1000.0
                )

    var_names = sorted(g1.var_set | g2.var_set)
    t = len(var_names)
    if t > MAX_N1_VARS:
        return N1CertResult("UNKNOWN", False, "alphabet_cap", None, None, (time.perf_counter() - t0) * 1000.0)

    d1 = parsed_graph_to_expr_dag(g1, var_names)
    d2 = parsed_graph_to_expr_dag(g2, var_names)
    if has_negative_const_shift(d1) or has_negative_const_shift(d2):
        return N1CertResult("UNKNOWN", False, "negative_shift", None, None, (time.perf_counter() - t0) * 1000.0)

    def _maybe_refute_orig(fallback_reason: str) -> N1CertResult:
        ms = (time.perf_counter() - t0) * 1000.0
        if not confirm_cex_on_orig:
            return N1CertResult("UNKNOWN", False, fallback_reason, None, None, ms)
        cex0 = confirm_counterexample(d1, d2, var_names, {nm: 0 for nm in var_names}, w)
        if cex0 is not None:
            return N1CertResult("REFUTED", False, None, None, cex0, (time.perf_counter() - t0) * 1000.0)
        cex = find_counterexample_probes(d1, d2, var_names, w=w, max_probes=10_000)
        if cex is not None:
            cex_ok = confirm_counterexample(d1, d2, var_names, cex, w)
            if cex_ok is not None:
                return N1CertResult("REFUTED", False, None, None, cex_ok, (time.perf_counter() - t0) * 1000.0)
        return N1CertResult("UNKNOWN", False, fallback_reason, None, None, (time.perf_counter() - t0) * 1000.0)

    mask = (1 << w) - 1
    S = 1 << t
    var_to_idx = {nm: i for i, nm in enumerate(var_names)}

    cfg = ProverConfig(
        w=w,
        state_cap=1024,
        alphabet_cap=MAX_N1_VARS,
        enable_carry_det=True,
        enable_masks=True,
        enable_abstraction=False,
        timeout_s=timeout_s,
    )
    builder = AtomProofBuilder(w, cfg, deadline)
    interner = CanonicalAstInterner()

    outer_bms: List[BitMachine] = []
    outer_bm_to_idx: Dict[BitMachine, int] = {}
    leaf_records: Dict[int, Tuple[str, ExprDAG, int, BitMachine, Dict[int, Dict[str, Any]], bool]] = {}

    def intern_bm(b: BitMachine) -> Poly:
        if b.is_const:
            v = (b.const_val or 0) & mask
            return {} if v == 0 else {(): v}
        idx = outer_bm_to_idx.get(b)
        if idx is None:
            idx = len(outer_bms)
            outer_bm_to_idx[b] = idx
            outer_bms.append(b)
        return {(idx,): 1}

    def compile_one(dag: ExprDAG) -> Poly:
        outer_d = _outer_nodes_dag(dag)
        pmemo: Dict[int, Poly] = {}
        for u in dag.reachable_nodes():
            if u not in outer_d:
                continue
            if time.perf_counter() > deadline:
                raise ProverTimeout()
            nd = dag.nodes[u]
            op = nd.op
            if op == "CONST":
                v = nd.val & mask
                pmemo[u] = {} if v == 0 else {(): v}
            elif op == "NEG":
                pmemo[u] = _poly_scale(pmemo[nd.lhs], -1, mask)
            elif op == "NOT":
                pmemo[u] = _poly_add(_poly_scale(pmemo[nd.lhs], -1, mask), {(): mask}, mask, 1)
            elif op == "ADD":
                pmemo[u] = _poly_add(pmemo[nd.lhs], pmemo[nd.rhs], mask, 1)
            elif op == "SUB":
                pmemo[u] = _poly_add(pmemo[nd.lhs], pmemo[nd.rhs], mask, -1)
            elif op == "MUL":
                pmemo[u] = _poly_mul(pmemo[nd.lhs], pmemo[nd.rhs], mask)
            elif op == "SHL":
                sv = eval_const_z(dag, nd.rhs)
                if sv is None or sv < 0:
                    raise ValueError("negative_shift")
                pmemo[u] = {} if sv >= w else _poly_scale(pmemo[nd.lhs], 1 << sv, mask)
            elif op in ("VAR", "AND", "OR", "XOR"):
                _, b_root, np_sub = compile_dag_with_proof(dag, builder, w, deadline, target_node=u)
                if b_root is None:
                    raise ValueError("missing_compiled_atom")
                pmemo[u] = intern_bm(b_root)
                ex_str = dag.to_infix(u)
                gu = parse_standalone(ex_str, w)
                ck = canonical_ast_key(gu, gu.root, interner=interner)
                if ck not in leaf_records:
                    tts_u = _pure_bool_tts(gu, var_to_idx, w, t)
                    is_pb = tts_u[gu.root] is not None
                    leaf_records[ck] = (ex_str, dag, u, b_root, np_sub, is_pb)
            else:
                raise ValueError(f"unsupported_op:{op}")
        return pmemo[dag.root]

    try:
        raw_p1 = compile_one(d1)
        raw_p2 = compile_one(d2)
        raw_diff = _poly_add(raw_p1, raw_p2, mask, -1)
    except ProverTimeout:
        return N1CertResult("UNKNOWN", False, "timeout", None, None, (time.perf_counter() - t0) * 1000.0)
    except (StateCapExceeded, AlphabetCapExceeded) as exc:
        return N1CertResult("UNKNOWN", False, f"automaton_cap:{exc}", None, None, (time.perf_counter() - t0) * 1000.0)
    except ValueError as exc:
        return N1CertResult("UNKNOWN", False, str(exc), None, None, (time.perf_counter() - t0) * 1000.0)

    sl_inv_set = {idx for idx, b in enumerate(outer_bms) if _is_1state_inv(b)}
    minterm_compressed = bool(t > 0 and len(sl_inv_set) > (S - 1))

    sym_bms: List[BitMachine] = []
    bm_to_sym_id: Dict[BitMachine, int] = {}
    if minterm_compressed:
        for idx, b in enumerate(outer_bms):
            if idx not in sl_inv_set:
                sid = S + len(sym_bms)
                sym_bms.append(b)
                bm_to_sym_id[b] = sid
    else:
        for b in outer_bms:
            sid = S + len(sym_bms)
            sym_bms.append(b)
            bm_to_sym_id[b] = sid

    if any(b.w != w for b in sym_bms):
        return N1CertResult("UNKNOWN", False, "symbolic_atom_width_lt_w", None, None, (time.perf_counter() - t0) * 1000.0)

    symbolic_atoms_json = [{"sym_id": bm_to_sym_id[b], "atom_id": builder.atom_to_id[b]} for b in sym_bms]

    used_sigs: Set[int] = set()
    simplified_subtrees_list: List[Dict[str, Any]] = []
    bm_to_final_poly: Dict[BitMachine, Poly] = {}

    for b in outer_bms:
        if b in bm_to_sym_id:
            bm_to_final_poly[b] = {(bm_to_sym_id[b],): 1}
        else:
            tt = _bm_full_tt(b, t)
            mp, _ = _tt_to_minterm_poly(tt, mask)
            bm_to_final_poly[b] = mp

    for ck in sorted(leaf_records.keys(), key=lambda k: leaf_records[k][0]):
        ex_str, dag_ref, u_node, b_root, np_sub, is_pb = leaf_records[ck]
        if b_root.is_const:
            if is_pb:
                gu = parse_standalone(ex_str, w)
                tt_pb = _pure_bool_tts(gu, var_to_idx, w, t)[gu.root]
                if tt_pb is not None:
                    _, us = _tt_to_minterm_poly(tt_pb, mask)
                    used_sigs.update(us)
                continue
            v_c = (b_root.const_val or 0) & mask
            p_sub: Poly = {} if v_c == 0 else {(): v_c}
        elif b_root in bm_to_sym_id:
            p_sub = {(bm_to_sym_id[b_root],): 1}
        else:
            tt = _bm_full_tt(b_root, t)
            p_sub, us = _tt_to_minterm_poly(tt, mask)
            used_sigs.update(us)
            if is_pb:
                continue

        simplified_subtrees_list.append(
            {
                "expr": ex_str,
                "subdag": _export_subdag(dag_ref, u_node),
                "node_proofs": {str(k): v for k, v in np_sub.items()},
                "result_atom_id": builder.atom_to_id[b_root],
                "poly": [[list(m), c] for m, c in sorted(p_sub.items())],
            }
        )

    old_idx_to_poly = {idx: bm_to_final_poly[b] for idx, b in enumerate(outer_bms)}
    diff_poly: Poly = {}
    try:
        for mon, c in raw_diff.items():
            tp: Poly = {(): c}
            for old_i in mon:
                tp = _poly_mul(tp, old_idx_to_poly[old_i], mask)
            diff_poly = _poly_add(diff_poly, tp, mask, 1)
    except ValueError as exc:
        return N1CertResult("UNKNOWN", False, str(exc), None, None, (time.perf_counter() - t0) * 1000.0)

    minterm_basis_json = [
        {"sym_id": sig - 1, "sig": sig, "formula": _minterm_formula(sig, var_names)} for sig in sorted(used_sigs)
    ]

    if force_empty_layers_forgery:
        cert_empty = {
            "cert_type": "N1_LAYERED_SUBMODULE",
            "version": 1,
            "width": w,
            "var_names": var_names,
            "minterm_basis": minterm_basis_json,
            "symbolic_atoms": symbolic_atoms_json,
            "atoms": builder.export_atoms(),
            "derivations": builder.derivations,
            "simplified_subtrees": simplified_subtrees_list,
            "layers": [],
        }
        return N1CertResult(
            "PROVED_EQUAL" if not diff_poly else "UNKNOWN",
            True,
            None,
            cert_empty,
            None,
            (time.perf_counter() - t0) * 1000.0,
        )

    if not diff_poly:
        cert_zero = {
            "cert_type": "N1_LAYERED_SUBMODULE",
            "version": 1,
            "width": w,
            "var_names": var_names,
            "minterm_basis": minterm_basis_json,
            "symbolic_atoms": symbolic_atoms_json,
            "atoms": builder.export_atoms(),
            "derivations": builder.derivations,
            "simplified_subtrees": simplified_subtrees_list,
            "layers": [],
        }
        return N1CertResult("PROVED_EQUAL", True, None, cert_zero, None, (time.perf_counter() - t0) * 1000.0)

    if max(len(m) for m in diff_poly.keys()) == 0 and not allow_nonzero_forgery:
        return _maybe_refute_orig("nonzero_constant_poly")

    proj_maps: Dict[int, List[int]] = {}
    for b in sym_bms:
        sid = bm_to_sym_id[b]
        pm = [0] * S
        for sig in range(S):
            ss = 0
            for pos, vid in enumerate(b.streams):
                if (sig >> vid) & 1:
                    ss |= 1 << pos
            pm[sig] = ss
        proj_maps[sid] = pm

    init_mon_map: Dict[StateMon, int] = {tuple((sid, 0) for sid in mon): c for mon, c in diff_poly.items()}
    cur_basis: List[StateMon] = [()]
    cur_index: Dict[StateMon, int] = {(): 0}
    for sm in sorted(init_mon_map.keys()):
        if sm not in cur_index:
            cur_index[sm] = len(cur_basis)
            cur_basis.append(sm)

    if len(cur_basis) > MAX_LAYER_BASIS:
        return N1CertResult("UNKNOWN", False, "layer_basis_cap", None, None, (time.perf_counter() - t0) * 1000.0)

    sub = HowellSubmodule(len(cur_basis), w)
    v0_arr = np.zeros(len(cur_basis), dtype=np.uint64)
    for sm, c in init_mon_map.items():
        v0_arr[cur_index[sm]] = np.uint64(c & mask)
    sub.insert(v0_arr)

    layers_json: List[Dict[str, Any]] = []
    proved_equal = False

    for i in range(w):
        if time.perf_counter() > deadline:
            return N1CertResult("UNKNOWN", False, "timeout", None, None, (time.perf_counter() - t0) * 1000.0)
        gen_rows = sub.generator_rows()
        if not gen_rows:
            proved_equal = True
            break

        if not allow_nonzero_forgery:
            for gr in gen_rows:
                if int(gr[0]) != 0 and not np.any(gr[1:]):
                    return _maybe_refute_orig("nonzero_constant_generator")

        if len(layers_json) >= MAX_N1_LAYERS:
            return N1CertResult("UNKNOWN", False, "n1_layers_cap", None, None, (time.perf_counter() - t0) * 1000.0)
        if len(cur_basis) > MAX_LAYER_BASIS or len(gen_rows) > MAX_LAYER_GENS:
            return N1CertResult("UNKNOWN", False, "layer_dim_cap", None, None, (time.perf_counter() - t0) * 1000.0)

        basis_ser = [[[s_id, q_id] for s_id, q_id in coord] for coord in cur_basis]
        gen_nz = [[(int(col), int(g[int(col)])) for col in np.flatnonzero(g)] for g in gen_rows]
        gens_ser = [[[col, coeff] for col, coeff in entries] for entries in gen_nz]
        layers_json.append({"basis": basis_ser, "gens": gens_ser})

        is_last = i == w - 1
        active_cols = sorted({col for entries in gen_nz for col, _ in entries})

        # Precompute unit transition `T_{col, sig}` once per `(col, sig)`
        col_trans: Dict[int, List[Dict[StateMon, int]]] = {}
        for col in active_cols:
            mon = cur_basis[col]
            per_sig: List[Dict[StateMon, int]] = []
            if not mon:
                unit_const: Dict[StateMon, int] = {(): 1}
                for _ in range(S):
                    per_sig.append(unit_const)
            else:
                for sig in range(S):
                    tp: Dict[StateMon, int] = {(): 1}
                    for sid, q in mon:
                        if sid < S - 1:
                            out_b = 1 if sig == (sid + 1) else 0
                            nq = 0
                        else:
                            b_at = sym_bms[sid - S]
                            sub_s = proj_maps[sid][sig]
                            out_b = (b_at.outs[i][q] >> sub_s) & 1
                            nq = 0 if is_last else b_at.nexts[i][q][sub_s]  # type: ignore[index]
                        nxt_tp: Dict[StateMon, int] = {}
                        for m_prev, c_prev in tp.items():
                            if out_b:
                                nv1 = (nxt_tp.get(m_prev, 0) + c_prev) & mask
                                if nv1 == 0:
                                    nxt_tp.pop(m_prev, None)
                                else:
                                    nxt_tp[m_prev] = nv1
                            if not is_last:
                                c2 = (c_prev << 1) & mask
                                if c2 != 0:
                                    m2 = tuple(sorted(m_prev + ((sid, nq),)))
                                    nv2 = (nxt_tp.get(m2, 0) + c2) & mask
                                    if nv2 == 0:
                                        nxt_tp.pop(m2, None)
                                    else:
                                        nxt_tp[m2] = nv2
                            if len(nxt_tp) > MAX_TRANS_TERMS:
                                return N1CertResult(
                                    "UNKNOWN", False, "trans_terms_cap", None, None, (time.perf_counter() - t0) * 1000.0
                                )
                        tp = nxt_tp
                        if not tp:
                            break
                    per_sig.append(tp)
            col_trans[col] = per_sig

        next_basis: List[StateMon] = [()]
        next_index: Dict[StateMon, int] = {(): 0}
        next_raw_vecs: List[Dict[int, int]] = []

        for entries in gen_nz:
            if time.perf_counter() > deadline:
                return N1CertResult("UNKNOWN", False, "timeout", None, None, (time.perf_counter() - t0) * 1000.0)
            for sig in range(S):
                acc: Dict[StateMon, int] = {}
                for col, coeff in entries:
                    tp_unit = col_trans[col][sig]
                    if not tp_unit:
                        continue
                    for m_out, c_unit in tp_unit.items():
                        c_out = (coeff * c_unit) & mask
                        if c_out == 0:
                            continue
                        nv = (acc.get(m_out, 0) + c_out) & mask
                        if nv == 0:
                            acc.pop(m_out, None)
                        else:
                            acc[m_out] = nv
                    if len(acc) > MAX_TRANS_TERMS:
                        return N1CertResult(
                            "UNKNOWN", False, "trans_terms_cap", None, None, (time.perf_counter() - t0) * 1000.0
                        )
                if acc:
                    svec: Dict[int, int] = {}
                    for m_out, c_out in acc.items():
                        idx_m = next_index.get(m_out)
                        if idx_m is None:
                            idx_m = len(next_basis)
                            if idx_m >= MAX_LAYER_BASIS:
                                return N1CertResult(
                                    "UNKNOWN", False, "layer_basis_cap", None, None, (time.perf_counter() - t0) * 1000.0
                                )
                            next_index[m_out] = idx_m
                            next_basis.append(m_out)
                        svec[idx_m] = c_out
                    next_raw_vecs.append(svec)

        if is_last:
            proved_equal = len(next_raw_vecs) == 0
            break

        next_sub = HowellSubmodule(len(next_basis), w)
        for sv in next_raw_vecs:
            arr = np.zeros(len(next_basis), dtype=np.uint64)
            for idx_m, c_out in sv.items():
                arr[idx_m] = np.uint64(c_out)
            next_sub.insert(arr)

        cur_basis = next_basis
        sub = next_sub

    elapsed_ms = (time.perf_counter() - t0) * 1000.0
    if not proved_equal and not allow_nonzero_forgery:
        return _maybe_refute_orig("terminal_submodule_nonzero")

    cert_out = {
        "cert_type": "N1_LAYERED_SUBMODULE",
        "version": 1,
        "width": w,
        "var_names": var_names,
        "minterm_basis": minterm_basis_json,
        "symbolic_atoms": symbolic_atoms_json,
        "atoms": builder.export_atoms(),
        "derivations": builder.derivations,
        "simplified_subtrees": simplified_subtrees_list,
        "layers": layers_json,
    }
    return N1CertResult("PROVED_EQUAL" if proved_equal else "UNKNOWN", True, None, cert_out, None, elapsed_ms)
