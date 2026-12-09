"""Certifying Rule 1 provers (both Syntactic-only and Atom-Simplified variants) for DIRECTIVE_04 J1.

Per DIRECTIVE_04 §3.1 & §3.2:
  - Stage 2a (`RULE1_SYNTACTIC_MINTERM_POLY`): expands ONLY pure syntactic Boolean subtrees
    (VAR, 0, -1, ~, &, |, ^) into canonical nonzero minterms mu_sig(x) + constant 1, keeping
    any non-pure-Boolean bitwise subtree as an opaque syntactic symbol.
  - Stage 2b (`RULE1_ATOM_SIMP_MINTERM_POLY`): compiles non-pure-Boolean bitwise subtrees via
    AtomProofBuilder (carry automata with full bisimulation derivations!), expands any resulting
    1-state layer-invariant BitMachine into canonical minterms, and deduplicates stateful/masked
    subtrees by verified BitMachine identity.
  - Both emit fully checkable JSON certificates verified independently by src/cert_verify/verify_rule1.py.
  - Rejects negative constant shifts (DIRECTIVE_04 §3.3) with UNKNOWN("negative_shift").
"""

from __future__ import annotations

import time
from dataclasses import dataclass
from typing import Any, Dict, List, Optional, Sequence, Tuple

from src.automata import AlphabetCapExceeded, BitMachine, ProverConfig, ProverTimeout, StateCapExceeded
from src.ir import UNARY_OPS, ExprDAG, align_var_names
from src.joint.a6_cert import AtomProofBuilder, compile_dag_with_proof
from src.joint.common import confirm_counterexample, eval_const_z, has_negative_const_shift

Poly = Dict[Tuple[int, ...], int]


@dataclass
class Rule1Result:
    verdict: str  # "PROVED_EQUAL", "REFUTED", "UNKNOWN"
    reason: Optional[str]
    cert_type: Optional[str] = None
    cert_obj: Optional[Dict[str, Any]] = None
    counterexample: Optional[Dict[str, int]] = None
    elapsed_ms: float = 0.0


class _PolyCapError(Exception):
    pass


def _poly_add(p1: Poly, p2: Poly, mask: int, sign: int = 1) -> Poly:
    out = dict(p1)
    for mon, c in p2.items():
        nv = (out.get(mon, 0) + sign * c) & mask
        if nv == 0:
            out.pop(mon, None)
        else:
            out[mon] = nv
    return out


def _poly_scale(p: Poly, fac: int, mask: int) -> Poly:
    f = fac & mask
    if f == 0:
        return {}
    out: Poly = {}
    for mon, c in p.items():
        nv = (c * f) & mask
        if nv != 0:
            out[mon] = nv
    return out


def _poly_mul(p1: Poly, p2: Poly, mask: int, poly_cap: int) -> Poly:
    if not p1 or not p2:
        return {}
    out: Poly = {}
    for m1, c1 in p1.items():
        for m2, c2 in p2.items():
            mon = tuple(sorted(m1 + m2))
            nv = (out.get(mon, 0) + c1 * c2) & mask
            if nv == 0:
                out.pop(mon, None)
            else:
                out[mon] = nv
                if len(out) > poly_cap:
                    raise _PolyCapError("poly_term_cap")
    return out


def _minterm_formula(sig: int, var_names: Sequence[str]) -> str:
    parts = [nm if ((sig >> i) & 1) else f"(~{nm})" for i, nm in enumerate(var_names)]
    if not parts:
        return "(-1)"
    return "(" + " & ".join(parts) + ")" if len(parts) > 1 else parts[0]


def _is_layer_invariant_1state(b: BitMachine) -> bool:
    if b.max_states != 1:
        return False
    o0 = b.outs[0][0]
    return all(b.outs[i][0] == o0 for i in range(1, b.w))


def _bitmachine_full_tt(b: BitMachine, total_vars: int) -> Tuple[int, ...]:
    """Expand a 1-state layer-invariant BitMachine's layer-0 output bitmask over all 2^total_vars inputs."""
    S = 1 << total_vars
    om = b.outs[0][0]
    streams = b.streams
    out: List[int] = [0] * S
    for sig in range(S):
        sub_sig = 0
        for pos, vid in enumerate(streams):
            if (sig >> vid) & 1:
                sub_sig |= 1 << pos
        out[sig] = (om >> sub_sig) & 1
    return tuple(out)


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
    nodes = []
    for u, seen in enumerate(vis):
        if seen:
            nd = dag.nodes[u]
            nodes.append({"id": u, "op": nd.op, "lhs": nd.lhs, "rhs": nd.rhs, "val": nd.val})
    return {"root": root_u, "nodes": nodes}


def _collect_outer_nodes(dag: ExprDAG) -> set[int]:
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
    return outer


def _compute_pure_bool_tts(dag: ExprDAG, w: int, t: int) -> Dict[int, Optional[Tuple[int, ...]]]:
    """Bottom-up truth tables for strictly syntactic Boolean subtrees (VAR, 0, -1, ~, &, |, ^)."""
    mask = (1 << w) - 1
    S = 1 << t
    tts: Dict[int, Optional[Tuple[int, ...]]] = {}
    for u in dag.reachable_nodes():
        nd = dag.nodes[u]
        op = nd.op
        if op == "VAR":
            vid = nd.lhs
            tts[u] = tuple((sig >> vid) & 1 for sig in range(S))
        elif op == "CONST":
            v = nd.val & mask
            if v == 0:
                tts[u] = (0,) * S
            elif v == mask:
                tts[u] = (1,) * S
            else:
                tts[u] = None
        elif op == "NOT":
            a = tts[nd.lhs]
            tts[u] = None if a is None else tuple(1 - x for x in a)
        elif op == "AND":
            a, b = tts[nd.lhs], tts[nd.rhs]
            tts[u] = None if (a is None or b is None) else tuple(x & y for x, y in zip(a, b))
        elif op == "OR":
            a, b = tts[nd.lhs], tts[nd.rhs]
            tts[u] = None if (a is None or b is None) else tuple(x | y for x, y in zip(a, b))
        elif op == "XOR":
            a, b = tts[nd.lhs], tts[nd.rhs]
            tts[u] = None if (a is None or b is None) else tuple(x ^ y for x, y in zip(a, b))
        else:
            tts[u] = None
    return tts


class _CanonicalAstTable:
    """Flat hash-consing table mapping normalized ASTs (NEG(CONST(v)) -> CONST(-v)) to exact integer IDs.

    All dictionary keys are strictly depth-1 flat tuples of primitives/ints, so neither traversal
    nor dict hashing/comparison ever recurses in Python or C (safe at depth 100,000+ and on shared DAGs).
    """

    def __init__(self) -> None:
        self._intern: Dict[tuple, int] = {}
        self._const_val: Dict[int, int] = {}

    def intern_var(self, name: str) -> int:
        k = ("VAR", name)
        cid = self._intern.get(k)
        if cid is None:
            cid = len(self._intern)
            self._intern[k] = cid
        return cid

    def intern_const(self, val: int) -> int:
        k = ("CONST", int(val))
        cid = self._intern.get(k)
        if cid is None:
            cid = len(self._intern)
            self._intern[k] = cid
            self._const_val[cid] = int(val)
        return cid

    def intern_unary(self, op: str, child_id: int) -> int:
        if op == "NEG" and child_id in self._const_val:
            return self.intern_const(-self._const_val[child_id])
        k = (op, child_id)
        cid = self._intern.get(k)
        if cid is None:
            cid = len(self._intern)
            self._intern[k] = cid
        return cid

    def intern_binary(self, op: str, lhs_id: int, rhs_id: int) -> int:
        k = (op, lhs_id, rhs_id)
        cid = self._intern.get(k)
        if cid is None:
            cid = len(self._intern)
            self._intern[k] = cid
        return cid


def _canonical_ast_key(
    dag: ExprDAG,
    u: int,
    cache: Dict[int, int],
    table: Optional[_CanonicalAstTable] = None,
) -> int:
    """Iterative canonical structural AST ID (zero recursion in traversal, hashing, or equality;
    normalizes NEG(CONST(v)) -> CONST(-v)).
    """
    if u in cache:
        return cache[u]
    if table is None:
        table = _CanonicalAstTable()
    stk: List[Tuple[int, bool]] = [(u, False)]
    while stk:
        cur, done = stk.pop()
        if cur in cache:
            continue
        nd = dag.nodes[cur]
        op = nd.op
        if op == "VAR":
            cache[cur] = table.intern_var(dag.var_names[nd.lhs])
        elif op == "CONST":
            cache[cur] = table.intern_const(nd.val)
        elif op in UNARY_OPS:
            if not done:
                stk.append((cur, True))
                stk.append((nd.lhs, False))
            else:
                cache[cur] = table.intern_unary(op, cache[nd.lhs])
        else:
            if not done:
                stk.append((cur, True))
                stk.append((nd.rhs, False))
                stk.append((nd.lhs, False))
            else:
                cache[cur] = table.intern_binary(op, cache[nd.lhs], cache[nd.rhs])
    return cache[u]


def prove_rule1_syntactic(
    d1: ExprDAG,
    d2: ExprDAG,
    w: int = 64,
    poly_cap: int = 80_000,
    alphabet_cap: int = 8,
    timeout_s: float = 5.0,
    emit_cert: bool = True,
) -> Rule1Result:
    """Rule 1 Variant A (syntax-only): expand pure Boolean atoms into canonical minterms."""
    t0 = time.perf_counter()
    deadline = t0 + timeout_s
    d1, d2, names = align_var_names(d1, d2)

    if has_negative_const_shift(d1) or has_negative_const_shift(d2):
        return Rule1Result("UNKNOWN", "negative_shift", elapsed_ms=(time.perf_counter() - t0) * 1000.0)

    t = len(names)
    if t > alphabet_cap:
        return Rule1Result("UNKNOWN", "alphabet_cap", elapsed_ms=(time.perf_counter() - t0) * 1000.0)

    mask = (1 << w) - 1
    S = 1 << t
    # Symbol IDs: 0..(S-2) -> minterm sig = sid + 1; >= S -> opaque syntactic bitwise atoms
    canon_table = _CanonicalAstTable()
    opaque_key_to_sid: Dict[int, int] = {}
    opaque_specs: List[Dict[str, Any]] = []
    used_minterm_sigs: set[int] = set()
    atom_expansions: Dict[int, Tuple[str, List[List[Any]]]] = {}

    def tt_to_poly(tt: Tuple[int, ...]) -> Poly:
        b0 = tt[0]
        p: Poly = {}
        if b0:
            p[()] = (-1) & mask
        for sig in range(1, S):
            c = (tt[sig] - b0) & mask
            if c != 0:
                p[(sig - 1,)] = c
                used_minterm_sigs.add(sig)
        return p

    def expand_one(dag: ExprDAG) -> Optional[Poly]:
        tts = _compute_pure_bool_tts(dag, w, t)
        outer = _collect_outer_nodes(dag)
        ast_cache: Dict[int, int] = {}
        pmemo: Dict[int, Poly] = {}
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
                tt = tts[u]
                assert tt is not None
                pmemo[u] = tt_to_poly(tt)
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
                sv = eval_const_z(dag, nd.rhs)
                if sv is None or sv < 0:
                    return None
                pmemo[u] = {} if sv >= w else _poly_scale(pmemo[nd.lhs], 1 << sv, mask)
            elif op in ("AND", "OR", "XOR"):
                tt = tts[u]
                if tt is not None:
                    p_at = tt_to_poly(tt)
                    pmemo[u] = p_at
                    if emit_cert:
                        ck = _canonical_ast_key(dag, u, ast_cache, canon_table)
                        if ck not in atom_expansions:
                            atom_expansions[ck] = (dag.to_infix(u), [[list(m), c] for m, c in sorted(p_at.items())])
                else:
                    ck = _canonical_ast_key(dag, u, ast_cache, canon_table)
                    sid = opaque_key_to_sid.get(ck)
                    if sid is None:
                        sid = S + len(opaque_specs)
                        opaque_key_to_sid[ck] = sid
                        opaque_specs.append({"sym_id": sid, "expr": dag.to_infix(u)})
                    pmemo[u] = {(sid,): 1}
            else:
                return None
        return pmemo[dag.root]

    try:
        p1 = expand_one(d1)
        if p1 is None:
            return Rule1Result("UNKNOWN", "unsupported_op", elapsed_ms=(time.perf_counter() - t0) * 1000.0)
        p2 = expand_one(d2)
        if p2 is None:
            return Rule1Result("UNKNOWN", "unsupported_op", elapsed_ms=(time.perf_counter() - t0) * 1000.0)
        diff = _poly_add(p1, p2, mask, -1)
    except ProverTimeout:
        return Rule1Result("UNKNOWN", "timeout", elapsed_ms=(time.perf_counter() - t0) * 1000.0)
    except _PolyCapError:
        return Rule1Result("UNKNOWN", "poly_term_cap", elapsed_ms=(time.perf_counter() - t0) * 1000.0)

    elapsed_ms = (time.perf_counter() - t0) * 1000.0
    if not diff:
        cert_obj: Optional[Dict[str, Any]] = None
        if emit_cert:
            mt_basis = [
                {"sym_id": sig - 1, "sig": sig, "formula": _minterm_formula(sig, names)}
                for sig in sorted(used_minterm_sigs)
            ]
            cert_obj = {
                "cert_type": "RULE1_SYNTACTIC_MINTERM_POLY",
                "version": 1,
                "width": w,
                "var_names": list(names),
                "minterm_basis": mt_basis,
                "opaque_atoms": opaque_specs,
                "atom_expansions": [
                    {"expr": ex, "poly": poly_terms}
                    for _, (ex, poly_terms) in sorted(atom_expansions.items(), key=lambda kv: kv[1][0])
                ],
                "expanded_poly": [],
            }
        return Rule1Result("PROVED_EQUAL", None, "RULE1_SYNTACTIC_MINTERM_POLY", cert_obj, None, elapsed_ms)

    # Constant nonzero difference => immediate confirmed counterexample (all zeros)
    if len(diff) == 1 and () in diff:
        cex = confirm_counterexample(d1, d2, names, {nm: 0 for nm in names}, w)
        if cex is not None:
            return Rule1Result("REFUTED", None, None, None, cex, elapsed_ms)

    return Rule1Result("UNKNOWN", "nonzero_poly", None, None, None, elapsed_ms)


def prove_rule1_atom_simp(
    d1: ExprDAG,
    d2: ExprDAG,
    w: int = 64,
    poly_cap: int = 80_000,
    state_cap: int = 1024,
    alphabet_cap: int = 8,
    timeout_s: float = 5.0,
    emit_cert: bool = True,
) -> Rule1Result:
    """Rule 1 Variant B (with carry-automaton atom simplification): simplifies non-pure-Boolean
    inner bitwise subtrees via AtomProofBuilder and embeds full local automaton proofs in the cert.
    """
    t0 = time.perf_counter()
    deadline = t0 + timeout_s
    d1, d2, names = align_var_names(d1, d2)

    if has_negative_const_shift(d1) or has_negative_const_shift(d2):
        return Rule1Result("UNKNOWN", "negative_shift", elapsed_ms=(time.perf_counter() - t0) * 1000.0)

    t = len(names)
    if t > alphabet_cap:
        return Rule1Result("UNKNOWN", "alphabet_cap", elapsed_ms=(time.perf_counter() - t0) * 1000.0)

    mask = (1 << w) - 1
    S = 1 << t
    cfg = ProverConfig(
        w=w, state_cap=state_cap, alphabet_cap=alphabet_cap, enable_carry_det=True, enable_masks=True, enable_abstraction=False, timeout_s=timeout_s
    )
    builder = AtomProofBuilder(w, cfg, deadline)

    # Symbol IDs: 0..(S-2) -> minterm sig = sid + 1; >= S -> stateful/masked verified BitMachine atoms
    used_minterm_sigs: set[int] = set()
    bitmachine_to_sym: Dict[int, int] = {}  # builder atom_id -> poly sym_id
    symbolic_atoms: List[Dict[str, Any]] = []
    # Map canonical AST integer ID -> certified lowering proof entry (for non-pure-Boolean bitwise subtrees)
    canon_table = _CanonicalAstTable()
    simplified_subtrees: Dict[int, Dict[str, Any]] = {}

    def tt_to_poly(tt: Tuple[int, ...]) -> Poly:
        b0 = tt[0]
        p: Poly = {}
        if b0:
            p[()] = (-1) & mask
        for sig in range(1, S):
            c = (tt[sig] - b0) & mask
            if c != 0:
                p[(sig - 1,)] = c
                used_minterm_sigs.add(sig)
        return p

    def bit_to_poly(b: BitMachine) -> Poly:
        if b.is_const:
            assert b.const_val is not None
            v = b.const_val & mask
            return {} if v == 0 else {(): v}
        if _is_layer_invariant_1state(b):
            tt = _bitmachine_full_tt(b, t)
            return tt_to_poly(tt)
        aid = builder.atom_to_id[b]
        sid = bitmachine_to_sym.get(aid)
        if sid is None:
            sid = S + len(symbolic_atoms)
            bitmachine_to_sym[aid] = sid
            symbolic_atoms.append({"sym_id": sid, "atom_id": aid})
        return {(sid,): 1}

    def expand_one(dag: ExprDAG) -> Optional[Poly]:
        tts = _compute_pure_bool_tts(dag, w, t)
        outer = _collect_outer_nodes(dag)
        ast_cache: Dict[int, int] = {}
        pmemo: Dict[int, Poly] = {}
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
                tt = tts[u]
                assert tt is not None
                pmemo[u] = tt_to_poly(tt)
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
                sv = eval_const_z(dag, nd.rhs)
                if sv is None or sv < 0:
                    return None
                pmemo[u] = {} if sv >= w else _poly_scale(pmemo[nd.lhs], 1 << sv, mask)
            elif op in ("AND", "OR", "XOR"):
                tt = tts[u]
                if tt is not None:
                    pmemo[u] = tt_to_poly(tt)
                else:
                    # Compile inner bitwise subtree with full bisimulation proof!
                    _, b_root, np_sub = compile_dag_with_proof(dag, builder, w, deadline, target_node=u)
                    assert b_root is not None
                    p_at = bit_to_poly(b_root)
                    pmemo[u] = p_at
                    if emit_cert:
                        ck = _canonical_ast_key(dag, u, ast_cache, canon_table)
                        if ck not in simplified_subtrees:
                            simplified_subtrees[ck] = {
                                "expr": dag.to_infix(u),
                                "subdag": _export_subdag(dag, u),
                                "node_proofs": {str(k): v for k, v in np_sub.items()},
                                "result_atom_id": builder.atom_to_id[b_root],
                                "poly": [[list(m), c] for m, c in sorted(p_at.items())],
                            }
            else:
                return None
        return pmemo[dag.root]

    try:
        p1 = expand_one(d1)
        if p1 is None:
            return Rule1Result("UNKNOWN", "unsupported_op", elapsed_ms=(time.perf_counter() - t0) * 1000.0)
        p2 = expand_one(d2)
        if p2 is None:
            return Rule1Result("UNKNOWN", "unsupported_op", elapsed_ms=(time.perf_counter() - t0) * 1000.0)
        diff = _poly_add(p1, p2, mask, -1)
    except ProverTimeout:
        return Rule1Result("UNKNOWN", "timeout", elapsed_ms=(time.perf_counter() - t0) * 1000.0)
    except (StateCapExceeded, AlphabetCapExceeded) as exc:
        return Rule1Result("UNKNOWN", str(exc) or "cap", elapsed_ms=(time.perf_counter() - t0) * 1000.0)
    except _PolyCapError:
        return Rule1Result("UNKNOWN", "poly_term_cap", elapsed_ms=(time.perf_counter() - t0) * 1000.0)

    elapsed_ms = (time.perf_counter() - t0) * 1000.0
    if not diff:
        cert_obj: Optional[Dict[str, Any]] = None
        if emit_cert:
            mt_basis = [
                {"sym_id": sig - 1, "sig": sig, "formula": _minterm_formula(sig, names)}
                for sig in sorted(used_minterm_sigs)
            ]
            cert_obj = {
                "cert_type": "RULE1_ATOM_SIMP_MINTERM_POLY",
                "version": 1,
                "width": w,
                "var_names": list(names),
                "minterm_basis": mt_basis,
                "symbolic_atoms": symbolic_atoms,
                "atoms": builder.export_atoms(),
                "derivations": builder.derivations,
                "simplified_subtrees": [
                    simplified_subtrees[k]
                    for k in sorted(simplified_subtrees.keys(), key=lambda ck: simplified_subtrees[ck]["expr"])
                ],
                "expanded_poly": [],
            }
        return Rule1Result("PROVED_EQUAL", None, "RULE1_ATOM_SIMP_MINTERM_POLY", cert_obj, None, elapsed_ms)

    if len(diff) == 1 and () in diff:
        cex = confirm_counterexample(d1, d2, names, {nm: 0 for nm in names}, w)
        if cex is not None:
            return Rule1Result("REFUTED", None, None, None, cex, elapsed_ms)

    return Rule1Result("UNKNOWN", "nonzero_poly", None, None, None, elapsed_ms)
