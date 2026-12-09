"""Standalone independent verifier for Rule 1 certificates (both Syntactic & Atom-Simplified).

ZERO prover imports (stdlib + src.cert_verify.common_parse + src.cert_verify.verify_a6 ONLY).
Verifies BOTH:
  - `RULE1_SYNTACTIC_MINTERM_POLY`: independently parses (obf, out), checks declared minterm basis,
    opaque atoms, and atom_expansions, independently re-expands (obf) - (out) over the atom basis,
    and confirms the expanded polynomial matches `expanded_poly` and is identically zero mod 2^w.
  - `RULE1_ATOM_SIMP_MINTERM_POLY`: additionally verifies EVERY embedded carry-automaton atom
    derivation and sub-DAG proof via verify_a6 (zero trust in atom minimization!), verifies
    the polynomial conversion of every simplified atom, independently re-expands (obf) - (out),
    and confirms it equals `expanded_poly == 0` mod 2^w.
"""

from __future__ import annotations

from typing import Any, Dict, List, Optional, Sequence, Tuple

from src.cert_verify.common_parse import (
    CanonicalAstInterner,
    ParsedGraph,
    StandaloneParseError,
    VerifyResult,
    canonical_ast_key,
    eval_const_graph_z,
    parse_cert_dag_and_match,
    parse_standalone,
)
from src.cert_verify.verify_a6 import VerifiedAtom, verify_atoms_and_derivations, verify_dag_node_proofs

Poly = Dict[Tuple[int, ...], int]


def _is_int(x: Any) -> bool:
    return isinstance(x, int) and not isinstance(x, bool)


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
    return {m: (c * f) & mask for m, c in p.items() if (c * f) & mask}


def _poly_mul(p1: Poly, p2: Poly, mask: int, cap: int = 200_000) -> Poly:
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
                if len(out) > cap:
                    raise OverflowError("verifier poly_cap")
    return out


def _minterm_formula(sig: int, var_names: Sequence[str]) -> str:
    parts = [nm if ((sig >> i) & 1) else f"(~{nm})" for i, nm in enumerate(var_names)]
    if not parts:
        return "(-1)"
    return "(" + " & ".join(parts) + ")" if len(parts) > 1 else parts[0]


def _pure_bool_tts(g: ParsedGraph, var_to_idx: Dict[str, int], w: int, t: int) -> Dict[int, Optional[Tuple[int, ...]]]:
    mask = (1 << w) - 1
    S = 1 << t
    tts: Dict[int, Optional[Tuple[int, ...]]] = {}
    for u in g.reachable():
        nd = g.nodes[u]
        op = nd.op
        if op == "VAR":
            vid = var_to_idx[nd.var_name]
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


def _outer_nodes(g: ParsedGraph) -> set[int]:
    outer: set[int] = set()
    stk = [g.root]
    while stk:
        u = stk.pop()
        if u in outer:
            continue
        outer.add(u)
        nd = g.nodes[u]
        if nd.op in ("ADD", "SUB", "MUL"):
            stk.append(nd.lhs)
            stk.append(nd.rhs)
        elif nd.op in ("NEG", "NOT"):
            stk.append(nd.lhs)
        elif nd.op == "SHL":
            sv = eval_const_graph_z(g, nd.rhs)
            if sv is not None and sv >= 0:
                stk.append(nd.lhs)
    return outer


def _tt_to_minterm_poly(tt: Tuple[int, ...], mask: int) -> Tuple[Poly, set[int]]:
    S = len(tt)
    b0 = tt[0]
    p: Poly = {}
    used: set[int] = set()
    if b0:
        p[()] = (-1) & mask
    for sig in range(1, S):
        c = (tt[sig] - b0) & mask
        if c != 0:
            p[(sig - 1,)] = c
            used.add(sig)
    return p, used


def _parse_poly_list(raw: Any, mask: int) -> Tuple[Optional[Poly], Optional[str]]:
    if not isinstance(raw, list):
        return None, "poly must be a list"
    out: Poly = {}
    for ent in raw:
        if not isinstance(ent, list) or len(ent) != 2:
            return None, "malformed poly entry"
        mon_raw, c = ent
        if not isinstance(mon_raw, list) or not all(_is_int(m) and m >= 0 for m in mon_raw):
            return None, "malformed monomial"
        if not _is_int(c) or not (1 <= c <= mask):
            return None, "invalid poly coefficient"
        mon = tuple(mon_raw)
        if mon != tuple(sorted(mon)) or mon in out:
            return None, "unsorted or duplicate monomial in poly"
        out[mon] = c
    return out, None


def _verify_minterm_basis(raw_basis: Any, var_names: Sequence[str], S: int) -> Tuple[Optional[set[int]], Optional[str]]:
    if not isinstance(raw_basis, list):
        return None, "minterm_basis must be a list"
    sigs: set[int] = set()
    prev_sig = 0
    for ent in raw_basis:
        if not isinstance(ent, dict):
            return None, "minterm_basis entry not dict"
        sym_id = ent.get("sym_id")
        sig = ent.get("sig")
        form = ent.get("formula")
        if not (_is_int(sym_id) and _is_int(sig) and isinstance(form, str)):
            return None, "minterm_basis entry malformed"
        if not (1 <= sig < S) or sig <= prev_sig or sym_id != sig - 1:
            return None, f"minterm_basis invalid sig/sym_id: {ent}"
        if form != _minterm_formula(sig, var_names):
            return None, f"minterm_basis formula mismatch for sig={sig}"
        sigs.add(sig)
        prev_sig = sig
    return sigs, None


def _verify_rule1_syntactic(obf: str, out_expr: str, width: int, cert: Dict[str, Any]) -> VerifyResult:
    if cert.get("width") != width or not _is_int(width) or width < 1:
        return VerifyResult(False, "Width mismatch")
    var_names = cert.get("var_names")
    if not isinstance(var_names, list) or not all(isinstance(v, str) for v in var_names) or var_names != sorted(set(var_names)):
        return VerifyResult(False, "Invalid var_names")
    if cert.get("expanded_poly") != []:
        return VerifyResult(False, "expanded_poly must be empty (zero polynomial)")

    try:
        g1 = parse_standalone(obf)
        g2 = parse_standalone(out_expr)
    except StandaloneParseError as exc:
        return VerifyResult(False, f"Parse error: {exc}")

    if var_names != sorted(g1.var_set | g2.var_set):
        return VerifyResult(False, "var_names != parsed variables")

    t = len(var_names)
    S = 1 << t
    mask = (1 << width) - 1
    var_to_idx = {nm: i for i, nm in enumerate(var_names)}

    declared_sigs, err = _verify_minterm_basis(cert.get("minterm_basis"), var_names, S)
    if err or declared_sigs is None:
        return VerifyResult(False, f"minterm_basis invalid: {err}")

    # Verify opaque_atoms
    opaque_raw = cert.get("opaque_atoms")
    if not isinstance(opaque_raw, list):
        return VerifyResult(False, "opaque_atoms must be a list")
    interner = CanonicalAstInterner()
    opaque_key_to_sid: Dict[int, int] = {}
    for idx, ent in enumerate(opaque_raw):
        if not isinstance(ent, dict):
            return VerifyResult(False, "opaque_atoms entry not dict")
        sid = ent.get("sym_id")
        expr_s = ent.get("expr")
        if not _is_int(sid) or sid != S + idx or not isinstance(expr_s, str):
            return VerifyResult(False, f"opaque_atoms[{idx}] invalid sym_id or expr")
        try:
            go = parse_standalone(expr_s)
        except StandaloneParseError as exc:
            return VerifyResult(False, f"opaque_atoms[{idx}] parse failed: {exc}")
        if not go.var_set.issubset(set(var_names)):
            return VerifyResult(False, f"opaque_atoms[{idx}] unknown variable")
        ck = canonical_ast_key(go, go.root, interner=interner)
        if ck in opaque_key_to_sid:
            return VerifyResult(False, f"opaque_atoms[{idx}] duplicate AST")
        opaque_key_to_sid[ck] = sid

    # Verify every declared atom_expansions entry matches its true pure-Boolean minterm expansion!
    aexp_raw = cert.get("atom_expansions")
    if not isinstance(aexp_raw, list):
        return VerifyResult(False, "atom_expansions must be a list")
    for idx, ent in enumerate(aexp_raw):
        if not isinstance(ent, dict) or not isinstance(ent.get("expr"), str):
            return VerifyResult(False, f"atom_expansions[{idx}] malformed")
        decl_p, err = _parse_poly_list(ent.get("poly"), mask)
        if err or decl_p is None:
            return VerifyResult(False, f"atom_expansions[{idx}]: {err}")
        try:
            ga = parse_standalone(ent["expr"])
        except StandaloneParseError as exc:
            return VerifyResult(False, f"atom_expansions[{idx}] parse failed: {exc}")
        if not ga.var_set.issubset(set(var_names)):
            return VerifyResult(False, f"atom_expansions[{idx}] unknown variable")
        tts_a = _pure_bool_tts(ga, var_to_idx, width, t)
        tt_root = tts_a[ga.root]
        if tt_root is None:
            return VerifyResult(False, f"atom_expansions[{idx}] is not a pure Boolean expression")
        true_p, _ = _tt_to_minterm_poly(tt_root, mask)
        if decl_p != true_p:
            return VerifyResult(False, f"atom_expansions[{idx}] polynomial does not match truth table")

    # Independently re-expand (obf) - (out)
    used_sigs_actual: set[int] = set()
    used_opaque_sids: set[int] = set()

    def expand_graph(g: ParsedGraph) -> Tuple[Optional[Poly], Optional[str]]:
        tts = _pure_bool_tts(g, var_to_idx, width, t)
        outer = _outer_nodes(g)
        ast_cache: Dict[int, int] = {}
        pmemo: Dict[int, Poly] = {}
        for u in g.reachable():
            if u not in outer:
                continue
            nd = g.nodes[u]
            op = nd.op
            if op == "CONST":
                v = nd.val & mask
                pmemo[u] = {} if v == 0 else {(): v}
            elif op == "VAR":
                tt = tts[u]
                assert tt is not None
                p, us = _tt_to_minterm_poly(tt, mask)
                used_sigs_actual.update(us)
                pmemo[u] = p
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
                sv = eval_const_graph_z(g, nd.rhs)
                if sv is None or sv < 0:
                    return None, "Invalid or negative constant shift"
                pmemo[u] = {} if sv >= width else _poly_scale(pmemo[nd.lhs], 1 << sv, mask)
            elif op in ("AND", "OR", "XOR"):
                tt = tts[u]
                if tt is not None:
                    p, us = _tt_to_minterm_poly(tt, mask)
                    used_sigs_actual.update(us)
                    pmemo[u] = p
                else:
                    ck = canonical_ast_key(g, u, ast_cache, interner)
                    sid = opaque_key_to_sid.get(ck)
                    if sid is None:
                        return None, "Opaque bitwise subtree not declared in opaque_atoms"
                    used_opaque_sids.add(sid)
                    pmemo[u] = {(sid,): 1}
            else:
                return None, f"Unsupported outer op {op}"
        return pmemo[g.root], None

    try:
        p1, err = expand_graph(g1)
        if err or p1 is None:
            return VerifyResult(False, f"obf expansion failed: {err}")
        p2, err = expand_graph(g2)
        if err or p2 is None:
            return VerifyResult(False, f"out expansion failed: {err}")
        diff = _poly_add(p1, p2, mask, -1)
    except OverflowError as exc:
        return VerifyResult(False, str(exc))

    if used_sigs_actual != declared_sigs:
        return VerifyResult(False, "minterm_basis does not match actual referenced minterms")
    if used_opaque_sids != set(opaque_key_to_sid.values()):
        return VerifyResult(False, "opaque_atoms contains unused entries")
    if diff:
        return VerifyResult(False, f"Re-expanded polynomial is NOT zero ({len(diff)} nonzero terms)")
    return VerifyResult(True, None)


def _atom_full_tt_if_1state_inv(at: VerifiedAtom, total_vars: int) -> Optional[Tuple[int, ...]]:
    if not at.is_stateless:
        return None
    o0 = at.outs[0][0]
    if not all(at.outs[i][0] == o0 for i in range(1, at.width)):
        return None
    S = 1 << total_vars
    out = [0] * S
    for sig in range(S):
        ss = 0
        for pos, vid in enumerate(at.streams):
            if (sig >> vid) & 1:
                ss |= 1 << pos
        out[sig] = (o0 >> ss) & 1
    return tuple(out)


def _verify_rule1_atom_simp(obf: str, out_expr: str, width: int, cert: Dict[str, Any]) -> VerifyResult:
    if cert.get("width") != width or not _is_int(width) or width < 1:
        return VerifyResult(False, "Width mismatch")
    var_names = cert.get("var_names")
    if not isinstance(var_names, list) or not all(isinstance(v, str) for v in var_names) or var_names != sorted(set(var_names)):
        return VerifyResult(False, "Invalid var_names")
    if cert.get("expanded_poly") != []:
        return VerifyResult(False, "expanded_poly must be empty (zero polynomial)")

    try:
        g1 = parse_standalone(obf)
        g2 = parse_standalone(out_expr)
    except StandaloneParseError as exc:
        return VerifyResult(False, f"Parse error: {exc}")

    if var_names != sorted(g1.var_set | g2.var_set):
        return VerifyResult(False, "var_names != parsed variables")

    t = len(var_names)
    S = 1 << t
    mask = (1 << width) - 1
    var_to_idx = {nm: i for i, nm in enumerate(var_names)}

    declared_sigs, err = _verify_minterm_basis(cert.get("minterm_basis"), var_names, S)
    if err or declared_sigs is None:
        return VerifyResult(False, f"minterm_basis invalid: {err}")

    # 1. Independently verify ALL embedded A6 atoms & derivations
    atoms, derivs, err = verify_atoms_and_derivations(cert.get("atoms"), cert.get("derivations"), t, width)
    if err or atoms is None or derivs is None:
        return VerifyResult(False, f"Embedded atom/derivation verification failed: {err}")

    # 2. Verify symbolic_atoms table (stateful/masked verified BitMachines -> poly sym_id >= S)
    sym_raw = cert.get("symbolic_atoms")
    if not isinstance(sym_raw, list):
        return VerifyResult(False, "symbolic_atoms must be a list")
    atom_id_to_sym: Dict[int, int] = {}
    for idx, ent in enumerate(sym_raw):
        if not isinstance(ent, dict):
            return VerifyResult(False, "symbolic_atoms entry not dict")
        sid = ent.get("sym_id")
        aid = ent.get("atom_id")
        if not _is_int(sid) or sid != S + idx or not _is_int(aid) or not (0 <= aid < len(atoms)):
            return VerifyResult(False, f"symbolic_atoms[{idx}] invalid")
        if aid in atom_id_to_sym or atoms[aid].width != width:
            return VerifyResult(False, f"symbolic_atoms[{idx}] duplicate or wrong-width atom")
        if atoms[aid].is_const or _atom_full_tt_if_1state_inv(atoms[aid], t) is not None:
            return VerifyResult(False, f"symbolic_atoms[{idx}] should have been constant or minterm-expanded")
        atom_id_to_sym[aid] = sid

    # 3. Verify EVERY simplified_subtrees entry via full A6 sub-DAG node verification!
    simp_raw = cert.get("simplified_subtrees")
    if not isinstance(simp_raw, list):
        return VerifyResult(False, "simplified_subtrees must be a list")
    interner = CanonicalAstInterner()
    simp_key_to_poly: Dict[int, Tuple[Poly, set[int]]] = {}
    for idx, ent in enumerate(simp_raw):
        if not isinstance(ent, dict) or not isinstance(ent.get("expr"), str):
            return VerifyResult(False, f"simplified_subtrees[{idx}] malformed")
        try:
            gs = parse_standalone(ent["expr"])
        except StandaloneParseError as exc:
            return VerifyResult(False, f"simplified_subtrees[{idx}] parse failed: {exc}")
        if not gs.var_set.issubset(set(var_names)):
            return VerifyResult(False, f"simplified_subtrees[{idx}] unknown variable")
        nm_s, topo_s, err = parse_cert_dag_and_match(ent.get("subdag"), var_names, gs)
        if err or nm_s is None or topo_s is None:
            return VerifyResult(False, f"simplified_subtrees[{idx}] subdag mismatch: {err}")
        _, root_ba, err = verify_dag_node_proofs(nm_s, topo_s, ent.get("node_proofs"), width, atoms, derivs)
        if err or root_ba is None:
            return VerifyResult(False, f"simplified_subtrees[{idx}] node_proofs failed: {err}")
        res_aid = ent.get("result_atom_id")
        if res_aid != root_ba:
            return VerifyResult(False, f"simplified_subtrees[{idx}] result_atom_id != verified root bit_atom")
        at = atoms[res_aid]
        used_sub: set[int] = set()
        if at.is_const:
            v = at.const_val & mask
            true_p: Poly = {} if v == 0 else {(): v}
        else:
            tt = _atom_full_tt_if_1state_inv(at, t)
            if tt is not None:
                true_p, used_sub = _tt_to_minterm_poly(tt, mask)
            else:
                sid = atom_id_to_sym.get(res_aid)
                if sid is None:
                    return VerifyResult(False, f"simplified_subtrees[{idx}] stateful atom missing from symbolic_atoms")
                true_p = {(sid,): 1}
        decl_p, err = _parse_poly_list(ent.get("poly"), mask)
        if err or decl_p != true_p:
            return VerifyResult(False, f"simplified_subtrees[{idx}] poly does not match verified BitMachine")
        ck = canonical_ast_key(gs, gs.root, interner=interner)
        if ck in simp_key_to_poly:
            return VerifyResult(False, f"simplified_subtrees[{idx}] duplicate subtree AST")
        simp_key_to_poly[ck] = (true_p, used_sub)

    # 4. Independently re-expand (obf) - (out) over the verified basis
    used_sigs_actual: set[int] = set()
    used_simp_keys: set[int] = set()

    def expand_graph(g: ParsedGraph) -> Tuple[Optional[Poly], Optional[str]]:
        tts = _pure_bool_tts(g, var_to_idx, width, t)
        outer = _outer_nodes(g)
        ast_cache: Dict[int, int] = {}
        pmemo: Dict[int, Poly] = {}
        for u in g.reachable():
            if u not in outer:
                continue
            nd = g.nodes[u]
            op = nd.op
            if op == "CONST":
                v = nd.val & mask
                pmemo[u] = {} if v == 0 else {(): v}
            elif op == "VAR":
                tt = tts[u]
                assert tt is not None
                p, us = _tt_to_minterm_poly(tt, mask)
                used_sigs_actual.update(us)
                pmemo[u] = p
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
                sv = eval_const_graph_z(g, nd.rhs)
                if sv is None or sv < 0:
                    return None, "Invalid or negative constant shift"
                pmemo[u] = {} if sv >= width else _poly_scale(pmemo[nd.lhs], 1 << sv, mask)
            elif op in ("AND", "OR", "XOR"):
                tt = tts[u]
                if tt is not None:
                    p, us = _tt_to_minterm_poly(tt, mask)
                    used_sigs_actual.update(us)
                    pmemo[u] = p
                else:
                    ck = canonical_ast_key(g, u, ast_cache, interner)
                    found = simp_key_to_poly.get(ck)
                    if found is None:
                        return None, "Non-pure-Boolean bitwise subtree missing from simplified_subtrees"
                    p_sub, us_sub = found
                    used_simp_keys.add(ck)
                    used_sigs_actual.update(us_sub)
                    pmemo[u] = p_sub
            else:
                return None, f"Unsupported outer op {op}"
        return pmemo[g.root], None

    try:
        p1, err = expand_graph(g1)
        if err or p1 is None:
            return VerifyResult(False, f"obf expansion failed: {err}")
        p2, err = expand_graph(g2)
        if err or p2 is None:
            return VerifyResult(False, f"out expansion failed: {err}")
        diff = _poly_add(p1, p2, mask, -1)
    except OverflowError as exc:
        return VerifyResult(False, str(exc))

    if used_sigs_actual != declared_sigs:
        return VerifyResult(False, "minterm_basis does not match actual referenced minterms")
    if used_simp_keys != set(simp_key_to_poly.keys()):
        return VerifyResult(False, "simplified_subtrees contains unused entries")
    if diff:
        return VerifyResult(False, f"Re-expanded polynomial is NOT zero ({len(diff)} nonzero terms)")
    return VerifyResult(True, None)


def verify_rule1_certificate(obf: str, out_expr: str, width: int, cert: Dict[str, Any]) -> VerifyResult:
    if not isinstance(cert, dict):
        return VerifyResult(False, "Certificate must be a JSON object")
    ct = cert.get("cert_type")
    if ct == "RULE1_SYNTACTIC_MINTERM_POLY":
        return _verify_rule1_syntactic(obf, out_expr, width, cert)
    if ct == "RULE1_ATOM_SIMP_MINTERM_POLY":
        return _verify_rule1_atom_simp(obf, out_expr, width, cert)
    return VerifyResult(False, f"Unexpected Rule 1 cert_type: {ct!r}")
