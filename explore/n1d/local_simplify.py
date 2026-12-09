"""Bottom-up local Rule-1 linear simplifier for mul-inside-bitwise expressions (Task N1d).

Algorithm (per DIRECTIVE_03C.md §3.2):
  1. Walk the AST bottom-up to find every maximal subtree S that contains at least one
     non-constant MUL yet has NO non-constant MUL inside binary bitwise ops (&, |, ^).
  2. Expand S using constant-mask-aware Rule 1 (1-state layered Mealy atoms expanded into
     disjoint masked minterms M_l & mu_sig(x), plus an optional universal-instantiation
     fallback over semantically equivalent stateful sub-atoms when constant masks wrap
     carry-arithmetic expressions like (-4 & (x + y))).
  3. If the expanded polynomial has total degree <= 1 (linear in bitwise/sub-atoms),
     reconstruct a compact signed-coefficient linear expression S_new and verify
     eval64(S_new, X) == eval64(S_old, X) on 10,000 random + structured 64-bit probes.
     Otherwise leave S unchanged.
  4. Because rewriting happens bottom-up, once a child collapses to a linear form, its
     parent bitwise operator loses that mul-inside-bitwise obstruction and can itself
     participate in a larger outer maximal subtree.
"""

from __future__ import annotations

import ast
import time
from dataclasses import dataclass
from typing import Dict, List, Optional, Sequence, Tuple

import numpy as np

from explore.n1_regular.linear_rep import (
    _AtomLimitError,
    _LayeredAtom,
    _atom_var,
    _compile_bitwise_subtree,
    _const_eval_z,
    _poly_add,
    _poly_mul,
    _poly_scale,
    _weighted_to_atom,
    parse_n1_expr,
)
from src.eval_ref import eval_dag_batch64, make_structured_and_random_probes64
from src.parser import parse_pair

MASK64 = (1 << 64) - 1
SIGN64 = 1 << 63

_PROBE10K_CACHE: Dict[int, np.ndarray] = {}


def _get_probes_10k(nv: int) -> np.ndarray:
    k = max(nv, 1)
    arr = _PROBE10K_CACHE.get(k)
    if arr is None:
        arr = make_structured_and_random_probes64(k, n_random=10_000, seed=20261211 + k)
        _PROBE10K_CACHE[k] = arr
    return arr


def _signed64(v: int) -> int:
    u = v & MASK64
    return u - (1 << 64) if u >= SIGN64 else u


def _format_const(c: int) -> str:
    s = _signed64(c)
    return f"({s})" if s < 0 else str(s)


def _minterm_expr(sig: int, var_names: Sequence[str]) -> str:
    parts = [nm if ((sig >> i) & 1) else f"(~{nm})" for i, nm in enumerate(var_names)]
    if not parts:
        return "(-1)"
    return "(" + " & ".join(parts) + ")" if len(parts) > 1 else parts[0]


def _bool_sigs_to_expr(sigs: Tuple[int, ...], var_names: Sequence[str]) -> str:
    """Compact Boolean expression whose truth table is 1 on sig in sigs (all sig > 0) and 0 elsewhere."""
    t = len(var_names)
    S = 1 << t
    sig_set = set(sigs)
    if not sig_set:
        return "0"
    if len(sig_set) == S - 1:
        # All nonzero inputs -> OR of all variables
        return "(" + " | ".join(var_names) + ")" if t > 1 else var_names[0]
    # Fast recognition of common 1-var and 2-var Boolean formulas
    for i in range(t):
        v_sigs = {s for s in range(1, S) if (s >> i) & 1}
        if sig_set == v_sigs:
            return var_names[i]
    for i in range(t):
        for j in range(i + 1, t):
            si = {s for s in range(1, S) if (s >> i) & 1}
            sj = {s for s in range(1, S) if (s >> j) & 1}
            if sig_set == (si & sj):
                return f"({var_names[i]} & {var_names[j]})"
            if sig_set == (si | sj):
                return f"({var_names[i]} | {var_names[j]})"
            if sig_set == (si ^ sj):
                return f"({var_names[i]} ^ {var_names[j]})"
            if sig_set == (si - sj):
                return f"({var_names[i]} & (~{var_names[j]}))"
            if sig_set == (sj - si):
                return f"((~{var_names[i]}) & {var_names[j]})"
    # General exact SOP over minterms (pairwise disjoint -> OR == sum)
    terms = [_minterm_expr(s, var_names) for s in sorted(sig_set)]
    return terms[0] if len(terms) == 1 else "(" + " | ".join(terms) + ")"


def _dag_node_to_str(dag, u: int) -> str:
    nd = dag.nodes[u]
    op = nd.op
    if op == "CONST":
        return _format_const(nd.val)
    if op == "VAR":
        return dag.var_names[nd.a]
    if op == "NEG":
        return f"(-{_dag_node_to_str(dag, nd.a)})"
    if op == "NOT":
        return f"(~{_dag_node_to_str(dag, nd.a)})"
    sym = {"ADD": "+", "SUB": "-", "MUL": "*", "AND": "&", "OR": "|", "XOR": "^", "SHL": "<<"}.get(op)
    if sym is None:
        raise ValueError(f"Unsupported op {op}")
    return f"({_dag_node_to_str(dag, nd.a)} {sym} {_dag_node_to_str(dag, nd.b)})"


def _expand_rule1_to_linear_expr(
    expr: str,
    w: int = 64,
    dim_cap: int = 10000,
    state_cap: int = 1024,
    alphabet_cap: int = 8,
    max_masked_minterms: int = 256,
    timeout_s: float = 5.0,
) -> Optional[str]:
    """Try constant-mask-aware Rule-1 expansion of `expr` (assumed mul-outside-bitwise).
    Returns a compact linear expression string iff the expanded polynomial has degree <= 1;
    otherwise returns None.
    """
    mask = (1 << w) - 1
    deadline = time.perf_counter() + timeout_s
    try:
        dag = parse_n1_expr(expr)
    except Exception:
        return None
    t = len(dag.var_names)
    if t > alphabet_cap:
        return None

    atom_list: List[_LayeredAtom] = []
    atom_orig_node: List[int] = []
    atom_to_id: Dict[_LayeredAtom, int] = {}
    inner_memo: Dict[int, Tuple[int, List[Tuple[int, _LayeredAtom]]]] = {}

    def intern_atom(a: _LayeredAtom, node_u: int) -> Dict[Tuple[int, ...], int]:
        if a.max_states == 1:
            is_c = True
            cval = 0
            for i in range(w):
                o0 = a.outs[i][0]
                b0 = o0[0]
                if any(b != b0 for b in o0):
                    is_c = False
                    break
                if b0:
                    cval |= 1 << i
            if is_c:
                return {(): cval & mask} if (cval & mask) else {}
        aid = atom_to_id.get(a)
        if aid is None:
            aid = len(atom_list)
            atom_to_id[a] = aid
            atom_list.append(a)
            atom_orig_node.append(node_u)
        return {(aid,): 1}

    outer_nodes: set[int] = set()
    stk = [dag.root]
    while stk:
        u = stk.pop()
        if u in outer_nodes:
            continue
        outer_nodes.add(u)
        nd = dag.nodes[u]
        if nd.op in ("ADD", "SUB", "MUL"):
            stk.append(nd.a)
            stk.append(nd.b)
        elif nd.op in ("NEG", "NOT"):
            stk.append(nd.a)
        elif nd.op == "SHL":
            sv = _const_eval_z(dag, nd.b)
            if sv is not None and sv >= 0:
                stk.append(nd.a)

    poly_memo: Dict[int, Dict[Tuple[int, ...], int]] = {}
    try:
        for u in dag.reachable():
            if u not in outer_nodes:
                continue
            if time.perf_counter() > deadline:
                return None
            nd = dag.nodes[u]
            op = nd.op
            if op == "CONST":
                v = nd.val & mask
                poly_memo[u] = {} if v == 0 else {(): v}
            elif op == "VAR":
                poly_memo[u] = intern_atom(_atom_var(nd.a, w, t), u)
            elif op == "NEG":
                poly_memo[u] = _poly_scale(poly_memo[nd.a], -1, mask)
            elif op == "NOT":
                neg_p = _poly_scale(poly_memo[nd.a], -1, mask)
                poly_memo[u] = _poly_add(neg_p, {(): (-1) & mask}, mask, 1)
            elif op == "ADD":
                poly_memo[u] = _poly_add(poly_memo[nd.a], poly_memo[nd.b], mask, 1)
            elif op == "SUB":
                poly_memo[u] = _poly_add(poly_memo[nd.a], poly_memo[nd.b], mask, -1)
            elif op == "MUL":
                poly_memo[u] = _poly_mul(poly_memo[nd.a], poly_memo[nd.b], mask, poly_cap=dim_cap * 8)
            elif op == "SHL":
                sv = _const_eval_z(dag, nd.b)
                if sv is None or sv < 0:
                    return None
                poly_memo[u] = {} if sv >= w else _poly_scale(poly_memo[nd.a], 1 << sv, mask)
            elif op in ("AND", "OR", "XOR"):
                k_sub, t_sub = _compile_bitwise_subtree(dag, u, w, t, state_cap, deadline, inner_memo)
                atom = _weighted_to_atom(w, t, k_sub, t_sub, state_cap, deadline)
                poly_memo[u] = intern_atom(atom, u)
            else:
                return None
    except _AtomLimitError:
        return None

    poly = poly_memo[dag.root]
    if not poly:
        return "0"

    # Expand ALL 1-state atoms (both layer-invariant and constant-masked layer-dependent!)
    # into disjoint masked minterms M_l & mu_sig(x) (sig = 1..2^t - 1).
    S = 1 << t
    one_state_ids = [aid for aid, a in enumerate(atom_list) if a.max_states == 1]

    if t > 0 and one_state_ids:
        # Partition bit layers 0..w-1 by joint truth-table slice across all 1-state atoms
        slice_to_mask: Dict[Tuple[Tuple[int, ...], ...], int] = {}
        for i in range(w):
            sl = tuple(atom_list[aid].outs[i][0] for aid in one_state_ids)
            slice_to_mask[sl] = slice_to_mask.get(sl, 0) | (1 << i)
        layer_classes = list(slice_to_mask.items())  # [(joint_tt_tuple, bitmask), ...]
        L = len(layer_classes)
        if L * (S - 1) > max_masked_minterms:
            return None

        # Symbol ids:
        #   stateful atoms keep ids 0..n_stateful-1
        #   masked minterms (l, sig) get ids starting at n_stateful
        stateful_orig_nodes: List[int] = []
        old_to_poly: Dict[int, Dict[Tuple[int, ...], int]] = {}
        for aid, a in enumerate(atom_list):
            if a.max_states > 1:
                sid = len(stateful_orig_nodes)
                stateful_orig_nodes.append(atom_orig_node[aid])
                old_to_poly[aid] = {(sid,): 1}

        n_stateful = len(stateful_orig_nodes)
        mm_map: Dict[Tuple[int, int], int] = {}
        mm_info: List[Tuple[int, int]] = []  # mid - n_stateful -> (bitmask M_l, sig)

        def get_mm_id(bitmask: int, sig: int) -> int:
            key = (bitmask, sig)
            mid = mm_map.get(key)
            if mid is None:
                mid = n_stateful + len(mm_info)
                mm_map[key] = mid
                mm_info.append(key)
            return mid

        for pos, aid in enumerate(one_state_ids):
            p_atom: Dict[Tuple[int, ...], int] = {}
            c0_acc = 0
            for joint_tt, bitmask in layer_classes:
                tt = joint_tt[pos]
                b0 = tt[0]
                if b0:
                    c0_acc = (c0_acc + bitmask) & mask
                for sig in range(1, S):
                    diff = (tt[sig] - b0) & mask
                    if diff != 0:
                        mid = get_mm_id(bitmask, sig)
                        p_atom[(mid,)] = (p_atom.get((mid,), 0) + diff) & mask
                        if p_atom[(mid,)] == 0:
                            p_atom.pop((mid,), None)
            if c0_acc != 0:
                p_atom[()] = c0_acc
            old_to_poly[aid] = p_atom

        try:
            new_poly: Dict[Tuple[int, ...], int] = {}
            for mon, c in poly.items():
                if time.perf_counter() > deadline:
                    return None
                term_p: Dict[Tuple[int, ...], int] = {(): c}
                for aid in mon:
                    term_p = _poly_mul(term_p, old_to_poly[aid], mask, poly_cap=dim_cap * 8)
                new_poly = _poly_add(new_poly, term_p, mask, 1)
        except _AtomLimitError:
            return None
    else:
        n_stateful = len(atom_list)
        stateful_orig_nodes = list(atom_orig_node)
        mm_info = []
        new_poly = poly

    if not new_poly:
        return "0"
    max_deg = max(len(mon) for mon in new_poly.keys())
    if max_deg > 1:
        return None

    # Reconstruct compact linear expression from degree <= 1 polynomial `new_poly`!
    terms_out: List[str] = []
    c0 = new_poly.get((), 0)
    if c0 != 0:
        terms_out.append(_format_const(c0))

    # Stateful linear terms
    for mon, coeff in sorted(new_poly.items()):
        if len(mon) != 1:
            continue
        sym_id = mon[0]
        if sym_id < n_stateful:
            sc = _signed64(coeff)
            sub_s = _dag_node_to_str(dag, stateful_orig_nodes[sym_id])
            if sc == 1:
                terms_out.append(sub_s)
            elif sc == -1:
                terms_out.append(f"(-{sub_s})")
            else:
                terms_out.append(f"({_format_const(coeff)} * {sub_s})")

    # Masked minterm linear terms:
    # 1. Group by (signed_coeff, sig) -> bitwise OR masks (masks are pairwise disjoint!)
    coeff_sig_mask: Dict[Tuple[int, int], int] = {}
    for mon, coeff in new_poly.items():
        if len(mon) != 1:
            continue
        sym_id = mon[0]
        if sym_id >= n_stateful:
            bitmask, sig = mm_info[sym_id - n_stateful]
            sc = _signed64(coeff)
            k = (sc, sig)
            coeff_sig_mask[k] = coeff_sig_mask.get(k, 0) | bitmask

    # 2. Group by (signed_coeff, combined_mask) -> union of sigs (disjoint minterms -> bitwise OR!)
    coeff_mask_sigs: Dict[Tuple[int, int], List[int]] = {}
    for (sc, sig), cmask in coeff_sig_mask.items():
        coeff_mask_sigs.setdefault((sc, cmask), []).append(sig)

    for (sc, cmask), sigs in sorted(coeff_mask_sigs.items()):
        b_expr = _bool_sigs_to_expr(tuple(sorted(sigs)), dag.var_names)
        if cmask != mask:
            b_expr = f"({_format_const(cmask)} & {b_expr})"
        if sc == 1:
            terms_out.append(b_expr)
        elif sc == -1:
            terms_out.append(f"(-{b_expr})")
        else:
            terms_out.append(f"({_format_const(sc)} * {b_expr})")

    if not terms_out:
        return "0"
    return terms_out[0] if len(terms_out) == 1 else "(" + " + ".join(terms_out) + ")"


def _try_stateful_universal_linearize(expr: str, w: int = 64, timeout_s: float = 5.0) -> Optional[str]:
    """Fallback for when a maximal mul-outside-bitwise subtree wraps stateful arithmetic inside
    bitwise ops (e.g. (-4 & (x + y)) * (-4 | (x + y)) + (-4 & ~(x + y)) * (~(-4) & (x + y))).

    Replaces distinct maximal arithmetic-containing operands of (&, |, ^) by fresh symbolic
    variables u0, u1, ... (deduplicating semantically identical operands via _LayeredAtom),
    applies _expand_rule1_to_linear_expr over the fresh variables, and substitutes the original
    subexpressions back if the result is linear (degree <= 1).
    """
    try:
        tree = ast.parse(expr, mode="eval")
    except SyntaxError:
        return None

    # Find arithmetic-containing subtrees immediately inside &, |, ^
    def has_arith(nd: ast.AST) -> bool:
        if isinstance(nd, ast.BinOp) and isinstance(nd.op, (ast.Add, ast.Sub, ast.Mult, ast.LShift)):
            return True
        if isinstance(nd, ast.UnaryOp) and isinstance(nd.op, ast.USub):
            # Unary minus on a constant is just a constant, not carry arithmetic
            if isinstance(nd.operand, ast.Constant):
                return False
            return True
        return any(has_arith(ch) for ch in ast.iter_child_nodes(nd))

    def is_const_ast(nd: ast.AST) -> bool:
        if isinstance(nd, ast.Constant):
            return True
        if isinstance(nd, ast.UnaryOp):
            return is_const_ast(nd.operand)
        if isinstance(nd, ast.BinOp):
            return is_const_ast(nd.left) and is_const_ast(nd.right)
        return False

    # Collect candidate subexpressions (direct non-const arithmetic operands of &, |, ^,
    # unwrapping leading ~ so B and ~B share the same variable u_i!).
    cand_strs: List[str] = []

    def scan(nd: ast.AST) -> None:
        if isinstance(nd, ast.BinOp) and isinstance(nd.op, (ast.BitAnd, ast.BitOr, ast.BitXor)):
            for side in (nd.left, nd.right):
                core = side.operand if (isinstance(side, ast.UnaryOp) and isinstance(side.op, ast.Invert)) else side
                if (not is_const_ast(core)) and has_arith(core):
                    cand_strs.append(ast.unparse(core))
                else:
                    scan(side)
            return
        for ch in ast.iter_child_nodes(nd):
            scan(ch)

    scan(tree.body)
    if not cand_strs:
        return None

    # Semantic deduplication via _LayeredAtom over the full expression's variable list
    try:
        full_dag = parse_n1_expr(expr)
    except Exception:
        return None
    vnames = full_dag.var_names
    t = len(vnames)
    if t > 8:
        return None
    deadline = time.perf_counter() + timeout_s

    atom_to_uid: Dict[_LayeredAtom, str] = {}
    str_to_uid: Dict[str, str] = {}
    uid_to_expr: Dict[str, str] = {}
    for cs in cand_strs:
        if cs in str_to_uid:
            continue
        try:
            cdag = parse_n1_expr(cs, list(vnames))
            k_sub, t_sub = _compile_bitwise_subtree(cdag, cdag.root, w, len(cdag.var_names), 1024, deadline, {})
            atom = _weighted_to_atom(w, len(cdag.var_names), k_sub, t_sub, 1024, deadline)
        except Exception:
            return None
        uid = atom_to_uid.get(atom)
        if uid is None:
            if len(atom_to_uid) >= 4:
                return None
            uid = f"__n1d_u{len(atom_to_uid)}__"
            atom_to_uid[atom] = uid
            uid_to_expr[uid] = cs
        str_to_uid[cs] = uid

    # Substitute occurrences inside bitwise ops with their fresh variable uid
    class _Abstractor(ast.NodeTransformer):
        def visit_BinOp(self, node: ast.BinOp) -> ast.AST:
            if isinstance(node.op, (ast.BitAnd, ast.BitOr, ast.BitXor)):
                for attr in ("left", "right"):
                    side = getattr(node, attr)
                    is_inv = isinstance(side, ast.UnaryOp) and isinstance(side.op, ast.Invert)
                    core = side.operand if is_inv else side
                    cs = ast.unparse(core)
                    if cs in str_to_uid:
                        rep: ast.AST = ast.Name(id=str_to_uid[cs], ctx=ast.Load())
                        if is_inv:
                            rep = ast.UnaryOp(op=ast.Invert(), operand=rep)
                        setattr(node, attr, rep)
                    else:
                        setattr(node, attr, self.visit(side))
                return node
            return self.generic_visit(node)

    abs_tree = _Abstractor().visit(ast.parse(expr, mode="eval"))
    ast.fix_missing_locations(abs_tree)
    abs_expr = ast.unparse(abs_tree)

    lin_abs = _expand_rule1_to_linear_expr(abs_expr, w=w, timeout_s=timeout_s)
    if lin_abs is None:
        return None

    # Substitute fresh variables back to their original subexpressions
    class _SubstBack(ast.NodeTransformer):
        def visit_Name(self, node: ast.Name) -> ast.AST:
            if node.id in uid_to_expr:
                return ast.parse(uid_to_expr[node.id], mode="eval").body
            return node

    final_tree = _SubstBack().visit(ast.parse(lin_abs, mode="eval"))
    ast.fix_missing_locations(final_tree)
    return ast.unparse(final_tree)


def _verify_subtree_equiv_10k(old_expr: str, new_expr: str) -> bool:
    """Mandatory §3.2 item 4 soundness guard: verify replacement equality on 10,000 random + structured 64-bit probes."""
    d1, d2, names = parse_pair(old_expr, new_expr)
    X = _get_probes_10k(len(names))
    return bool(np.array_equal(eval_dag_batch64(d1, X), eval_dag_batch64(d2, X)))


@dataclass
class LocalSimplifyStats:
    simplified_expr: str
    replacements_made: int
    subtrees_attempted: int
    probe_checks_run: int
    probe_failures: int


def _analyze_ast_flags(node: ast.AST) -> Tuple[bool, bool, bool]:
    """Return (is_const, has_nonconst_mul, has_mul_in_bw) for an AST node."""
    if isinstance(node, ast.Constant):
        return True, False, False
    if isinstance(node, ast.Name):
        return False, False, False
    if isinstance(node, ast.UnaryOp):
        c, m, mb = _analyze_ast_flags(node.operand)
        return c, m, mb
    if isinstance(node, ast.BinOp):
        lc, lm, lmb = _analyze_ast_flags(node.left)
        rc, rm, rmb = _analyze_ast_flags(node.right)
        is_c = lc and rc
        if isinstance(node.op, ast.Mult):
            has_m = (not lc and not rc) or lm or rm
            return is_c, has_m, lmb or rmb
        if isinstance(node.op, (ast.BitAnd, ast.BitOr, ast.BitXor)):
            has_m = lm or rm
            has_mb = lmb or rmb or lm or rm
            return is_c, has_m, has_mb
        return is_c, lm or rm, lmb or rmb
    return False, False, False


def simplify_expr_bottom_up(expr: str, w: int = 64, timeout_s: float = 5.0) -> LocalSimplifyStats:
    """Bottom-up maximal mul-outside-bitwise local Rule-1 simplification (DIRECTIVE_03C §3.2)."""
    deadline = time.perf_counter() + timeout_s
    tree = ast.parse(expr, mode="eval")

    replacements = 0
    attempted = 0
    probes_run = 0
    probe_fails = 0

    def try_simplify_node(nd: ast.AST) -> Tuple[ast.AST, bool]:
        nonlocal replacements, attempted, probes_run, probe_fails
        if time.perf_counter() > deadline:
            return nd, False
        old_s = ast.unparse(nd)
        attempted += 1
        rem_t = max(0.2, deadline - time.perf_counter())
        new_s = _expand_rule1_to_linear_expr(old_s, w=w, timeout_s=rem_t)
        if new_s is None:
            new_s = _try_stateful_universal_linearize(old_s, w=w, timeout_s=max(0.2, deadline - time.perf_counter()))
        if new_s is None:
            return nd, False
        probes_run += 1
        ok = _verify_subtree_equiv_10k(old_s, new_s)
        if not ok:
            probe_fails += 1
            raise RuntimeError(f"SOUNDNESS FAILURE in subtree replacement: old={old_s[:120]} new={new_s[:120]}")
        replacements += 1
        return ast.parse(new_s, mode="eval").body, True

    def walk(nd: ast.AST) -> Tuple[ast.AST, bool, bool, bool]:
        """Post-order traversal returning (new_node, is_const, has_nonconst_mul, has_mul_in_bw)."""
        if isinstance(nd, ast.Constant):
            return nd, True, False, False
        if isinstance(nd, ast.Name):
            return nd, False, False, False
        if isinstance(nd, ast.UnaryOp):
            op_new, c, m, mb = walk(nd.operand)
            nd.operand = op_new
            return nd, c, m, mb
        if isinstance(nd, ast.BinOp):
            l_new, lc, lm, lmb = walk(nd.left)
            r_new, rc, rm, rmb = walk(nd.right)
            nd.left = l_new
            nd.right = r_new

            is_bw = isinstance(nd.op, (ast.BitAnd, ast.BitOr, ast.BitXor))
            # If this node WOULD have mul_in_bw == True, then any child with
            # (has_nonconst_mul == True and has_mul_in_bw == False) is a MAXIMAL
            # mul-outside-bitwise subtree! Simplify such children now.
            would_be_mb = (lmb or rmb or lm or rm) if is_bw else (lmb or rmb)
            if would_be_mb:
                if lm and not lmb:
                    nd.left, changed = try_simplify_node(nd.left)
                    if changed:
                        lc, lm, lmb = _analyze_ast_flags(nd.left)
                if rm and not rmb:
                    nd.right, changed = try_simplify_node(nd.right)
                    if changed:
                        rc, rm, rmb = _analyze_ast_flags(nd.right)

            is_c = lc and rc
            if isinstance(nd.op, ast.Mult):
                has_m = (not lc and not rc) or lm or rm
                return nd, is_c, has_m, lmb or rmb
            if is_bw:
                has_m = lm or rm
                has_mb = lmb or rmb or lm or rm
                return nd, is_c, has_m, has_mb
            return nd, is_c, lm or rm, lmb or rmb
        return nd, False, False, False

    new_root, _c, m_root, mb_root = walk(tree.body)
    # If the entire root now has has_nonconst_mul == True and has_mul_in_bw == False,
    # try simplifying the root itself so constant-mul identities at root also collapse to IN-class!
    if m_root and not mb_root:
        new_root, _ = try_simplify_node(new_root)

    tree.body = new_root
    ast.fix_missing_locations(tree)
    return LocalSimplifyStats(
        simplified_expr=ast.unparse(tree),
        replacements_made=replacements,
        subtrees_attempted=attempted,
        probe_checks_run=probes_run,
        probe_failures=probe_fails,
    )
