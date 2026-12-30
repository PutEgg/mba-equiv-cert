"""Production equational proof-tree builder (`EQUATIONAL_PROOF_TREE` v1).

Constructs compact hash-consed DAG proof trees conforming to `docs/CERTIFICATE_FORMAT.md` §9
and enforces all six proof-tree resource limits (`MAX_TREE_RAW_NODES`, `MAX_TREE_INTERNED_NODES`,
`MAX_STEP_NEW_NODES`, `MAX_TOTAL_NEW_NODES`, `MAX_PROOF_STEPS`, `MAX_LEAF_EXPR_CHARS`) during
construction so oversized trees raise `ProofTreeEmitLimitError` cleanly rather than emitting
an invalid tree.

Zero imports from `explore/` (DIRECTIVE_08A §3.1).
"""

from __future__ import annotations

from typing import Any, Dict, List, Optional, Set, Tuple

from src.ir import ExprDAG
from tools.verify_cert_standalone import (
    ALLOWED_TREE_BINARY_OPS,
    ALLOWED_TREE_UNARY_OPS,
    MAX_LEAF_EXPR_CHARS,
    MAX_PROOF_STEPS,
    MAX_STEP_NEW_NODES,
    MAX_TOTAL_NEW_NODES,
    MAX_TREE_INTERNED_NODES,
    MAX_TREE_RAW_NODES,
    ParsedGraph,
    StandaloneParseError,
    _check_const_z_bound,
    parse_standalone,
    validate_shl_shift_z,
)

_OP_TO_SYM: Dict[str, str] = {
    "ADD": "+",
    "SUB": "-",
    "MUL": "*",
    "AND": "&",
    "OR": "|",
    "XOR": "^",
    "SHL": "<<",
}


class ProofTreeEmitLimitError(ValueError):
    """Raised when constructing a proof tree hits one of the specification size limits."""


class ProofTreeBuilder:
    """Hash-consed topological DAG & step builder for `EQUATIONAL_PROOF_TREE` v1."""

    def __init__(self, width: int, forbidden_vars: Optional[Set[str]] = None) -> None:
        self.width = int(width)
        self.raw_nodes: List[Dict[str, Any]] = []
        self._node_tuples: List[tuple] = []
        self._intern: Dict[tuple, int] = {}
        self._const_z: List[Optional[int]] = []
        self._infix_cache: Dict[int, str] = {}
        self.steps: List[Dict[str, Any]] = []
        self.step_pairs: List[Tuple[int, int]] = []
        self._total_subst_new_nodes = 0
        self._used_vars: Set[str] = set(forbidden_vars) if forbidden_vars else set()
        self._fresh_seq = 0
        self.hole_var = self.fresh_var("__j3_hole")

    def fresh_var(self, prefix: str = "__j3_v") -> str:
        while True:
            cand = f"{prefix}{self._fresh_seq}__"
            self._fresh_seq += 1
            if cand not in self._used_vars:
                self._used_vars.add(cand)
                return cand

    def _alloc_node(self, key: tuple, raw: Dict[str, Any], cz: Optional[int]) -> int:
        nid = self._intern.get(key)
        if nid is not None:
            return nid
        if len(self.raw_nodes) >= MAX_TREE_RAW_NODES:
            raise ProofTreeEmitLimitError("tree_raw_nodes_limit")
        if len(self.raw_nodes) >= MAX_TREE_INTERNED_NODES:
            raise ProofTreeEmitLimitError("tree_interned_nodes_limit")
        nid = len(self.raw_nodes)
        self.raw_nodes.append(raw)
        self._node_tuples.append(key)
        self._intern[key] = nid
        self._const_z.append(cz)
        return nid

    def var(self, name: str) -> int:
        self._used_vars.add(name)
        return self._alloc_node(("VAR", name), {"op": "VAR", "name": name}, None)

    def const(self, val: int) -> int:
        v = _check_const_z_bound(int(val))
        return self._alloc_node(("CONST", v), {"op": "CONST", "val": v}, v)

    def unary(self, op: str, lhs: int) -> int:
        if op not in ALLOWED_TREE_UNARY_OPS:
            raise StandaloneParseError(f"[UNSUPPORTED_OP] {op}")
        l_tup = self._node_tuples[lhs]
        if op == "NEG" and l_tup[0] == "CONST":
            return self.const(-l_tup[1])
        cz_l = self._const_z[lhs]
        cz = None if cz_l is None else _check_const_z_bound(-cz_l if op == "NEG" else ~cz_l)
        return self._alloc_node((op, lhs), {"op": op, "lhs": lhs}, cz)

    def binary(self, op: str, lhs: int, rhs: int) -> int:
        if op not in ALLOWED_TREE_BINARY_OPS:
            raise StandaloneParseError(f"[UNSUPPORTED_OP] {op}")
        a, b = self._const_z[lhs], self._const_z[rhs]
        if op == "SHL":
            vb = validate_shl_shift_z(b, self.width)
            if a is None:
                cz: Optional[int] = None
            elif a == 0:
                cz = 0
            else:
                cz = _check_const_z_bound(a << vb)
        elif a is None or b is None:
            cz = None
        elif op == "ADD":
            cz = _check_const_z_bound(a + b)
        elif op == "SUB":
            cz = _check_const_z_bound(a - b)
        elif op == "MUL":
            cz = _check_const_z_bound(a * b)
        elif op == "AND":
            cz = _check_const_z_bound(a & b)
        elif op == "OR":
            cz = _check_const_z_bound(a | b)
        else:
            cz = _check_const_z_bound(a ^ b)
        return self._alloc_node((op, lhs, rhs), {"op": op, "lhs": lhs, "rhs": rhs}, cz)

    def import_parsed_graph(self, g: ParsedGraph) -> int:
        memo: Dict[int, int] = {}
        stk: List[Tuple[int, bool]] = [(g.root, False)]
        while stk:
            u, done = stk.pop()
            if u in memo:
                continue
            nd = g.nodes[u]
            op = nd.op
            if op == "VAR":
                memo[u] = self.var(nd.var_name)
            elif op == "CONST":
                memo[u] = self.const(nd.val)
            elif op in ALLOWED_TREE_UNARY_OPS:
                if not done:
                    stk.append((u, True))
                    stk.append((nd.lhs, False))
                else:
                    memo[u] = self.unary(op, memo[nd.lhs])
            elif op in ALLOWED_TREE_BINARY_OPS:
                if not done:
                    stk.append((u, True))
                    stk.append((nd.rhs, False))
                    stk.append((nd.lhs, False))
                else:
                    memo[u] = self.binary(op, memo[nd.lhs], memo[nd.rhs])
            else:
                raise StandaloneParseError(f"[UNSUPPORTED_OP] {op}")
        return memo[g.root]

    def import_expr_str(self, expr: str) -> int:
        g = parse_standalone(expr, self.width)
        return self.import_parsed_graph(g)

    def import_expr_dag(
        self,
        dag: ExprDAG,
        root_u: Optional[int] = None,
        var_override: Optional[Dict[int, int]] = None,
    ) -> int:
        target = dag.root if root_u is None else root_u
        memo: Dict[int, int] = {}
        stk: List[Tuple[int, bool]] = [(target, False)]
        while stk:
            u, done = stk.pop()
            if u in memo:
                continue
            nd = dag.nodes[u]
            op = nd.op
            if op == "VAR":
                if var_override is not None and nd.lhs in var_override:
                    memo[u] = var_override[nd.lhs]
                else:
                    memo[u] = self.var(dag.var_names[nd.lhs])
            elif op == "CONST":
                memo[u] = self.const(nd.val)
            elif op in ALLOWED_TREE_UNARY_OPS:
                if not done:
                    stk.append((u, True))
                    stk.append((nd.lhs, False))
                else:
                    memo[u] = self.unary(op, memo[nd.lhs])
            elif op in ALLOWED_TREE_BINARY_OPS:
                if not done:
                    stk.append((u, True))
                    stk.append((nd.rhs, False))
                    stk.append((nd.lhs, False))
                else:
                    memo[u] = self.binary(op, memo[nd.lhs], memo[nd.rhs])
            else:
                raise StandaloneParseError(f"[UNSUPPORTED_OP] {op}")
        return memo[target]

    def _subst_multi_checked(self, roots: Tuple[int, ...], sigma: Dict[str, int], track_step_caps: bool) -> List[int]:
        if not sigma:
            return list(roots)
        before_count = len(self.raw_nodes)
        memo: Dict[int, int] = {}
        for r in roots:
            if r in memo:
                continue
            stk: List[Tuple[int, bool]] = [(r, False)]
            while stk:
                cur, done = stk.pop()
                if cur in memo:
                    continue
                tup = self._node_tuples[cur]
                op = tup[0]
                if op == "VAR":
                    repl = sigma.get(tup[1])
                    memo[cur] = cur if repl is None else repl
                elif op == "CONST":
                    memo[cur] = cur
                elif op in ALLOWED_TREE_UNARY_OPS:
                    ch = tup[1]
                    if not done:
                        stk.append((cur, True))
                        stk.append((ch, False))
                    else:
                        nch = memo[ch]
                        memo[cur] = cur if nch == ch else self.unary(op, nch)
                else:
                    lc, rc = tup[1], tup[2]
                    if not done:
                        stk.append((cur, True))
                        stk.append((rc, False))
                        stk.append((lc, False))
                    else:
                        nlc, nrc = memo[lc], memo[rc]
                        memo[cur] = cur if (nlc == lc and nrc == rc) else self.binary(op, nlc, nrc)
                if track_step_caps:
                    added = len(self.raw_nodes) - before_count
                    if added > MAX_STEP_NEW_NODES:
                        raise ProofTreeEmitLimitError("step_new_nodes_limit")
                    if self._total_subst_new_nodes + added > MAX_TOTAL_NEW_NODES:
                        raise ProofTreeEmitLimitError("total_new_nodes_limit")
        if track_step_caps:
            self._total_subst_new_nodes += len(self.raw_nodes) - before_count
        return [memo[r] for r in roots]

    def subst_node(self, root_nid: int, sigma: Dict[str, int]) -> int:
        return self._subst_multi_checked((root_nid,), sigma, track_step_caps=False)[0]

    def to_infix_node(self, root_nid: int) -> str:
        cached = self._infix_cache.get(root_nid)
        if cached is not None:
            return cached
        stk: List[Tuple[int, bool]] = [(root_nid, False)]
        while stk:
            cur, done = stk.pop()
            if cur in self._infix_cache:
                continue
            tup = self._node_tuples[cur]
            op = tup[0]
            if op == "VAR":
                self._infix_cache[cur] = tup[1]
            elif op == "CONST":
                v = tup[1]
                self._infix_cache[cur] = f"({v})" if v < 0 else str(v)
            elif op in ALLOWED_TREE_UNARY_OPS:
                ch = tup[1]
                if not done:
                    stk.append((cur, True))
                    stk.append((ch, False))
                else:
                    sym = "-" if op == "NEG" else "~"
                    self._infix_cache[cur] = f"({sym}{self._infix_cache[ch]})"
            else:
                lc, rc = tup[1], tup[2]
                if not done:
                    stk.append((cur, True))
                    stk.append((rc, False))
                    stk.append((lc, False))
                else:
                    self._infix_cache[cur] = f"({self._infix_cache[lc]} {_OP_TO_SYM[op]} {self._infix_cache[rc]})"
        return self._infix_cache[root_nid]

    def _push_step(self, step: Dict[str, Any], lhs: int, rhs: int) -> int:
        if len(self.steps) >= MAX_PROOF_STEPS:
            raise ProofTreeEmitLimitError("proof_steps_limit")
        sid = len(self.steps)
        self.steps.append(step)
        self.step_pairs.append((lhs, rhs))
        return sid

    def add_refl(self, nid: int) -> int:
        return self._push_step({"rule": "REFL", "lhs": nid, "rhs": nid}, nid, nid)

    def add_symm(self, prem: int) -> int:
        pl, pr = self.step_pairs[prem]
        if pl == pr:
            return prem
        return self._push_step({"rule": "SYMM", "lhs": pr, "rhs": pl, "prem": prem}, pr, pl)

    def add_trans(self, prem1: Optional[int], prem2: Optional[int]) -> Optional[int]:
        if prem1 is None:
            return prem2
        if prem2 is None:
            return prem1
        a, b1 = self.step_pairs[prem1]
        b2, c = self.step_pairs[prem2]
        if b1 != b2:
            raise ValueError(f"TRANS mismatch: step {prem1} rhs={b1} != step {prem2} lhs={b2}")
        if a == b1:
            return prem2
        if b2 == c:
            return prem1
        return self._push_step({"rule": "TRANS", "lhs": a, "rhs": c, "prem1": prem1, "prem2": prem2}, a, c)

    def add_subst(self, prem: int, sigma: Dict[str, int]) -> int:
        if not sigma:
            return prem
        pl, pr = self.step_pairs[prem]
        nl, nr = self._subst_multi_checked((pl, pr), sigma, track_step_caps=True)
        pairs = [[k, sigma[k]] for k in sorted(sigma.keys())]
        return self._push_step(
            {"rule": "SUBST", "lhs": nl, "rhs": nr, "prem": prem, "subst": pairs},
            nl,
            nr,
        )

    def add_cong(self, prem: int, context_nid: int, hole: Optional[str] = None) -> int:
        h = self.hole_var if hole is None else hole
        pl, pr = self.step_pairs[prem]
        nl = self._subst_multi_checked((context_nid,), {h: pl}, track_step_caps=True)[0]
        nr = self._subst_multi_checked((context_nid,), {h: pr}, track_step_caps=True)[0]
        return self._push_step(
            {"rule": "CONG", "lhs": nl, "rhs": nr, "prem": prem, "context": context_nid, "hole": h},
            nl,
            nr,
        )

    def add_leaf(
        self,
        lhs_nid: int,
        rhs_nid: int,
        leaf_cert: Dict[str, Any],
        lhs_expr: Optional[str] = None,
        rhs_expr: Optional[str] = None,
    ) -> int:
        le = self.to_infix_node(lhs_nid) if lhs_expr is None else lhs_expr
        re_s = self.to_infix_node(rhs_nid) if rhs_expr is None else rhs_expr
        if len(le) > MAX_LEAF_EXPR_CHARS or len(re_s) > MAX_LEAF_EXPR_CHARS:
            raise ProofTreeEmitLimitError("leaf_expr_len_limit")
        # Account for interning LEAF expressions in the checker's TreeDag
        gl = parse_standalone(le, self.width)
        gr = parse_standalone(re_s, self.width)
        self.import_parsed_graph(gl)
        self.import_parsed_graph(gr)
        return self._push_step(
            {
                "rule": "LEAF",
                "lhs": lhs_nid,
                "rhs": rhs_nid,
                "lhs_expr": le,
                "rhs_expr": re_s,
                "leaf_cert": leaf_cert,
            },
            lhs_nid,
            rhs_nid,
        )

    def lift_unary(self, op: str, child_orig: int, child_cur: int, child_step: Optional[int]) -> Tuple[int, Optional[int]]:
        new_nid = self.unary(op, child_cur)
        if child_step is None or child_orig == child_cur:
            return new_nid, None
        orig_nid = self.unary(op, child_orig)
        if orig_nid == new_nid:
            return new_nid, None
        ctx = self.unary(op, self.var(self.hole_var))
        return new_nid, self.add_cong(child_step, ctx, self.hole_var)

    def lift_binary(
        self,
        op: str,
        l_orig: int,
        l_cur: int,
        l_step: Optional[int],
        r_orig: int,
        r_cur: int,
        r_step: Optional[int],
    ) -> Tuple[int, Optional[int]]:
        new_nid = self.binary(op, l_cur, r_cur)
        has_l = (l_step is not None) and (l_orig != l_cur)
        has_r = (r_step is not None) and (r_orig != r_cur)
        if not has_l and not has_r:
            return new_nid, None
        h_nid = self.var(self.hole_var)
        if has_l and not has_r:
            if l_step is None:
                return new_nid, None
            ctx = self.binary(op, h_nid, r_orig)
            return new_nid, self.add_cong(l_step, ctx, self.hole_var)
        if not has_l and has_r:
            if r_step is None:
                return new_nid, None
            ctx = self.binary(op, l_orig, h_nid)
            return new_nid, self.add_cong(r_step, ctx, self.hole_var)
        if l_step is None or r_step is None:
            return new_nid, None
        ctx1 = self.binary(op, h_nid, r_orig)
        s1 = self.add_cong(l_step, ctx1, self.hole_var)
        ctx2 = self.binary(op, l_cur, h_nid)
        s2 = self.add_cong(r_step, ctx2, self.hole_var)
        return new_nid, self.add_trans(s1, s2)

    def export_tree(self, root_step: int) -> Dict[str, Any]:
        return {
            "cert_type": "EQUATIONAL_PROOF_TREE",
            "version": 1,
            "width": self.width,
            "nodes": list(self.raw_nodes),
            "steps": list(self.steps),
            "root_step": root_step,
        }
