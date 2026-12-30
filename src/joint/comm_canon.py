"""External DAG Commutativity Canonicalizer for `EQUATIONAL_PROOF_TREE` (`DIRECTIVE_08A2` §2).

Design & Soundness Invariants:
  1. Preserves `ProofTreeBuilder._alloc_node` and `binary` literal interning `(op, lhs, rhs)`
     100% untouched so node identity remains bit-for-bit isomorphic with the standalone TCB
     checkers (`tools/verify_cert_standalone.py` and `tools/verify_cert_standalone.mjs`).
  2. Works over ALL FIVE commutative 11-operator bitvector operations (`ADD`, `MUL`, `AND`,
     `OR`, `XOR`) via a purely general height-stratified structural total order that is 100%
     invariant to arbitrary left/right operand permutations anywhere in the DAG (zero dataset
     or subexpression-pattern special cases).
  3. Emits bottom-up DAG-memoized local `lift_unary` / `lift_binary` (`CONG`) + `SUBST` steps
     reusing at most 5 shared `LEAF` commutativity axioms per proof tree (`A6` for `+ & | ^`,
     `RULE2_FALLING_FACTORIAL` for `*`), avoiding quadratic top-level `CONG` node blowup.
  4. Enforces `MAX_COMM_CANON_STEPS` and wall-clock sub-budget `COMM_CANON_MAX_S`, raising
     `CommCanonLimitError` so the caller cleanly falls back to the uncanonicalized `v2-frozen`
     path whenever limits are approached.
"""

from __future__ import annotations

from collections import defaultdict
import time
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

from src.ir import BINARY_OPS, UNARY_OPS, ExprDAG
from src.joint.a6_cert import prove_a6_certified
from src.joint.proof_tree import ProofTreeBuilder
from src.joint.rule2 import prove_rule2_certified
from src.parser import parse_pair
from tools.verify_cert_standalone import ALLOWED_TREE_BINARY_OPS, ALLOWED_TREE_UNARY_OPS

COMM_TREE_OPS = frozenset({"ADD", "MUL", "AND", "OR", "XOR"})
_OP_SYM = {"ADD": "+", "MUL": "*", "AND": "&", "OR": "|", "XOR": "^"}

MAX_COMM_CANON_STEPS = 15_000
COMM_CANON_MAX_S = 1.5
COMM_CANON_MAX_FRAC = 0.25

# Per-process cache of verified 2-variable commutativity leaf certificates keyed by (width, op, u_name, v_name)
_AXIOM_CERT_CACHE: Dict[Tuple[int, str, str, str], Dict[str, Any]] = {}


class CommCanonLimitError(Exception):
    """Raised when commutativity canonicalization hits its step cap or wall-clock budget."""


def _get_comm_axiom_cert(width: int, op: str, u_name: str, v_name: str, deadline: float) -> Dict[str, Any]:
    key = (width, op, u_name, v_name)
    cached = _AXIOM_CERT_CACHE.get(key)
    if cached is not None:
        return cached
    rem = deadline - time.perf_counter()
    if rem <= 0:
        raise CommCanonLimitError("comm_canon_timeout")
    sym = _OP_SYM[op]
    e1 = f"({u_name} {sym} {v_name})"
    e2 = f"({v_name} {sym} {u_name})"
    d1, d2, _ = parse_pair(e1, e2)
    if op == "MUL":
        r2 = prove_rule2_certified(d1, d2, w=width, timeout_s=max(0.05, rem), emit_cert=True)
        if r2.verdict != "PROVED_EQUAL" or r2.cert_obj is None:
            raise CommCanonLimitError(f"comm_axiom_mul_failed:{r2.reason}")
        cert_obj = r2.cert_obj
    else:
        ra6 = prove_a6_certified(d1, d2, w=width, timeout_s=max(0.05, rem), emit_cert=True)
        if ra6.verdict != "PROVED_EQUAL" or ra6.cert_obj is None:
            raise CommCanonLimitError(f"comm_axiom_{op}_failed:{ra6.reason}")
        cert_obj = ra6.cert_obj
    _AXIOM_CERT_CACHE[key] = cert_obj
    return cert_obj


class CommCanonContext:
    """Shared commutativity axiom and swap-step state bound to a single `ProofTreeBuilder`."""

    def __init__(self, ptb: ProofTreeBuilder) -> None:
        self.ptb = ptb
        self.width = ptb.width
        self._cu_name: Optional[str] = None
        self._cv_name: Optional[str] = None
        self._cu_nid: int = -1
        self._cv_nid: int = -1
        self._axiom_steps: Dict[str, int] = {}
        self._swap_step_cache: Dict[Tuple[str, int, int], int] = {}
        self.total_swaps: int = 0
        self.total_steps_added: int = 0

    def _ensure_vars(self) -> Tuple[str, str, int, int]:
        if self._cu_name is None or self._cv_name is None:
            self._cu_name = self.ptb.fresh_var("__j3d_cu")
            self._cv_name = self.ptb.fresh_var("__j3d_cv")
            self._cu_nid = self.ptb.var(self._cu_name)
            self._cv_nid = self.ptb.var(self._cv_name)
        return self._cu_name, self._cv_name, self._cu_nid, self._cv_nid

    def get_swap_step(self, op: str, lhs_nid: int, rhs_nid: int, deadline: float) -> int:
        """Return a step proving `op(lhs_nid, rhs_nid) == op(rhs_nid, lhs_nid)`."""
        key = (op, lhs_nid, rhs_nid)
        cached = self._swap_step_cache.get(key)
        if cached is not None:
            return cached
        cu_name, cv_name, cu_nid, cv_nid = self._ensure_vars()
        ax_step = self._axiom_steps.get(op)
        if ax_step is None:
            cert_obj = _get_comm_axiom_cert(self.width, op, cu_name, cv_name, deadline)
            ax_lhs = self.ptb.binary(op, cu_nid, cv_nid)
            ax_rhs = self.ptb.binary(op, cv_nid, cu_nid)
            ax_step = self.ptb.add_leaf(ax_lhs, ax_rhs, cert_obj)
            self._axiom_steps[op] = ax_step
        sw_step = self.ptb.add_subst(ax_step, {cu_name: lhs_nid, cv_name: rhs_nid})
        self._swap_step_cache[key] = sw_step
        return sw_step


def ptb_nid_to_expr_dag(ptb: ProofTreeBuilder, root_nid: int, var_names: Sequence[str]) -> ExprDAG:
    """Convert a `ProofTreeBuilder` sub-DAG rooted at `root_nid` into an `ExprDAG` over `var_names`."""
    dag = ExprDAG(list(var_names))
    memo: Dict[int, int] = {}
    stk: List[Tuple[int, bool]] = [(root_nid, False)]
    while stk:
        cur, done = stk.pop()
        if cur in memo:
            continue
        tup = ptb._node_tuples[cur]
        op = tup[0]
        if op == "VAR":
            memo[cur] = dag.var(tup[1])
        elif op == "CONST":
            memo[cur] = dag.const(tup[1])
        elif op in UNARY_OPS:
            if not done:
                stk.append((cur, True))
                stk.append((tup[1], False))
            else:
                memo[cur] = dag.unary(op, memo[tup[1]])
        elif op in BINARY_OPS:
            if not done:
                stk.append((cur, True))
                stk.append((tup[2], False))
                stk.append((tup[1], False))
            else:
                memo[cur] = dag.binary(op, memo[tup[1]], memo[tup[2]])
        else:
            raise ValueError(f"Unsupported PTB node op for ExprDAG conversion: {op}")
    dag.root = memo[root_nid]
    return dag


def _reachable_postorder_multi(ptb: ProofTreeBuilder, roots: Sequence[int]) -> List[int]:
    vis: Set[int] = set()
    done_set: Set[int] = set()
    order: List[int] = []
    for r in roots:
        if r in done_set:
            continue
        stk: List[Tuple[int, bool]] = [(r, False)]
        while stk:
            cur, done = stk.pop()
            if done:
                if cur not in done_set:
                    done_set.add(cur)
                    order.append(cur)
                continue
            if cur in vis:
                continue
            vis.add(cur)
            tup = ptb._node_tuples[cur]
            op = tup[0]
            if op in ("VAR", "CONST"):
                done_set.add(cur)
                order.append(cur)
            elif op in ALLOWED_TREE_UNARY_OPS:
                stk.append((cur, True))
                if tup[1] not in vis:
                    stk.append((tup[1], False))
            elif op in ALLOWED_TREE_BINARY_OPS:
                stk.append((cur, True))
                if tup[2] not in vis:
                    stk.append((tup[2], False))
                if tup[1] not in vis:
                    stk.append((tup[1], False))
            else:
                raise ValueError(f"Unsupported PTB op {op}")
    return order


def canonicalize_ptb_roots(
    ctx: CommCanonContext,
    roots: Sequence[int],
    deadline: float,
    step_cap: int = MAX_COMM_CANON_STEPS,
) -> Tuple[List[int], List[Optional[int]], int]:
    """Canonicalize commutative operand order across `roots` in `ctx.ptb`.

    Returns `(canon_roots, steps_orig_to_canon, swaps_performed)`.
    """
    if not roots:
        return [], [], 0
    ptb = ctx.ptb
    topo = _reachable_postorder_multi(ptb, roots)

    # 1. Height-stratified total ordering over commutative equivalence classes
    height: Dict[int, int] = {}
    by_height: Dict[int, List[int]] = defaultdict(list)
    max_h = 0
    for u in topo:
        tup = ptb._node_tuples[u]
        op = tup[0]
        if op in ("VAR", "CONST"):
            hu = 0
        elif op in ALLOWED_TREE_UNARY_OPS:
            hu = 1 + height[tup[1]]
        else:
            hl = height[tup[1]]
            hr = height[tup[2]]
            hu = 1 + (hl if hl >= hr else hr)
        height[u] = hu
        by_height[hu].append(u)
        if hu > max_h:
            max_h = hu

    node_rank: Dict[int, int] = {}
    next_rank = 0
    for h in range(max_h + 1):
        if time.perf_counter() > deadline:
            raise CommCanonLimitError("comm_canon_timeout")
        layer = by_height[h]
        if h == 0:
            u_keys0: List[Tuple[int, Any]] = []
            for u in layer:
                tup = ptb._node_tuples[u]
                k0 = (0, tup[1]) if tup[0] == "CONST" else (1, tup[1])
                u_keys0.append(k0)
            uniq0 = sorted(set(u_keys0))
            k2r0 = {k: next_rank + i for i, k in enumerate(uniq0)}
            next_rank += len(uniq0)
            for u, k0 in zip(layer, u_keys0):
                node_rank[u] = k2r0[k0]
        else:
            u_keys: List[Tuple[int, str, int, int]] = []
            for u in layer:
                tup = ptb._node_tuples[u]
                op = tup[0]
                if op in ALLOWED_TREE_UNARY_OPS:
                    kh = (2, op, node_rank[tup[1]], -1)
                else:
                    rl = node_rank[tup[1]]
                    rr = node_rank[tup[2]]
                    if op in COMM_TREE_OPS and rl > rr:
                        kh = (3, op, rr, rl)
                    else:
                        kh = (3, op, rl, rr)
                u_keys.append(kh)
            uniq = sorted(set(u_keys))
            k2r = {k: next_rank + i for i, k in enumerate(uniq)}
            next_rank += len(uniq)
            for u, kh in zip(layer, u_keys):
                node_rank[u] = k2r[kh]

    # Fast exit if every reachable commutative node already has `rank[lhs] <= rank[rhs]`
    needs_any_swap = False
    for u in topo:
        tup = ptb._node_tuples[u]
        if tup[0] in COMM_TREE_OPS and node_rank[tup[1]] > node_rank[tup[2]]:
            needs_any_swap = True
            break
    if not needs_any_swap:
        return list(roots), [None] * len(roots), 0

    # 2. Bottom-up DAG-memoized local lifting + commutativity swaps
    steps_before = len(ptb.steps)
    memo: Dict[int, Tuple[int, Optional[int]]] = {}
    can_rank: Dict[int, int] = {}
    swaps_here = 0

    for u in topo:
        if time.perf_counter() > deadline:
            raise CommCanonLimitError("comm_canon_timeout")
        if len(ptb.steps) > step_cap:
            raise CommCanonLimitError(f"comm_canon_step_cap_{step_cap}")

        tup = ptb._node_tuples[u]
        op = tup[0]
        rk_u = node_rank[u]
        if op in ("VAR", "CONST"):
            memo[u] = (u, None)
            can_rank[u] = rk_u
        elif op in ALLOWED_TREE_UNARY_OPS:
            c = tup[1]
            c_can, c_step = memo[c]
            u_can, u_step = ptb.lift_unary(op, c, c_can, c_step)
            memo[u] = (u_can, u_step)
            can_rank[u_can] = rk_u
        else:
            l, r = tup[1], tup[2]
            l_can, l_step = memo[l]
            r_can, r_step = memo[r]
            mid_nid, step_lift = ptb.lift_binary(op, l, l_can, l_step, r, r_can, r_step)
            if op in COMM_TREE_OPS and can_rank[l_can] > can_rank[r_can]:
                sw_step = ctx.get_swap_step(op, l_can, r_can, deadline)
                u_can = ptb.binary(op, r_can, l_can)
                u_step = ptb.add_trans(step_lift, sw_step)
                swaps_here += 1
            else:
                u_can = mid_nid
                u_step = step_lift
            memo[u] = (u_can, u_step)
            can_rank[u_can] = rk_u
            if len(ptb.steps) > step_cap:
                raise CommCanonLimitError(f"comm_canon_step_cap_{step_cap}")

    steps_added = len(ptb.steps) - steps_before
    ctx.total_swaps += swaps_here
    ctx.total_steps_added += steps_added
    out_roots = [memo[r][0] for r in roots]
    out_steps = [memo[r][1] for r in roots]
    return out_roots, out_steps, swaps_here
