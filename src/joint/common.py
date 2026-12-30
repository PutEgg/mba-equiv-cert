"""Shared utilities for the J1 joint certified verifier (width-parametric, zero SMT)."""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Any, Dict, List, Optional, Sequence, Tuple

import numpy as np

from src.eval_ref import eval_dag_batch_w, eval_dag_scalar
from src.ir import BINARY_OPS, UNARY_OPS, ExprDAG

S_TAG_OPS = frozenset({"LSHR", "ROTL", "ROTR", "UDIV", "UREM"})


@dataclass
class JointResult:
    verdict: str  # "PROVED_EQUAL", "REFUTED", "UNKNOWN"
    reason: Optional[str]
    stage: str  # e.g. "A6", "RULE1_SYNTACTIC", "RULE1_ATOM_SIMP", "RULE2_FF", "N1", "N1D_A6", "A4X", "PARSE_ERROR", "NONE"
    cert_type: Optional[str] = None
    cert_path: Optional[str] = None
    cert_obj: Optional[Dict[str, Any]] = None
    counterexample: Optional[Dict[str, int]] = None
    elapsed_ms: float = 0.0
    route: str = ""  # "IN", "OUT_MUL_OUTSIDE", "OUT_MUL_INSIDE", "S_ONLY_A4X", "OUT_OTHER"
    tags: List[str] = field(default_factory=list)


def eval_const_z(dag: ExprDAG, u: int) -> Optional[int]:
    """Evaluate a pure-constant DAG node over exact integers Z (before mod 2^w masking).

    Returns None if the subtree contains any VAR or non-ring op whose exact Z value is ambiguous.
    Crucial for DIRECTIVE_04 §3.3: detecting negative constant shift amounts BEFORE unsigned masking.
    """
    memo: Dict[int, Optional[int]] = {}
    # Iterative post-order traversal
    stack: List[Tuple[int, bool]] = [(u, False)]
    while stack:
        cur, done = stack.pop()
        if cur in memo:
            continue
        nd = dag.nodes[cur]
        op = nd.op
        if op == "CONST":
            memo[cur] = nd.val
        elif op == "VAR":
            memo[cur] = None
        elif op in UNARY_OPS:
            if not done:
                stack.append((cur, True))
                stack.append((nd.lhs, False))
            else:
                v = memo[nd.lhs]
                if v is None:
                    memo[cur] = None
                elif op == "NEG":
                    memo[cur] = -v
                elif op == "NOT":
                    memo[cur] = ~v
                else:
                    memo[cur] = None
        elif op in ("ADD", "SUB", "MUL", "AND", "OR", "XOR", "SHL"):
            if not done:
                stack.append((cur, True))
                stack.append((nd.rhs, False))
                stack.append((nd.lhs, False))
            else:
                a = memo[nd.lhs]
                b = memo[nd.rhs]
                if a is None or b is None:
                    memo[cur] = None
                elif op == "ADD":
                    memo[cur] = a + b
                elif op == "SUB":
                    memo[cur] = a - b
                elif op == "MUL":
                    memo[cur] = a * b
                elif op == "AND":
                    memo[cur] = a & b
                elif op == "OR":
                    memo[cur] = a | b
                elif op == "XOR":
                    memo[cur] = a ^ b
                elif op == "SHL":
                    if b < 0 or b > 1024:
                        memo[cur] = None
                    else:
                        memo[cur] = a << b
        else:
            memo[cur] = None
    return memo[u]


def has_negative_const_shift(dag: ExprDAG) -> bool:
    """Return True if any reachable SHL node has a pure-constant shift amount that evaluates < 0 over Z."""
    c_flags = dag.is_const_flags()
    for u in dag.reachable_nodes():
        nd = dag.nodes[u]
        if nd.op == "SHL" and c_flags[nd.rhs]:
            sv = eval_const_z(dag, nd.rhs)
            if sv is None or sv < 0:
                return True
    return False


def analyze_mul_structure(dag: ExprDAG) -> Tuple[bool, bool, int]:
    """Return (has_nonconst_mul, has_mul_inside_bitwise, max_outer_degree) on ExprDAG."""
    c_flags = dag.is_const_flags()
    reach = dag.reachable_nodes()
    has_mul = [False] * len(dag.nodes)
    deg = [0] * len(dag.nodes)
    mul_inside_bw = False

    for u in reach:
        nd = dag.nodes[u]
        op = nd.op
        if c_flags[u]:
            has_mul[u] = False
            deg[u] = 0
            continue
        if op == "VAR":
            has_mul[u] = False
            deg[u] = 1
        elif op in UNARY_OPS:
            has_mul[u] = has_mul[nd.lhs]
            deg[u] = deg[nd.lhs]
        elif op == "MUL":
            is_nc = (not c_flags[nd.lhs]) and (not c_flags[nd.rhs])
            has_mul[u] = is_nc or has_mul[nd.lhs] or has_mul[nd.rhs]
            deg[u] = deg[nd.lhs] + deg[nd.rhs]
        elif op in ("ADD", "SUB"):
            has_mul[u] = has_mul[nd.lhs] or has_mul[nd.rhs]
            deg[u] = max(deg[nd.lhs], deg[nd.rhs])
        elif op == "SHL":
            has_mul[u] = has_mul[nd.lhs] or has_mul[nd.rhs]
            deg[u] = deg[nd.lhs] if c_flags[nd.rhs] else 1
        elif op in ("AND", "OR", "XOR"):
            if has_mul[nd.lhs] or has_mul[nd.rhs]:
                mul_inside_bw = True
            has_mul[u] = has_mul[nd.lhs] or has_mul[nd.rhs]
            deg[u] = 1
        else:
            has_mul[u] = has_mul[nd.lhs] or has_mul[nd.rhs]
            deg[u] = 1

    return has_mul[dag.root], mul_inside_bw, deg[dag.root]


def is_pure_poly_dag(dag: ExprDAG) -> bool:
    """True iff reachable DAG uses only pure polynomial ops (+, -, *, unary -, ~, const non-neg <<).

    Note: ~u is lowered directly as -u - 1 in Rule 2 (DIRECTIVE_04 §3.3).
    Binary &, |, ^ and S-tag ops return False.
    """
    c_flags = dag.is_const_flags()
    for u in dag.reachable_nodes():
        nd = dag.nodes[u]
        op = nd.op
        if op in ("VAR", "CONST", "NEG", "NOT", "ADD", "SUB", "MUL"):
            continue
        if op == "SHL":
            if not c_flags[nd.rhs]:
                return False
            sv = eval_const_z(dag, nd.rhs)
            if sv is None or sv < 0:
                return False
            continue
        return False
    return True


def confirm_counterexample(
    d1: ExprDAG, d2: ExprDAG, names: Sequence[str], cex: Dict[str, int], w: int
) -> Optional[Dict[str, int]]:
    """Verify counterexample dict strictly via reference evaluator eval_dag_scalar at width w."""
    mask = (1 << w) - 1
    clean = {nm: (int(cex.get(nm, 0)) & mask) for nm in names}
    env = [clean[nm] for nm in names]
    if eval_dag_scalar(d1, env, w) != eval_dag_scalar(d2, env, w):
        return clean
    return None


_PROBE_CACHE_W: Dict[Tuple[int, int, int], np.ndarray] = {}


def make_probes_w(n_vars: int, w: int, max_total: int = 10_000, seed: int = 20261202) -> np.ndarray:
    """Build <= max_total structured + random uint64 probes masked to width w (1 <= w <= 64)."""
    assert 1 <= w <= 64
    nv = max(n_vars, 1)
    key = (nv, w, max_total)
    cached = _PROBE_CACHE_W.get(key)
    if cached is not None:
        return cached

    mask = (1 << w) - 1
    specials = [0, 1, 2, 3, mask, (mask - 1) & mask, 1 << (w - 1), ((1 << (w - 1)) - 1) & mask]
    # Alternating bit patterns masked to w
    for pat in (0x5555555555555555, 0xAAAAAAAAAAAAAAAA, 0x0F0F0F0F0F0F0F0F, 0xF0F0F0F0F0F0F0F0):
        specials.append(pat & mask)
    for k in range(w):
        specials.append((1 << k) & mask)
        specials.append(((1 << k) - 1) & mask)
    specials = sorted(set(specials))

    cols: List[List[int]] = []
    # Small integer grid points (catches low-degree falling-factorial nonzeros immediately!)
    small_vals = sorted({v & mask for v in range(min(8, 1 << w))})
    for v in specials:
        cols.append([v] * nv)
    if nv <= 3:
        # Small Cartesian grid [0..min(5, 2^w-1)]^nv
        gmax = min(6 if nv <= 2 else 4, 1 << w)
        if nv == 1:
            for a in range(gmax):
                cols.append([a])
        elif nv == 2:
            for a in range(gmax):
                for b in range(gmax):
                    cols.append([a, b])
        else:
            for a in range(gmax):
                for b in range(gmax):
                    for c in range(gmax):
                        cols.append([a, b, c])
    # One-hot structured boundaries
    key_b = [0, 1, 2, mask, 1 << (w - 1), ((1 << (w - 1)) - 1) & mask]
    key_b = sorted(set(key_b))
    for vi in range(nv):
        for v in key_b:
            row0 = [0] * nv
            row0[vi] = v
            cols.append(row0)
            row1 = [mask] * nv
            row1[vi] = v
            cols.append(row1)
    # Pairwise carry boundaries
    if nv >= 2:
        pairs = [(1, mask), (mask, mask), (1 << (w - 1), 1 << (w - 1)), (((1 << (w - 1)) - 1) & mask, 1)]
        for i in range(min(nv, 6)):
            for j in range(i + 1, min(nv, 6)):
                for va, vb in pairs:
                    row = [0] * nv
                    row[i], row[j] = va, vb
                    cols.append(row)

    if len(cols) > max_total:
        cols = cols[:max_total]
    struct_arr = np.array(cols, dtype=np.uint64).T  # shape (nv, n_struct)
    n_rem = max(0, max_total - struct_arr.shape[1])
    if n_rem > 0:
        rng = np.random.default_rng(seed + 31 * nv + 7 * w)
        if w == 64:
            rand_arr = rng.integers(0, 1 << 64, size=(nv, n_rem), dtype=np.uint64)
        else:
            rand_arr = rng.integers(0, 1 << w, size=(nv, n_rem), dtype=np.uint64)
        arr = np.concatenate([struct_arr, rand_arr], axis=1)
    else:
        arr = struct_arr

    _PROBE_CACHE_W[key] = arr
    return arr


def find_counterexample_probes(
    d1: ExprDAG,
    d2: ExprDAG,
    names: Sequence[str],
    w: int = 64,
    max_probes: int = 10_000,
    seed: int = 20261202,
) -> Optional[Dict[str, int]]:
    """Search up to `max_probes` structured + random inputs at width w and confirm via eval_dag_scalar."""
    if not names:
        if eval_dag_scalar(d1, [], w) != eval_dag_scalar(d2, [], w):
            return {}
        return None
    if w > 64:
        import random as _py_random

        mask = (1 << w) - 1
        msb = 1 << (w - 1)
        corners = [0, 1, 2 & mask, mask, (mask - 1) & mask, msb, (msb - 1) & mask]
        nv = len(names)
        envs: List[List[int]] = [[c] * nv for c in corners]
        for j in range(nv):
            for c in (1, msb, mask):
                row = [0] * nv
                row[j] = c
                envs.append(row)
        rng_hi = _py_random.Random(seed + 31 * nv + 7 * w)
        n_rand = max(0, min(max_probes, 1024) - len(envs))
        for _ in range(n_rand):
            envs.append([rng_hi.randrange(1 << w) for _ in range(nv)])
        for env in envs[:max_probes]:
            if eval_dag_scalar(d1, env, w) != eval_dag_scalar(d2, env, w):
                cand = {nm: env[k] for k, nm in enumerate(names)}
                return confirm_counterexample(d1, d2, names, cand, w)
        return None
    X = make_probes_w(len(names), w, max_total=max_probes, seed=seed)
    y1 = eval_dag_batch_w(d1, X, w)
    y2 = eval_dag_batch_w(d2, X, w)
    diff = np.flatnonzero(y1 != y2)
    if diff.size == 0:
        return None
    idx = int(diff[0])
    cand = {nm: int(X[k, idx]) for k, nm in enumerate(names)}
    return confirm_counterexample(d1, d2, names, cand, w)
