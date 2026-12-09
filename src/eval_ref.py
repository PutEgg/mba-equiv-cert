"""Exact w-bit unsigned reference evaluator (scalar arbitrary-w and fast 64-bit NumPy batch)."""

from __future__ import annotations

from typing import Dict, List, Sequence

import numpy as np

from src.ir import ExprDAG


def eval_dag_scalar(dag: ExprDAG, env: Sequence[int], w: int = 64) -> int:
    """Evaluate ExprDAG under exact w-bit unsigned semantics (SMT-LIB2 bvshl/bvlshr/bvudiv/bvurem)."""
    mask = (1 << w) - 1
    vals: Dict[int, int] = {}
    for u in dag.reachable_nodes():
        nd = dag.nodes[u]
        op = nd.op
        if op == "VAR":
            vals[u] = int(env[nd.lhs]) & mask
        elif op == "CONST":
            vals[u] = nd.val & mask
        elif op == "NEG":
            vals[u] = (-vals[nd.lhs]) & mask
        elif op == "NOT":
            vals[u] = (~vals[nd.lhs]) & mask
        elif op == "ADD":
            vals[u] = (vals[nd.lhs] + vals[nd.rhs]) & mask
        elif op == "SUB":
            vals[u] = (vals[nd.lhs] - vals[nd.rhs]) & mask
        elif op == "MUL":
            vals[u] = (vals[nd.lhs] * vals[nd.rhs]) & mask
        elif op == "AND":
            vals[u] = vals[nd.lhs] & vals[nd.rhs]
        elif op == "OR":
            vals[u] = vals[nd.lhs] | vals[nd.rhs]
        elif op == "XOR":
            vals[u] = vals[nd.lhs] ^ vals[nd.rhs]
        elif op == "SHL":
            sh = vals[nd.rhs]
            vals[u] = 0 if sh >= w else ((vals[nd.lhs] << sh) & mask)
        elif op == "LSHR":
            sh = vals[nd.rhs]
            vals[u] = 0 if sh >= w else (vals[nd.lhs] >> sh)
        elif op == "ROTL":
            sh = vals[nd.rhs] % w
            a = vals[nd.lhs]
            vals[u] = (((a << sh) | (a >> (w - sh))) & mask) if sh else a
        elif op == "ROTR":
            sh = vals[nd.rhs] % w
            a = vals[nd.lhs]
            vals[u] = (((a >> sh) | (a << (w - sh))) & mask) if sh else a
        elif op == "UDIV":
            b = vals[nd.rhs]
            vals[u] = mask if b == 0 else (vals[nd.lhs] // b)
        elif op == "UREM":
            b = vals[nd.rhs]
            vals[u] = vals[nd.lhs] if b == 0 else (vals[nd.lhs] % b)
        else:
            raise ValueError(f"Unsupported op {op}")
    return vals[dag.root]


def eval_dag_batch64(dag: ExprDAG, X: np.ndarray) -> np.ndarray:
    """Vectorized 64-bit unsigned evaluation over X of shape (n_vars, N), dtype uint64."""
    assert X.dtype == np.uint64
    N = X.shape[1]
    M64 = (1 << 64) - 1
    vals: Dict[int, np.ndarray] = {}
    with np.errstate(over="ignore", under="ignore", divide="ignore", invalid="ignore"):
        for u in dag.reachable_nodes():
            nd = dag.nodes[u]
            op = nd.op
            if op == "VAR":
                vals[u] = X[nd.lhs]
            elif op == "CONST":
                vals[u] = np.full(N, nd.val & M64, dtype=np.uint64)
            elif op == "NEG":
                vals[u] = np.uint64(0) - vals[nd.lhs]
            elif op == "NOT":
                vals[u] = ~vals[nd.lhs]
            elif op == "ADD":
                vals[u] = vals[nd.lhs] + vals[nd.rhs]
            elif op == "SUB":
                vals[u] = vals[nd.lhs] - vals[nd.rhs]
            elif op == "MUL":
                vals[u] = vals[nd.lhs] * vals[nd.rhs]
            elif op == "AND":
                vals[u] = vals[nd.lhs] & vals[nd.rhs]
            elif op == "OR":
                vals[u] = vals[nd.lhs] | vals[nd.rhs]
            elif op == "XOR":
                vals[u] = vals[nd.lhs] ^ vals[nd.rhs]
            elif op == "SHL":
                a, b = vals[nd.lhs], vals[nd.rhs]
                sh = np.minimum(b, np.uint64(63))
                vals[u] = np.where(b >= np.uint64(64), np.uint64(0), a << sh)
            elif op == "LSHR":
                a, b = vals[nd.lhs], vals[nd.rhs]
                sh = np.minimum(b, np.uint64(63))
                vals[u] = np.where(b >= np.uint64(64), np.uint64(0), a >> sh)
            elif op == "ROTL":
                a, b = vals[nd.lhs], vals[nd.rhs] & np.uint64(63)
                inv = (np.uint64(64) - b) & np.uint64(63)
                vals[u] = np.where(b == np.uint64(0), a, (a << b) | (a >> inv))
            elif op == "ROTR":
                a, b = vals[nd.lhs], vals[nd.rhs] & np.uint64(63)
                inv = (np.uint64(64) - b) & np.uint64(63)
                vals[u] = np.where(b == np.uint64(0), a, (a >> b) | (a << inv))
            elif op == "UDIV":
                a, b = vals[nd.lhs], vals[nd.rhs]
                safe_b = np.where(b == np.uint64(0), np.uint64(1), b)
                vals[u] = np.where(b == np.uint64(0), np.uint64(M64), a // safe_b)
            elif op == "UREM":
                a, b = vals[nd.lhs], vals[nd.rhs]
                safe_b = np.where(b == np.uint64(0), np.uint64(1), b)
                vals[u] = np.where(b == np.uint64(0), a, a % safe_b)
            else:
                raise ValueError(f"Unsupported op {op}")
    return vals[dag.root]


def make_structured_and_random_probes64(
    n_vars: int, n_random: int = 100_000, seed: int = 20261201
) -> np.ndarray:
    """Build S1(c) probe suite: structured edge vectors + n_random uniform uint64 vectors."""
    M64 = (1 << 64) - 1
    special_vals = [
        0,
        1,
        2,
        3,
        M64,
        M64 - 1,
        1 << 63,
        (1 << 63) - 1,
        0x5555555555555555,
        0xAAAAAAAAAAAAAAAA,
        0x0F0F0F0F0F0F0F0F,
        0xF0F0F0F0F0F0F0F0,
        0x00FF00FF00FF00FF,
        0x0000FFFF0000FFFF,
        0x00000000FFFFFFFF,
        0xFFFFFFFF00000000,
    ]
    # Add all 64 single-bit values and carry-boundary values (2^k - 1)
    for k in range(64):
        special_vals.append(1 << k)
        special_vals.append((1 << k) - 1)
    special_vals = sorted(set(v & M64 for v in special_vals))

    cols: List[List[int]] = []
    # Uniform all-same across vars
    for v in special_vals:
        cols.append([v] * max(n_vars, 1))
    # One-hot single variable active with key boundaries
    key_b = [0, 1, M64, 1 << 63, (1 << 63) - 1, 0x5555555555555555, 0xAAAAAAAAAAAAAAAA]
    for vi in range(max(n_vars, 1)):
        for v in key_b:
            row = [0] * max(n_vars, 1)
            row[vi] = v
            cols.append(row)
            row1 = [M64] * max(n_vars, 1)
            row1[vi] = v
            cols.append(row1)
    # Pairwise carry boundary interactions (x_i = v1, x_j = v2)
    carry_pairs = [(1, M64), (M64, M64), (1 << 63, 1 << 63), ((1 << 63) - 1, 1), (0x5555555555555555, 0xAAAAAAAAAAAAAAAA)]
    if n_vars >= 2:
        for i in range(min(n_vars, 6)):
            for j in range(i + 1, min(n_vars, 6)):
                for va, vb in carry_pairs:
                    row = [0] * n_vars
                    row[i], row[j] = va, vb
                    cols.append(row)

    struct_arr = np.array(cols, dtype=np.uint64).T  # shape (max(n_vars, 1), n_struct)
    rng = np.random.default_rng(seed)
    rand_arr = rng.integers(0, 1 << 64, size=(max(n_vars, 1), n_random), dtype=np.uint64)
    return np.concatenate([struct_arr, rand_arr], axis=1)


_EXHAUSTIVE_GRID_CACHE: Dict[tuple[int, int], np.ndarray] = {}


def eval_dag_batch_w(dag: ExprDAG, X: np.ndarray, w: int) -> np.ndarray:
    """Vectorized exact w-bit unsigned evaluation (1 <= w <= 64) using uint64 arrays."""
    assert 1 <= w <= 64 and X.dtype == np.uint64
    if w == 64:
        return eval_dag_batch64(dag, X)
    N = X.shape[1]
    mask = np.uint64((1 << w) - 1)
    w_u64 = np.uint64(w)
    vals: Dict[int, np.ndarray] = {}
    with np.errstate(over="ignore", under="ignore", divide="ignore", invalid="ignore"):
        for u in dag.reachable_nodes():
            nd = dag.nodes[u]
            op = nd.op
            if op == "VAR":
                vals[u] = X[nd.lhs] & mask
            elif op == "CONST":
                vals[u] = np.full(N, nd.val & ((1 << w) - 1), dtype=np.uint64)
            elif op == "NEG":
                vals[u] = (np.uint64(0) - vals[nd.lhs]) & mask
            elif op == "NOT":
                vals[u] = (~vals[nd.lhs]) & mask
            elif op == "ADD":
                vals[u] = (vals[nd.lhs] + vals[nd.rhs]) & mask
            elif op == "SUB":
                vals[u] = (vals[nd.lhs] - vals[nd.rhs]) & mask
            elif op == "MUL":
                vals[u] = (vals[nd.lhs] * vals[nd.rhs]) & mask
            elif op == "AND":
                vals[u] = vals[nd.lhs] & vals[nd.rhs]
            elif op == "OR":
                vals[u] = vals[nd.lhs] | vals[nd.rhs]
            elif op == "XOR":
                vals[u] = vals[nd.lhs] ^ vals[nd.rhs]
            elif op == "SHL":
                a, b = vals[nd.lhs], vals[nd.rhs]
                sh = np.minimum(b, np.uint64(w - 1))
                vals[u] = np.where(b >= w_u64, np.uint64(0), (a << sh) & mask)
            elif op == "LSHR":
                a, b = vals[nd.lhs], vals[nd.rhs]
                sh = np.minimum(b, np.uint64(w - 1))
                vals[u] = np.where(b >= w_u64, np.uint64(0), a >> sh)
            elif op == "ROTL":
                a, b = vals[nd.lhs], vals[nd.rhs] % w_u64
                inv = (w_u64 - b) % w_u64
                vals[u] = np.where(b == np.uint64(0), a, ((a << b) | (a >> inv)) & mask)
            elif op == "ROTR":
                a, b = vals[nd.lhs], vals[nd.rhs] % w_u64
                inv = (w_u64 - b) % w_u64
                vals[u] = np.where(b == np.uint64(0), a, ((a >> b) | (a << inv)) & mask)
            elif op == "UDIV":
                a, b = vals[nd.lhs], vals[nd.rhs]
                safe_b = np.where(b == np.uint64(0), np.uint64(1), b)
                vals[u] = np.where(b == np.uint64(0), mask, a // safe_b)
            elif op == "UREM":
                a, b = vals[nd.lhs], vals[nd.rhs]
                safe_b = np.where(b == np.uint64(0), np.uint64(1), b)
                vals[u] = np.where(b == np.uint64(0), a, a % safe_b)
            else:
                raise ValueError(f"Unsupported op {op}")
    return vals[dag.root]


def _get_exhaustive_grid(w: int, t: int) -> np.ndarray:
    key = (w, t)
    grid = _EXHAUSTIVE_GRID_CACHE.get(key)
    if grid is not None:
        return grid
    dom = 1 << w
    total = dom ** t
    idx = np.arange(total, dtype=np.uint64)
    grid = np.empty((t, total), dtype=np.uint64)
    for k in range(t):
        grid[k] = (idx // np.uint64(dom ** k)) % np.uint64(dom)
    _EXHAUSTIVE_GRID_CACHE[key] = grid
    return grid


def exhaustive_check_small_width(d1: ExprDAG, d2: ExprDAG, w: int) -> tuple[bool, list[int] | None]:
    """Exhaustively check d1 == d2 over all (2^w)^t inputs (vectorized exact uint64 for w <= 5, t <= 3)."""
    t = max(d1.n_vars, d2.n_vars)
    if t == 0:
        v1 = eval_dag_scalar(d1, [], w)
        v2 = eval_dag_scalar(d2, [], w)
        return (v1 == v2), (None if v1 == v2 else [])
    X = _get_exhaustive_grid(w, t)
    y1 = eval_dag_batch_w(d1, X, w)
    y2 = eval_dag_batch_w(d2, X, w)
    diff = np.flatnonzero(y1 != y2)
    if diff.size == 0:
        return True, None
    first = int(diff[0])
    env = [int(X[k, first]) for k in range(t)]
    assert eval_dag_scalar(d1, env, w) != eval_dag_scalar(d2, env, w)
    return False, env
