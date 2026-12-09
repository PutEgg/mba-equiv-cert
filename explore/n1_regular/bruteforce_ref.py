"""Completely independent brute-force exhaustive evaluator over (Z / 2^w Z)^t (Task N1-2).

Shares ZERO code with explore/n1_regular/linear_rep.py or src/.
Uses Python's built-in ast module to parse expressions and evaluates over all 2^(w * t)
tuples via NumPy uint64 grids.
"""

from __future__ import annotations

import ast
from typing import Dict, List, Optional, Tuple

import numpy as np

np.seterr(over="ignore", under="ignore")

_GRID_CACHE: Dict[Tuple[int, int], List[np.ndarray]] = {}


def _full_grid(w: int, t: int) -> List[np.ndarray]:
    key = (w, t)
    cached = _GRID_CACHE.get(key)
    if cached is not None:
        return cached
    size = 1 << w
    total = size ** t
    idx = np.arange(total, dtype=np.uint64)
    cols: List[np.ndarray] = []
    mask = np.uint64(size - 1)
    for k in range(t):
        cols.append((idx >> np.uint64(k * w)) & mask)
    _GRID_CACHE[key] = cols
    return cols


def _eval_ast_vec(node: ast.AST, env: Dict[str, np.ndarray], w: int, mask: np.uint64, n_pts: int) -> np.ndarray:
    if isinstance(node, ast.Expression):
        return _eval_ast_vec(node.body, env, w, mask, n_pts)
    if isinstance(node, ast.Constant):
        assert isinstance(node.value, int)
        return np.full(n_pts, np.uint64(node.value & int(mask)), dtype=np.uint64)
    if isinstance(node, ast.Name):
        return env[node.id]
    if isinstance(node, ast.UnaryOp):
        v = _eval_ast_vec(node.operand, env, w, mask, n_pts)
        if isinstance(node.op, ast.UAdd):
            return v
        if isinstance(node.op, ast.USub):
            return (np.uint64(0) - v) & mask
        if isinstance(node.op, ast.Invert):
            return (~v) & mask
        raise ValueError(f"Unsupported unary op {node.op}")
    if isinstance(node, ast.BinOp):
        l = _eval_ast_vec(node.left, env, w, mask, n_pts)
        if isinstance(node.op, ast.Pow):
            assert isinstance(node.right, ast.Constant) and isinstance(node.right.value, int)
            e = node.right.value
            res = np.ones(n_pts, dtype=np.uint64)
            base = l.copy()
            while e > 0:
                if e & 1:
                    res = (res * base) & mask
                e >>= 1
                if e > 0:
                    base = (base * base) & mask
            return res
        r = _eval_ast_vec(node.right, env, w, mask, n_pts)
        if isinstance(node.op, ast.Add):
            return (l + r) & mask
        if isinstance(node.op, ast.Sub):
            return (l - r) & mask
        if isinstance(node.op, ast.Mult):
            return (l * r) & mask
        if isinstance(node.op, ast.BitAnd):
            return l & r
        if isinstance(node.op, ast.BitOr):
            return l | r
        if isinstance(node.op, ast.BitXor):
            return l ^ r
        if isinstance(node.op, ast.LShift):
            return np.where(r >= np.uint64(w), np.uint64(0), (l << r) & mask)
        raise ValueError(f"Unsupported binop {node.op}")
    raise ValueError(f"Unsupported AST node {type(node)}")


def exhaustive_is_zero(expr: str, var_names: List[str], w: int) -> Tuple[bool, Optional[Dict[str, int]]]:
    """Exhaustively evaluate expr over ALL 2^(w * len(var_names)) inputs mod 2^w."""
    tree = ast.parse(expr, mode="eval")
    t = len(var_names)
    cols = _full_grid(w, t)
    env = {nm: cols[k] for k, nm in enumerate(var_names)}
    mask = np.uint64((1 << w) - 1)
    n_pts = 1 << (w * t)
    vals = _eval_ast_vec(tree, env, w, mask, n_pts)
    nz = np.flatnonzero(vals)
    if nz.size == 0:
        return True, None
    first = int(nz[0])
    cex = {nm: int(cols[k][first]) for k, nm in enumerate(var_names)}
    return False, cex
