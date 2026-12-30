#!/usr/bin/env python3
"""Zero-Local-Import Reference Expression Evaluator (DIRECTIVE_08A §5 Control 4).

Soundness & Independence Contract:
  - Imports ONLY Python standard library (`random`, `re`, `typing`) and `numpy` — ZERO imports
    from `src/`, `tools/`, `scripts/`, or `explore/`.
  - Uses a completely non-recursive iterative Shunting-Yard parser + topological flat-array
    evaluator so deeply nested expressions (e.g. >1,000 nested parentheses that exceed CPython
    `ast.parse`'s `MAXSTACK=200` tokenizer limit) parse and evaluate cleanly in linear time.
  - Evaluates `(obf, out)` at arbitrary bitwidth `w >= 1` across `>= 1,000` pseudo-random
    `w`-bit input vectors (seeded deterministically) plus structured corner assignments.
"""

from __future__ import annotations

import random
import re
from typing import Any, Dict, List, Optional, Sequence, Tuple

import numpy as np

_TOKEN_RE = re.compile(
    r"""
    \s*(?:
        (?P<HEX>0[xX][0-9a-fA-F_]+)
      | (?P<BIN>0[bB][01_]+)
      | (?P<OCT>0[oO][0-7_]+)
      | (?P<DEC>[0-9][0-9_]*)
      | (?P<OP>\*\*|<<|>>|//|[+\-*/%&|^~(),])
      | (?P<ID>[A-Za-z_][A-Za-z0-9_]*)
    )
    """,
    re.VERBOSE,
)

_CALL_FUNCS = {"rotl", "rotr", "udiv", "urem"}

# Binary operator table: op -> (precedence, right_associative)
_BIN_OPS: Dict[str, Tuple[int, bool]] = {
    "|": (1, False),
    "^": (2, False),
    "&": (3, False),
    "<<": (4, False),
    ">>": (4, False),
    "+": (5, False),
    "-": (5, False),
    "*": (6, False),
    "//": (6, False),
    "/": (6, False),
    "%": (6, False),
    "**": (8, True),
}
_UNARY_PREC = 7  # Prefix unary +, -, ~ bind tighter than * (6) and looser than ** (8)


def _parse_flat_nodes(expr: str) -> Tuple[List[Tuple[Any, ...]], List[str]]:
    """Iteratively parse `expr` into a topological flat node array `(nodes, sorted_vars)`."""
    pos = 0
    n_chars = len(expr)
    tokens: List[Tuple[str, Any]] = []
    while pos < n_chars:
        if expr[pos].isspace():
            pos += 1
            continue
        m = _TOKEN_RE.match(expr, pos)
        if m is None:
            raise ValueError(f"Unexpected character at offset {pos} in expression: {expr[pos:pos+24]!r}")
        pos = m.end()
        if m.lastgroup == "HEX":
            tokens.append(("INT", int(m.group("HEX").replace("_", ""), 16)))
        elif m.lastgroup == "BIN":
            tokens.append(("INT", int(m.group("BIN").replace("_", ""), 2)))
        elif m.lastgroup == "OCT":
            tokens.append(("INT", int(m.group("OCT").replace("_", ""), 8)))
        elif m.lastgroup == "DEC":
            tokens.append(("INT", int(m.group("DEC").replace("_", ""), 10)))
        elif m.lastgroup == "OP":
            tokens.append(("OP", m.group("OP")))
        elif m.lastgroup == "ID":
            tokens.append(("ID", m.group("ID")))

    nodes: List[Tuple[Any, ...]] = []
    val_stack: List[int] = []
    # op_stack items: ("LPAREN",), ("CALL", fn_name), ("UNARY", op), ("BIN", op)
    op_stack: List[Tuple[str, ...]] = []
    var_set: set[str] = set()
    expect_operand = True

    def _apply_op(op_item: Tuple[str, ...]) -> None:
        kind = op_item[0]
        if kind == "UNARY":
            if not val_stack:
                raise ValueError("Missing operand for unary operator")
            c = val_stack.pop()
            nodes.append(("UNARY", op_item[1], c))
            val_stack.append(len(nodes) - 1)
        elif kind == "BIN":
            if len(val_stack) < 2:
                raise ValueError(f"Missing operands for binary operator {op_item[1]}")
            r = val_stack.pop()
            l = val_stack.pop()
            nodes.append(("BIN", op_item[1], l, r))
            val_stack.append(len(nodes) - 1)
        else:
            raise ValueError(f"Unexpected operator stack item: {op_item}")

    idx = 0
    n_toks = len(tokens)
    while idx < n_toks:
        tk_kind, tk_val = tokens[idx]
        if expect_operand:
            if tk_kind == "INT":
                nodes.append(("CONST", tk_val))
                val_stack.append(len(nodes) - 1)
                expect_operand = False
                idx += 1
            elif tk_kind == "ID":
                if idx + 1 < n_toks and tokens[idx + 1] == ("OP", "("):
                    if tk_val not in _CALL_FUNCS:
                        raise ValueError(f"Unsupported function call: {tk_val}")
                    op_stack.append(("CALL", tk_val))
                    idx += 2  # consume ID and '('
                    expect_operand = True
                else:
                    var_set.add(tk_val)
                    nodes.append(("VAR", tk_val))
                    val_stack.append(len(nodes) - 1)
                    expect_operand = False
                    idx += 1
            elif tk_kind == "OP" and tk_val == "(":
                op_stack.append(("LPAREN",))
                idx += 1
            elif tk_kind == "OP" and tk_val in ("+", "-", "~"):
                # Prefix unary never pops operators to its left
                op_stack.append(("UNARY", tk_val))
                idx += 1
            else:
                raise ValueError(f"Expected operand, got {tokens[idx]!r}")
        else:
            if tk_kind != "OP":
                raise ValueError(f"Expected operator, got {tokens[idx]!r}")
            if tk_val == ")":
                while op_stack and op_stack[-1][0] not in ("LPAREN", "CALL"):
                    _apply_op(op_stack.pop())
                if not op_stack:
                    raise ValueError("Mismatched ')'")
                top = op_stack.pop()
                if top[0] == "CALL":
                    if len(val_stack) < 2:
                        raise ValueError(f"Function {top[1]} expects 2 arguments")
                    a1 = val_stack.pop()
                    a0 = val_stack.pop()
                    nodes.append(("CALL2", top[1], a0, a1))
                    val_stack.append(len(nodes) - 1)
                expect_operand = False
                idx += 1
            elif tk_val == ",":
                while op_stack and op_stack[-1][0] not in ("LPAREN", "CALL"):
                    _apply_op(op_stack.pop())
                if not op_stack or op_stack[-1][0] != "CALL":
                    raise ValueError("Unexpected ',' outside function call")
                expect_operand = True
                idx += 1
            elif tk_val in _BIN_OPS:
                prec, right_assoc = _BIN_OPS[tk_val]
                while op_stack and op_stack[-1][0] in ("UNARY", "BIN"):
                    top_item = op_stack[-1]
                    top_prec = _UNARY_PREC if top_item[0] == "UNARY" else _BIN_OPS[top_item[1]][0]
                    if (not right_assoc and top_prec >= prec) or (right_assoc and top_prec > prec):
                        _apply_op(op_stack.pop())
                    else:
                        break
                op_stack.append(("BIN", tk_val))
                expect_operand = True
                idx += 1
            else:
                raise ValueError(f"Unexpected operator {tk_val!r} in binary position")

    if expect_operand:
        raise ValueError("Unexpected end of expression")
    while op_stack:
        top_item = op_stack.pop()
        if top_item[0] in ("LPAREN", "CALL"):
            raise ValueError("Mismatched '('")
        _apply_op(top_item)
    if len(val_stack) != 1:
        raise ValueError(f"Malformed expression stack length {len(val_stack)}")
    return nodes, sorted(var_set)


def _eval_exact_int_subdag(nodes: Sequence[Tuple[Any, ...]], root_idx: int) -> int:
    """Iteratively evaluate constant integer exponent sub-DAG over exact Z."""
    needed = [False] * (root_idx + 1)
    needed[root_idx] = True
    for i in range(root_idx, -1, -1):
        if not needed[i]:
            continue
        nd = nodes[i]
        kind = nd[0]
        if kind == "UNARY":
            needed[nd[2]] = True
        elif kind == "BIN":
            needed[nd[2]] = True
            needed[nd[3]] = True
        elif kind != "CONST":
            raise ValueError(f"Non-constant exponent node: {nd}")

    zvals: Dict[int, int] = {}
    for i in range(root_idx + 1):
        if not needed[i]:
            continue
        nd = nodes[i]
        kind = nd[0]
        if kind == "CONST":
            zvals[i] = int(nd[1])
        elif kind == "UNARY":
            op, c = nd[1], zvals[nd[2]]
            zvals[i] = c if op == "+" else (-c if op == "-" else ~c)
        elif kind == "BIN":
            op, l, r = nd[1], zvals[nd[2]], zvals[nd[3]]
            if op == "+":
                zvals[i] = l + r
            elif op == "-":
                zvals[i] = l - r
            elif op == "*":
                zvals[i] = l * r
            elif op == "**":
                if r < 0 or r > 1024:
                    raise ValueError(f"Nested exponent out of [0, 1024]: {r}")
                zvals[i] = l**r
            else:
                raise ValueError(f"Unsupported operator in constant exponent: {op}")
    return zvals[root_idx]


def _find_exp_only_indices(nodes: Sequence[Tuple[Any, ...]]) -> Tuple[List[bool], Dict[int, int]]:
    """Mark nodes used as normal bitvector values vs exact-Z `**` exponents."""
    n = len(nodes)
    bv_used = [False] * n
    bv_used[n - 1] = True
    exp_vals: Dict[int, int] = {}
    for i in range(n - 1, -1, -1):
        if not bv_used[i]:
            continue
        nd = nodes[i]
        kind = nd[0]
        if kind == "UNARY":
            bv_used[nd[2]] = True
        elif kind == "BIN":
            op = nd[1]
            bv_used[nd[2]] = True
            if op == "**":
                k = _eval_exact_int_subdag(nodes, nd[3])
                if k < 0 or k > 1024:
                    raise ValueError(f"Exponent {k} out of [0, 1024]")
                exp_vals[i] = k
            else:
                bv_used[nd[3]] = True
        elif kind == "CALL2":
            bv_used[nd[2]] = True
            bv_used[nd[3]] = True
    return bv_used, exp_vals


def _make_points_u64(var_names: Sequence[str], n_random: int, seed: int) -> np.ndarray:
    """Return `(n_vars, n_total)` uint64 array with corners + `n_random` uniform 64-bit points."""
    nv = len(var_names)
    if nv == 0:
        return np.zeros((0, 1), dtype=np.uint64)

    corners_1d = [
        0,
        1,
        2,
        3,
        0xFFFFFFFFFFFFFFFF,
        0xFFFFFFFFFFFFFFFE,
        0x8000000000000000,
        0x7FFFFFFFFFFFFFFF,
        0x5555555555555555,
        0xAAAAAAAAAAAAAAAA,
        0x0123456789ABCDEF,
        0xFEDCBA9876543210,
    ]
    cols: List[List[int]] = [[c] * nv for c in corners_1d]
    for j in range(nv):
        v_one = [0] * nv
        v_one[j] = 1
        cols.append(v_one)
        v_msb = [0] * nv
        v_msb[j] = 0x8000000000000000
        cols.append(v_msb)
        v_all = [0] * nv
        v_all[j] = 0xFFFFFFFFFFFFFFFF
        cols.append(v_all)
        v_sparse = [1] * nv
        v_sparse[j] = 53190  # Sparse 16-bit probe witness (`0xFFFF ^ 12345`)
        cols.append(v_sparse)

    corner_arr = np.array(cols, dtype=np.uint64).T
    rng = np.random.default_rng(seed)
    rand_arr = rng.integers(0, 1 << 64, size=(nv, max(1000, n_random)), dtype=np.uint64)
    return np.concatenate([corner_arr, rand_arr], axis=1)


def _eval_flat_u64(nodes: Sequence[Tuple[Any, ...]], env: Dict[str, np.ndarray], n_pts: int) -> np.ndarray:
    bv_used, exp_vals = _find_exp_only_indices(nodes)
    vals: List[Optional[np.ndarray]] = [None] * len(nodes)
    u64_zero = np.uint64(0)
    u64_one = np.uint64(1)
    u64_63 = np.uint64(63)
    u64_64 = np.uint64(64)
    u64_max = np.uint64(0xFFFFFFFFFFFFFFFF)

    for i, nd in enumerate(nodes):
        if not bv_used[i]:
            continue
        kind = nd[0]
        if kind == "CONST":
            vals[i] = np.full(n_pts, int(nd[1]) & 0xFFFFFFFFFFFFFFFF, dtype=np.uint64)
        elif kind == "VAR":
            vals[i] = env[nd[1]]
        elif kind == "UNARY":
            op = nd[1]
            a = vals[nd[2]]
            assert a is not None
            vals[i] = a if op == "+" else (-a if op == "-" else ~a)
        elif kind == "BIN":
            op = nd[1]
            l = vals[nd[2]]
            assert l is not None
            if op == "**":
                e = exp_vals[i]
                acc = np.ones(n_pts, dtype=np.uint64)
                cur = l
                while e > 0:
                    if e & 1:
                        acc = acc * cur
                    e >>= 1
                    if e > 0:
                        cur = cur * cur
                vals[i] = acc
                continue
            r = vals[nd[3]]
            assert r is not None
            if op == "+":
                vals[i] = l + r
            elif op == "-":
                vals[i] = l - r
            elif op == "*":
                vals[i] = l * r
            elif op == "&":
                vals[i] = l & r
            elif op == "|":
                vals[i] = l | r
            elif op == "^":
                vals[i] = l ^ r
            elif op == "<<":
                rc = np.minimum(r, u64_63)
                vals[i] = np.where(r >= u64_64, u64_zero, np.left_shift(l, rc))
            elif op == ">>":
                rc = np.minimum(r, u64_63)
                vals[i] = np.where(r >= u64_64, u64_zero, np.right_shift(l, rc))
            elif op in ("//", "/"):
                safe_r = np.where(r == u64_zero, u64_one, r)
                vals[i] = np.where(r == u64_zero, u64_max, l // safe_r)
            elif op == "%":
                safe_r = np.where(r == u64_zero, u64_one, r)
                vals[i] = np.where(r == u64_zero, l, l % safe_r)
            else:
                raise ValueError(f"Unsupported binary op: {op}")
        elif kind == "CALL2":
            fn = nd[1]
            l = vals[nd[2]]
            r_raw = vals[nd[3]]
            assert l is not None and r_raw is not None
            if fn in ("rotl", "rotr"):
                r = r_raw & u64_63
                inv = (u64_64 - r) & u64_63
                if fn == "rotl":
                    vals[i] = np.where(r == u64_zero, l, np.left_shift(l, r) | np.right_shift(l, inv))
                else:
                    vals[i] = np.where(r == u64_zero, l, np.right_shift(l, r) | np.left_shift(l, inv))
            elif fn == "udiv":
                safe_r = np.where(r_raw == u64_zero, u64_one, r_raw)
                vals[i] = np.where(r_raw == u64_zero, u64_max, l // safe_r)
            elif fn == "urem":
                safe_r = np.where(r_raw == u64_zero, u64_one, r_raw)
                vals[i] = np.where(r_raw == u64_zero, l, l % safe_r)
            else:
                raise ValueError(f"Unsupported function: {fn}")
    out = vals[-1]
    assert out is not None
    return out


def _eval_flat_arb_w(
    nodes: Sequence[Tuple[Any, ...]],
    bv_used: Sequence[bool],
    exp_vals: Dict[int, int],
    env: Dict[str, int],
    w: int,
    mask: int,
) -> int:
    vals = [0] * len(nodes)
    mod_n = 1 << w
    for i, nd in enumerate(nodes):
        if not bv_used[i]:
            continue
        kind = nd[0]
        if kind == "CONST":
            vals[i] = int(nd[1]) & mask
        elif kind == "VAR":
            vals[i] = env[nd[1]] & mask
        elif kind == "UNARY":
            op, a = nd[1], vals[nd[2]]
            vals[i] = a if op == "+" else ((-a) & mask if op == "-" else (~a) & mask)
        elif kind == "BIN":
            op, l = nd[1], vals[nd[2]]
            if op == "**":
                vals[i] = pow(l, exp_vals[i], mod_n)
                continue
            r = vals[nd[3]]
            if op == "+":
                vals[i] = (l + r) & mask
            elif op == "-":
                vals[i] = (l - r) & mask
            elif op == "*":
                vals[i] = (l * r) & mask
            elif op == "&":
                vals[i] = l & r
            elif op == "|":
                vals[i] = l | r
            elif op == "^":
                vals[i] = l ^ r
            elif op == "<<":
                vals[i] = 0 if r >= w else ((l << r) & mask)
            elif op == ">>":
                vals[i] = 0 if r >= w else (l >> r)
            elif op in ("//", "/"):
                vals[i] = mask if r == 0 else (l // r)
            elif op == "%":
                vals[i] = l if r == 0 else (l % r)
            else:
                raise ValueError(f"Unsupported binary op: {op}")
        elif kind == "CALL2":
            fn, l, r_raw = nd[1], vals[nd[2]], vals[nd[3]]
            if fn in ("rotl", "rotr"):
                r = r_raw % w
                if r == 0:
                    vals[i] = l
                elif fn == "rotl":
                    vals[i] = ((l << r) | (l >> (w - r))) & mask
                else:
                    vals[i] = ((l >> r) | (l << (w - r))) & mask
            elif fn == "udiv":
                vals[i] = mask if r_raw == 0 else (l // r_raw)
            elif fn == "urem":
                vals[i] = l if r_raw == 0 else (l % r_raw)
            else:
                raise ValueError(f"Unsupported function: {fn}")
    return vals[-1]


def check_pair_independent(
    obf: str,
    out_expr: str,
    width: int = 64,
    n_random: int = 1024,
    seed: int = 20261212,
) -> Tuple[bool, int, Optional[Dict[str, int]]]:
    """Evaluate `(obf, out_expr)` on `>= 1,000` random points + corner points.

    Returns `(all_equal, points_tested, first_mismatch_assignment_or_None)`.
    """
    with np.errstate(over="ignore"):
        nodes1, vars1 = _parse_flat_nodes(obf)
        nodes2, vars2 = _parse_flat_nodes(out_expr)
        var_names = sorted(set(vars1) | set(vars2))

        if width == 64:
            X = _make_points_u64(var_names, n_random=max(1000, n_random), seed=seed)
            n_pts = int(X.shape[1])
            env64 = {nm: X[i] for i, nm in enumerate(var_names)}
            y1 = _eval_flat_u64(nodes1, env64, n_pts)
            y2 = _eval_flat_u64(nodes2, env64, n_pts)
            diffs = np.flatnonzero(y1 != y2)
            if diffs.size == 0:
                return True, n_pts, None
            idx = int(diffs[0])
            cex = {nm: int(X[i, idx]) for i, nm in enumerate(var_names)}
            return False, n_pts, cex

        bv1, exp1 = _find_exp_only_indices(nodes1)
        bv2, exp2 = _find_exp_only_indices(nodes2)
        mask = (1 << width) - 1
        msb = 1 << (width - 1)
        alt5 = int("01" * ((width + 1) // 2), 2) & mask
        alta = int("10" * ((width + 1) // 2), 2) & mask
        corners = [0, 1, 2 & mask, mask, (mask - 1) & mask, msb, (msb - 1) & mask, alt5, alta]
        pts: List[Dict[str, int]] = [{nm: c for nm in var_names} for c in corners]
        for j, nm_j in enumerate(var_names):
            pts.append({nm: (1 if i == j else 0) for i, nm in enumerate(var_names)})
            pts.append({nm: (msb if i == j else 0) for i, nm in enumerate(var_names)})
            pts.append({nm: (mask if i == j else 0) for i, nm in enumerate(var_names)})
        py_rng = random.Random(seed)
        for _ in range(max(1000, n_random)):
            pts.append({nm: py_rng.randrange(1 << width) for nm in var_names})

        for env_w in pts:
            if _eval_flat_arb_w(nodes1, bv1, exp1, env_w, width, mask) != _eval_flat_arb_w(
                nodes2, bv2, exp2, env_w, width, mask
            ):
                return False, len(pts), env_w
        return True, len(pts), None
