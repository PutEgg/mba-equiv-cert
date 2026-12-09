#!/usr/bin/env python3
"""Single-file zero-dependency certificate verifier TCB for MBA equivalence proofs.

Trusted Computing Base (TCB) properties:
  - Imports ONLY Python standard library modules (ZERO third-party packages, ZERO prover imports).
  - Independently parses raw `(obf, out)` expression strings and checks structural AST identity,
    automaton derivations, sub-DAG proofs, minterm/polynomial expansions, and 2-adic valuations.
  - Supports all four certified proof formats across the three proof families:
      1. `A6_CARRY_AUTOMATON_POTENTIAL`
      2. `RULE1_SYNTACTIC_MINTERM_POLY`
      3. `RULE1_ATOM_SIMP_MINTERM_POLY`
      4. `RULE2_FALLING_FACTORIAL`

CLI modes:
  - Single certificate:
      python3 tools/verify_cert_standalone.py --obf "..." --out "..." --width 64 --cert cert.json
      Exit codes: 0 = valid, 1 = rejected, 2 = CLI usage error.
  - Streaming JSONL / JSONL.GZ batch:
      python3 tools/verify_cert_standalone.py --batch-jsonl batch.jsonl[.gz]
      Each input line: {"id": "...", "obf": "...", "out": "...", "width": 64, "cert": {...}}
                       (or "cert_json": "<serialized-json>", never both)
      Each output line: {"id": ..., "ok": true|false, "error": null|"..."}
      Exit codes: 0 = batch stream processed cleanly, 2 = CLI/stream usage error.
"""

from __future__ import annotations

from dataclasses import dataclass
import gzip
import json
from pathlib import Path
import re
import sys
from typing import Any, BinaryIO, Dict, List, Optional, Sequence, Set, Tuple, Union

# ---------------------------------------------------------------------------
# Specification Resource Limits & Fixed Error Categories (CERTIFICATE_FORMAT.md §2)
# ---------------------------------------------------------------------------

MAX_WIDTH = 4096
MAX_STREAM_VARS = 25
MAX_INT_DIGITS = 4096
MAX_CONST_BITS = 16384
MAX_CONST_ABS_LIMIT = 1 << MAX_CONST_BITS
MAX_MONOMIAL_EXP = 2048
POLY_CAP = 200_000
MAX_DAG_NODE_ID = 1_000_000

ASCII_WS = " \t\r\n"

# ---------------------------------------------------------------------------
# Section 1: Common Types & Iterative Standalone Expression Parser
# ---------------------------------------------------------------------------

_TOK_RE = re.compile(
    r"[ \t\r\n]*(?:"
    r"(?P<HEX>0[xX][0-9a-fA-F]+)"
    r"|(?P<DEC>[0-9]+)"
    r"|(?P<IDENT>[A-Za-z_][A-Za-z0-9_]*)"
    r"|(?P<OP2>\*\*|<<|>>|//)"
    r"|(?P<OP1>[+\-*&|^~()%])"
    r"|(?P<BAD>.)"
    r")",
    re.DOTALL,
)

_PREC: Dict[str, Tuple[int, bool]] = {
    "|": (10, False),
    "^": (20, False),
    "&": (30, False),
    "<<": (40, False),
    ">>": (40, False),
    "+": (50, False),
    "-": (50, False),
    "*": (60, False),
    "//": (60, False),
    "%": (60, False),
    "**": (80, True),
}
_UPREC = 70

_BIN_OP_NAME: Dict[str, str] = {
    "+": "ADD",
    "-": "SUB",
    "*": "MUL",
    "&": "AND",
    "|": "OR",
    "^": "XOR",
    "<<": "SHL",
    ">>": "LSHR",
    "//": "UDIV",
    "%": "UREM",
}

UNARY_OPS = frozenset({"NEG", "NOT"})
BINARY_OPS = frozenset({"ADD", "SUB", "MUL", "AND", "OR", "XOR", "SHL", "LSHR", "ROTL", "ROTR", "UDIV", "UREM"})


@dataclass(frozen=True)
class VerifyResult:
    ok: bool
    error: Optional[str] = None


class StandaloneParseError(ValueError):
    pass


class VerifierLimitError(ValueError):
    pass


def _is_int(x: Any) -> bool:
    return isinstance(x, int) and not isinstance(x, bool)


def _fmt_int(v: Any) -> str:
    """Format an input value safely without exceeding Python's int_max_str_digits limit."""
    if isinstance(v, int) and not isinstance(v, bool):
        bl = abs(v).bit_length()
        if bl > 1024:
            sign = "-" if v < 0 else ""
            return f"<{sign}int:{bl}b>"
        return str(v)
    if isinstance(v, (dict, list, tuple)):
        return f"<{type(v).__name__}>"
    s = repr(v)
    return s if len(s) <= 256 else s[:256] + "..."


def _check_const_z_bound(v: int) -> int:
    if v >= MAX_CONST_ABS_LIMIT or v <= -MAX_CONST_ABS_LIMIT:
        raise VerifierLimitError(f"[CONST_OVERFLOW] Constant integer exceeds {MAX_CONST_BITS} bits")
    return v


def validate_shl_shift_z(v: Optional[int], width: int) -> int:
    """Single mandatory shift-count validator for every SHL node (CERTIFICATE_FORMAT.md §§1, 3.3)."""
    if v is None or not _is_int(v):
        raise StandaloneParseError("[SHIFT_RANGE] Non-constant SHL shift amount")
    max_shift = (1 << width) - 1
    if v < 0 or v > max_shift:
        raise StandaloneParseError(f"[SHIFT_RANGE] SHL shift count out of [0, 2^{width} - 1]")
    return v


@dataclass(frozen=True)
class VNode:
    op: str
    lhs: int = -1
    rhs: int = -1
    val: int = 0
    var_name: str = ""


class ParsedGraph:
    """Standalone hash-consed expression graph built independently from raw expression text."""

    def __init__(self) -> None:
        self.nodes: List[VNode] = []
        self._intern: Dict[VNode, int] = {}
        self.root: int = -1
        self.var_set: Set[str] = set()

    def _add(self, nd: VNode) -> int:
        idx = self._intern.get(nd)
        if idx is None:
            idx = len(self.nodes)
            self.nodes.append(nd)
            self._intern[nd] = idx
        return idx

    def var(self, name: str) -> int:
        self.var_set.add(name)
        return self._add(VNode("VAR", var_name=name))

    def const(self, v: int) -> int:
        return self._add(VNode("CONST", val=_check_const_z_bound(int(v))))

    def unary(self, op: str, a: int) -> int:
        return self._add(VNode(op, lhs=a))

    def binary(self, op: str, a: int, b: int) -> int:
        return self._add(VNode(op, lhs=a, rhs=b))

    def reachable(self) -> List[int]:
        if self.root < 0:
            return []
        vis = [False] * len(self.nodes)
        stk = [self.root]
        vis[self.root] = True
        while stk:
            u = stk.pop()
            nd = self.nodes[u]
            if nd.op in UNARY_OPS:
                if not vis[nd.lhs]:
                    vis[nd.lhs] = True
                    stk.append(nd.lhs)
            elif nd.op in BINARY_OPS:
                if not vis[nd.lhs]:
                    vis[nd.lhs] = True
                    stk.append(nd.lhs)
                if not vis[nd.rhs]:
                    vis[nd.rhs] = True
                    stk.append(nd.rhs)
        return [u for u, seen in enumerate(vis) if seen]


def eval_const_graph_z(g: ParsedGraph, u: int, width: int) -> Optional[int]:
    """Iteratively evaluate a pure-constant node in ParsedGraph over exact Z with bounds checks."""
    memo: Dict[int, Optional[int]] = {}
    stk: List[Tuple[int, bool]] = [(u, False)]
    while stk:
        cur, done = stk.pop()
        if cur in memo:
            continue
        nd = g.nodes[cur]
        if nd.op == "CONST":
            memo[cur] = _check_const_z_bound(nd.val)
        elif nd.op == "VAR":
            memo[cur] = None
        elif nd.op in UNARY_OPS:
            if not done:
                stk.append((cur, True))
                stk.append((nd.lhs, False))
            else:
                v = memo[nd.lhs]
                memo[cur] = None if v is None else _check_const_z_bound(-v if nd.op == "NEG" else ~v)
        elif nd.op in ("ADD", "SUB", "MUL", "AND", "OR", "XOR", "SHL"):
            if not done:
                stk.append((cur, True))
                stk.append((nd.rhs, False))
                stk.append((nd.lhs, False))
            else:
                a, b = memo[nd.lhs], memo[nd.rhs]
                if nd.op == "SHL":
                    vb = validate_shl_shift_z(b, width)
                    if a is None:
                        memo[cur] = None
                    elif a == 0:
                        memo[cur] = 0
                    else:
                        if vb >= MAX_CONST_BITS or abs(a).bit_length() + vb > MAX_CONST_BITS:
                            raise VerifierLimitError(f"[CONST_OVERFLOW] Constant SHL exceeds {MAX_CONST_BITS} bits")
                        memo[cur] = _check_const_z_bound(a << vb)
                elif a is None or b is None:
                    memo[cur] = None
                elif nd.op == "ADD":
                    memo[cur] = _check_const_z_bound(a + b)
                elif nd.op == "SUB":
                    memo[cur] = _check_const_z_bound(a - b)
                elif nd.op == "MUL":
                    memo[cur] = _check_const_z_bound(a * b)
                elif nd.op == "AND":
                    memo[cur] = _check_const_z_bound(a & b)
                elif nd.op == "OR":
                    memo[cur] = _check_const_z_bound(a | b)
                elif nd.op == "XOR":
                    memo[cur] = _check_const_z_bound(a ^ b)
        else:
            memo[cur] = None
    return memo[u]


def eval_pow_exp_z(g: ParsedGraph, u: int) -> Optional[int]:
    """Evaluate `**` exponent over exact Z permitting only CONST, NEG, NOT, ADD, SUB, MUL."""
    memo: Dict[int, Optional[int]] = {}
    stk: List[Tuple[int, bool]] = [(u, False)]
    while stk:
        cur, done = stk.pop()
        if cur in memo:
            continue
        nd = g.nodes[cur]
        if nd.op == "CONST":
            memo[cur] = _check_const_z_bound(nd.val)
        elif nd.op in UNARY_OPS:
            if not done:
                stk.append((cur, True))
                stk.append((nd.lhs, False))
            else:
                v = memo[nd.lhs]
                memo[cur] = None if v is None else _check_const_z_bound(-v if nd.op == "NEG" else ~v)
        elif nd.op in ("ADD", "SUB", "MUL"):
            if not done:
                stk.append((cur, True))
                stk.append((nd.rhs, False))
                stk.append((nd.lhs, False))
            else:
                a, b = memo[nd.lhs], memo[nd.rhs]
                if a is None or b is None:
                    memo[cur] = None
                elif nd.op == "ADD":
                    memo[cur] = _check_const_z_bound(a + b)
                elif nd.op == "SUB":
                    memo[cur] = _check_const_z_bound(a - b)
                else:
                    memo[cur] = _check_const_z_bound(a * b)
        else:
            memo[cur] = None
    return memo[u]


def parse_standalone(expr: str, width: int = 64) -> ParsedGraph:
    """Standalone iterative Pratt parser matching CERTIFICATE_FORMAT.md §3."""
    if not isinstance(expr, str):
        raise StandaloneParseError("[PARSE_ERROR] Expression must be a string")
    if expr.startswith("\ufeff"):
        raise StandaloneParseError("[UTF8_INVALID] Leading UTF-8 BOM in expression")
    if not _is_int(width) or not (1 <= width <= MAX_WIDTH):
        raise VerifierLimitError(f"[WIDTH_LIMIT] Width {_fmt_int(width)} outside [1, {MAX_WIDTH}]")

    s = expr.strip(ASCII_WS)
    if not s:
        raise StandaloneParseError("[PARSE_ERROR] Empty expression")
    g = ParsedGraph()
    ops: List[Tuple[str, str, int, bool]] = []
    vals: List[int] = []
    expect_operand = True

    def apply_top() -> None:
        kind, op, _, _ = ops.pop()
        if kind == "U":
            if not vals:
                raise StandaloneParseError(f"[PARSE_ERROR] Missing unary operand for {op}")
            a = vals.pop()
            if op == "+":
                vals.append(a)
            elif op == "-":
                if g.nodes[a].op == "CONST":
                    vals.append(g.const(-g.nodes[a].val))
                else:
                    vals.append(g.unary("NEG", a))
            elif op == "~":
                vals.append(g.unary("NOT", a))
            else:
                raise StandaloneParseError(f"[PARSE_ERROR] Bad unary op {op}")
        elif kind == "B":
            if len(vals) < 2:
                raise StandaloneParseError(f"[PARSE_ERROR] Missing binary operands for {op}")
            r = vals.pop()
            l = vals.pop()
            if op == "<<":
                sv = eval_const_graph_z(g, r, width)
                validate_shl_shift_z(sv, width)
                vals.append(g.binary("SHL", l, r))
            elif op == "**":
                ev = eval_pow_exp_z(g, r)
                if ev is None or ev < 0 or ev > 1024:
                    raise StandaloneParseError("[PARSE_ERROR] Unsupported exponent in '**' (expected integer in [0, 1024])")
                if ev == 0:
                    vals.append(g.const(1))
                elif ev == 1:
                    vals.append(l)
                else:
                    acc = -1
                    cur = l
                    e = ev
                    while e > 0:
                        if e & 1:
                            acc = cur if acc == -1 else g.binary("MUL", acc, cur)
                        e >>= 1
                        if e > 0:
                            cur = g.binary("MUL", cur, cur)
                    vals.append(acc)
            else:
                vals.append(g.binary(_BIN_OP_NAME[op], l, r))
        else:
            raise StandaloneParseError(f"[PARSE_ERROR] Bad operator frame {kind}")

    pos, n = 0, len(s)
    while pos < n:
        m = _TOK_RE.match(s, pos)
        if m is None:
            raise StandaloneParseError(f"[PARSE_ERROR] Lexer failed at {pos}")
        pos = m.end()
        grp = m.lastgroup
        assert grp is not None
        tok = m.group(grp)
        if grp == "BAD":
            raise StandaloneParseError(f"[PARSE_ERROR] Unexpected char {tok!r}")
        if expect_operand:
            if grp == "HEX":
                if len(tok) - 2 > MAX_INT_DIGITS:
                    raise VerifierLimitError(
                        f"[INT_DIGITS] Hex literal digit length {len(tok) - 2} exceeds {MAX_INT_DIGITS}"
                    )
                vals.append(g.const(int(tok, 16)))
                expect_operand = False
            elif grp == "DEC":
                if len(tok) > MAX_INT_DIGITS:
                    raise VerifierLimitError(
                        f"[INT_DIGITS] Decimal literal digit length {len(tok)} exceeds {MAX_INT_DIGITS}"
                    )
                vals.append(g.const(int(tok, 10)))
                expect_operand = False
            elif grp == "IDENT":
                vals.append(g.var(tok))
                expect_operand = False
            elif tok == "(":
                ops.append(("LP", "(", 0, False))
            elif tok in ("+", "-", "~"):
                ops.append(("U", tok, _UPREC, True))
            else:
                raise StandaloneParseError(f"[PARSE_ERROR] Expected operand, got {tok!r}")
        else:
            if tok == ")":
                while ops and ops[-1][0] != "LP":
                    apply_top()
                if not ops or ops[-1][0] != "LP":
                    raise StandaloneParseError("[PARSE_ERROR] Unmatched ')'")
                ops.pop()
            elif tok in _PREC:
                prec, ra = _PREC[tok]
                while ops and ops[-1][0] != "LP":
                    _, _, tp, _ = ops[-1]
                    if tp > prec or (tp == prec and not ra):
                        apply_top()
                    else:
                        break
                ops.append(("B", tok, prec, ra))
                expect_operand = True
            else:
                raise StandaloneParseError(f"[PARSE_ERROR] Expected operator or ')', got {tok!r}")

    if expect_operand:
        raise StandaloneParseError("[PARSE_ERROR] Expression truncated")
    while ops:
        if ops[-1][0] == "LP":
            raise StandaloneParseError("[PARSE_ERROR] Unmatched '('")
        apply_top()
    if len(vals) != 1:
        raise StandaloneParseError("[PARSE_ERROR] Malformed expression")
    g.root = vals[0]
    return g


class CanonicalAstInterner:
    """Flat hash-consing table mapping normalized ASTs (NEG(CONST(v)) -> CONST(-v)) to exact integer IDs."""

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


def canonical_ast_key(
    g: ParsedGraph,
    u: int,
    cache: Optional[Dict[int, int]] = None,
    interner: Optional[CanonicalAstInterner] = None,
) -> int:
    """Canonical structural integer ID for node `u` in ParsedGraph (iterative, zero nested tuples)."""
    if cache is None:
        cache = {}
    if interner is None:
        interner = CanonicalAstInterner()
    stk: List[Tuple[int, bool]] = [(u, False)]
    while stk:
        cur, done = stk.pop()
        if cur in cache:
            continue
        nd = g.nodes[cur]
        if nd.op == "VAR":
            cache[cur] = interner.intern_var(nd.var_name)
        elif nd.op == "CONST":
            cache[cur] = interner.intern_const(nd.val)
        elif nd.op in UNARY_OPS:
            if not done:
                stk.append((cur, True))
                stk.append((nd.lhs, False))
            else:
                cache[cur] = interner.intern_unary(nd.op, cache[nd.lhs])
        else:
            if not done:
                stk.append((cur, True))
                stk.append((nd.rhs, False))
                stk.append((nd.lhs, False))
            else:
                cache[cur] = interner.intern_binary(nd.op, cache[nd.lhs], cache[nd.rhs])
    return cache[u]


def eval_cert_dag_const_z(node_map: Dict[int, Dict[str, Any]], u: int, width: int) -> Optional[int]:
    """Evaluate a pure-constant node in a validated acyclic cert_dag over exact Z with bounds checks."""
    memo: Dict[int, Optional[int]] = {}
    stk: List[Tuple[int, bool]] = [(u, False)]
    while stk:
        cur, done = stk.pop()
        if cur in memo:
            continue
        nd = node_map[cur]
        op = nd["op"]
        if op == "CONST":
            memo[cur] = _check_const_z_bound(nd["val"])
        elif op == "VAR":
            memo[cur] = None
        elif op in UNARY_OPS:
            if not done:
                stk.append((cur, True))
                stk.append((nd["lhs"], False))
            else:
                v = memo[nd["lhs"]]
                memo[cur] = None if v is None else _check_const_z_bound(-v if op == "NEG" else ~v)
        elif op in ("ADD", "SUB", "MUL", "AND", "OR", "XOR", "SHL"):
            if not done:
                stk.append((cur, True))
                stk.append((nd["rhs"], False))
                stk.append((nd["lhs"], False))
            else:
                a, b = memo[nd["lhs"]], memo[nd["rhs"]]
                if op == "SHL":
                    vb = validate_shl_shift_z(b, width)
                    if a is None:
                        memo[cur] = None
                    elif a == 0:
                        memo[cur] = 0
                    else:
                        if vb >= MAX_CONST_BITS or abs(a).bit_length() + vb > MAX_CONST_BITS:
                            raise VerifierLimitError(f"[CONST_OVERFLOW] Constant SHL exceeds {MAX_CONST_BITS} bits")
                        memo[cur] = _check_const_z_bound(a << vb)
                elif a is None or b is None:
                    memo[cur] = None
                elif op == "ADD":
                    memo[cur] = _check_const_z_bound(a + b)
                elif op == "SUB":
                    memo[cur] = _check_const_z_bound(a - b)
                elif op == "MUL":
                    memo[cur] = _check_const_z_bound(a * b)
                elif op == "AND":
                    memo[cur] = _check_const_z_bound(a & b)
                elif op == "OR":
                    memo[cur] = _check_const_z_bound(a | b)
                elif op == "XOR":
                    memo[cur] = _check_const_z_bound(a ^ b)
        else:
            memo[cur] = None
    return memo[u]


def parse_cert_dag_and_match(
    cert_dag: Dict[str, Any], var_names: Sequence[str], expected_graph: ParsedGraph, width: int
) -> Tuple[Optional[Dict[int, Dict[str, Any]]], Optional[List[int]], Optional[str]]:
    """Validate certificate DAG schema, acyclicity, SHL bounds, and exact AST equality with `expected_graph`."""
    if not isinstance(cert_dag, dict):
        return None, None, "cert_dag must be a dict"
    root = cert_dag.get("root")
    raw_nodes = cert_dag.get("nodes")
    if not _is_int(root) or not isinstance(raw_nodes, list) or not raw_nodes:
        return None, None, "cert_dag missing valid root or nodes"
    if not (0 <= root <= MAX_DAG_NODE_ID):
        return None, None, f"[NODE_ID_RANGE] DAG root {_fmt_int(root)} outside [0, {MAX_DAG_NODE_ID}]"

    node_map: Dict[int, Dict[str, Any]] = {}
    for nd in raw_nodes:
        if not isinstance(nd, dict):
            return None, None, "cert_dag node is not a dict"
        nid = nd.get("id")
        op = nd.get("op")
        if not _is_int(nid):
            return None, None, f"Invalid DAG node id: {_fmt_int(nid)}"
        if not (0 <= nid <= MAX_DAG_NODE_ID):
            return None, None, f"[NODE_ID_RANGE] DAG node id {_fmt_int(nid)} outside [0, {MAX_DAG_NODE_ID}]"
        if nid in node_map:
            return None, None, f"Duplicate DAG node id: {nid}"
        if not isinstance(op, str):
            return None, None, f"Invalid op at node {nid}"
        node_map[nid] = nd

    if root not in node_map:
        return None, None, f"DAG root {root} not in node_map"

    state: Dict[int, int] = {}
    topo: List[int] = []
    stk: List[Tuple[int, bool]] = [(root, False)]
    while stk:
        u, expanded = stk.pop()
        st = state.get(u, 0)
        if expanded:
            if st != 2:
                state[u] = 2
                topo.append(u)
            continue
        if st == 2:
            continue
        if st == 1:
            return None, None, f"Cycle detected in cert_dag at node {u}"
        state[u] = 1
        nd = node_map[u]
        op = nd["op"]
        stk.append((u, True))
        if op == "VAR":
            vid = nd.get("lhs")
            if not _is_int(vid) or not (0 <= vid < len(var_names)):
                return None, None, f"Invalid VAR index {_fmt_int(vid)} at node {u}"
        elif op == "CONST":
            v = nd.get("val")
            if not _is_int(v):
                return None, None, f"Invalid CONST val at node {u}"
            _check_const_z_bound(v)
        elif op in UNARY_OPS:
            lhs = nd.get("lhs")
            if not _is_int(lhs) or not (0 <= lhs <= MAX_DAG_NODE_ID):
                return None, None, f"[NODE_ID_RANGE] Invalid unary child {_fmt_int(lhs)} at node {u}"
            if lhs not in node_map:
                return None, None, f"Missing unary child {lhs} at node {u}"
            if state.get(lhs, 0) == 1:
                return None, None, f"Cycle detected at node {lhs}"
            stk.append((lhs, False))
        elif op in BINARY_OPS:
            lhs = nd.get("lhs")
            rhs = nd.get("rhs")
            if (
                not _is_int(lhs)
                or not _is_int(rhs)
                or not (0 <= lhs <= MAX_DAG_NODE_ID)
                or not (0 <= rhs <= MAX_DAG_NODE_ID)
            ):
                return None, None, f"[NODE_ID_RANGE] Invalid binary children ({_fmt_int(lhs)}, {_fmt_int(rhs)}) at node {u}"
            if lhs not in node_map or rhs not in node_map:
                return None, None, f"Missing binary children ({lhs}, {rhs}) at node {u}"
            if state.get(lhs, 0) == 1 or state.get(rhs, 0) == 1:
                return None, None, f"Cycle detected at node {u}"
            stk.append((rhs, False))
            stk.append((lhs, False))
        else:
            return None, None, f"Unsupported op {_fmt_int(op)} at node {u}"

    if len(topo) != len(node_map):
        return None, None, "Unreachable orphan nodes present in cert_dag"

    for u in topo:
        nd = node_map[u]
        if nd["op"] == "SHL":
            sv = eval_cert_dag_const_z(node_map, nd["rhs"], width)
            validate_shl_shift_z(sv, width)

    interner = CanonicalAstInterner()
    cert_keys: Dict[int, int] = {}
    for u in topo:
        nd = node_map[u]
        op = nd["op"]
        if op == "VAR":
            cert_keys[u] = interner.intern_var(var_names[nd["lhs"]])
        elif op == "CONST":
            cert_keys[u] = interner.intern_const(nd["val"])
        elif op in UNARY_OPS:
            cert_keys[u] = interner.intern_unary(op, cert_keys[nd["lhs"]])
        else:
            cert_keys[u] = interner.intern_binary(op, cert_keys[nd["lhs"]], cert_keys[nd["rhs"]])

    exp_key = canonical_ast_key(expected_graph, expected_graph.root, interner=interner)
    if cert_keys[root] != exp_key:
        return None, None, "cert_dag structure does not match raw expression AST"

    return node_map, topo, None


# ---------------------------------------------------------------------------
# Section 2: A6 Carry-Automaton + Potential-Function Certificate Verifier
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class VerifiedAtom:
    aid: int
    width: int
    streams: Tuple[int, ...]
    outs: Tuple[Tuple[int, ...], ...]
    nexts: Tuple[Tuple[Tuple[int, ...], ...], ...]

    @property
    def is_stateless(self) -> bool:
        return all(len(layer) == 1 for layer in self.outs)

    @property
    def is_const(self) -> bool:
        return len(self.streams) == 0 and self.is_stateless

    @property
    def const_val(self) -> int:
        val = 0
        for i in range(self.width):
            if self.outs[i][0] & 1:
                val |= 1 << i
        return val


def _proj_table(sub: Tuple[int, ...], sup: Tuple[int, ...]) -> List[int]:
    if len(sup) > MAX_STREAM_VARS:
        raise VerifierLimitError(f"[STREAM_VARS] Stream count {len(sup)} exceeds {MAX_STREAM_VARS}")
    pos = [sup.index(s) for s in sub]
    S = 1 << len(sup)
    out = [0] * S
    for sig in range(S):
        ss = 0
        for sb, tb in enumerate(pos):
            if (sig >> tb) & 1:
                ss |= 1 << sb
        out[sig] = ss
    return out


def verify_atoms_and_derivations(
    raw_atoms: Any,
    raw_derivs: Any,
    n_vars: int,
    max_w: int,
) -> Tuple[Optional[List[VerifiedAtom]], Optional[List[Dict[str, Any]]], Optional[str]]:
    """Validate all atom tables and verify every derivation step independently."""
    if not isinstance(raw_atoms, list) or not isinstance(raw_derivs, list):
        return None, None, "atoms and derivations must be lists"

    atoms: List[VerifiedAtom] = []
    for idx, a in enumerate(raw_atoms):
        if not isinstance(a, dict):
            return None, None, f"atom[{idx}] not a dict"
        if not _is_int(a.get("id")) or a.get("id") != idx:
            return None, None, f"atom[{idx}] id mismatch: {_fmt_int(a.get('id'))}"
        aw = a.get("width")
        if not _is_int(aw) or not (1 <= aw <= max_w):
            return None, None, f"atom[{idx}] invalid width {_fmt_int(aw)}"
        st = a.get("streams")
        if not isinstance(st, list):
            return None, None, f"atom[{idx}] invalid streams"
        if len(st) > MAX_STREAM_VARS:
            return None, None, f"[STREAM_VARS] atom[{idx}] stream count {len(st)} exceeds {MAX_STREAM_VARS}"
        if not all(_is_int(s) and 0 <= s < n_vars for s in st):
            return None, None, f"atom[{idx}] invalid streams"
        if st != sorted(set(st)):
            return None, None, f"atom[{idx}] streams not strictly sorted"
        streams_t = tuple(st)
        S = 1 << len(streams_t)
        max_om = (1 << S) - 1

        outs_raw = a.get("outs")
        nexts_raw = a.get("nexts")
        if not isinstance(outs_raw, list) or len(outs_raw) != aw:
            return None, None, f"atom[{idx}] outs length mismatch"
        if not isinstance(nexts_raw, list) or len(nexts_raw) != max(0, aw - 1):
            return None, None, f"atom[{idx}] nexts length mismatch"

        outs_clean: List[Tuple[int, ...]] = []
        for i, layer in enumerate(outs_raw):
            if not isinstance(layer, list) or len(layer) == 0:
                return None, None, f"atom[{idx}] empty outs layer {i}"
            if i == 0 and len(layer) != 1:
                return None, None, f"atom[{idx}] layer 0 must have exactly 1 initial state"
            for om in layer:
                if not _is_int(om) or not (0 <= om <= max_om):
                    return None, None, f"atom[{idx}] invalid output mask at layer {i}"
            outs_clean.append(tuple(layer))

        nexts_clean: List[Tuple[Tuple[int, ...], ...]] = []
        for i, layer_n in enumerate(nexts_raw):
            n_cur = len(outs_clean[i])
            n_nxt = len(outs_clean[i + 1])
            if not isinstance(layer_n, list) or len(layer_n) != n_cur:
                return None, None, f"atom[{idx}] nexts layer {i} state count mismatch"
            ln_c: List[Tuple[int, ...]] = []
            for q, nt in enumerate(layer_n):
                if not isinstance(nt, list) or len(nt) != S:
                    return None, None, f"atom[{idx}] nexts[{i}][{q}] length != {S}"
                for tgt in nt:
                    if not _is_int(tgt) or not (0 <= tgt < n_nxt):
                        return None, None, f"atom[{idx}] invalid target state {_fmt_int(tgt)} at layer {i}"
                ln_c.append(tuple(nt))
            nexts_clean.append(tuple(ln_c))

        atoms.append(VerifiedAtom(idx, aw, streams_t, tuple(outs_clean), tuple(nexts_clean)))

    verified_derivs: List[Dict[str, Any]] = []
    verified_atom_ids: Set[int] = set()

    for did, d in enumerate(raw_derivs):
        if not isinstance(d, dict) or not _is_int(d.get("deriv_id")) or d.get("deriv_id") != did:
            return None, None, f"derivation[{did}] invalid deriv_id"
        aid = d.get("atom_id")
        if not _is_int(aid) or not (0 <= aid < len(atoms)):
            return None, None, f"derivation[{did}] invalid atom_id {_fmt_int(aid)}"
        out_a = atoms[aid]
        kind = d.get("kind")

        if kind == "VAR":
            stream = d.get("stream")
            dw = d.get("width")
            if not _is_int(stream) or not (0 <= stream < n_vars) or not _is_int(dw) or dw != out_a.width:
                return None, None, f"deriv[{did}] bad VAR params"
            if out_a.streams != (stream,):
                return None, None, f"deriv[{did}] VAR streams mismatch"
            for i in range(dw):
                if out_a.outs[i] != (2,):
                    return None, None, f"deriv[{did}] VAR outs mismatch at layer {i}"
                if i < dw - 1 and out_a.nexts[i] != ((0, 0),):
                    return None, None, f"deriv[{did}] VAR nexts mismatch at layer {i}"

        elif kind == "CONST":
            val = d.get("val")
            dw = d.get("width")
            if not _is_int(val) or not _is_int(dw) or dw != out_a.width:
                return None, None, f"deriv[{did}] bad CONST params"
            mask = (1 << dw) - 1
            if not (0 <= val <= mask):
                return None, None, f"deriv[{did}] CONST val out of range"
            if out_a.streams != ():
                return None, None, f"deriv[{did}] CONST must have empty streams"
            for i in range(dw):
                if out_a.outs[i] != ((val >> i) & 1,):
                    return None, None, f"deriv[{did}] CONST outs mismatch at layer {i}"
                if i < dw - 1 and out_a.nexts[i] != ((0,),):
                    return None, None, f"deriv[{did}] CONST nexts mismatch at layer {i}"

        elif kind == "NOT":
            src_id = d.get("src")
            dw = d.get("width")
            if not _is_int(src_id) or src_id not in verified_atom_ids or not _is_int(dw):
                return None, None, f"deriv[{did}] NOT references unverified atom {_fmt_int(src_id)}"
            sa = atoms[src_id]
            if dw != sa.width or out_a.width != sa.width or out_a.streams != sa.streams:
                return None, None, f"deriv[{did}] NOT metadata mismatch"
            S = 1 << len(sa.streams)
            all_ones = (1 << S) - 1
            for i in range(dw):
                if len(out_a.outs[i]) != len(sa.outs[i]):
                    return None, None, f"deriv[{did}] NOT state count mismatch at layer {i}"
                for q in range(len(sa.outs[i])):
                    if out_a.outs[i][q] != (sa.outs[i][q] ^ all_ones):
                        return None, None, f"deriv[{did}] NOT output bit mismatch at ({i},{q})"
                if i < dw - 1 and out_a.nexts[i] != sa.nexts[i]:
                    return None, None, f"deriv[{did}] NOT nexts mismatch at layer {i}"

        elif kind == "BITWISE":
            op = d.get("op")
            lhs_id = d.get("lhs")
            rhs_id = d.get("rhs")
            dw = d.get("width")
            smap = d.get("state_map")
            if op not in ("AND", "OR", "XOR") or not _is_int(dw):
                return None, None, f"deriv[{did}] invalid BITWISE op/width"
            if not (_is_int(lhs_id) and lhs_id in verified_atom_ids and _is_int(rhs_id) and rhs_id in verified_atom_ids):
                return None, None, f"deriv[{did}] BITWISE unverified operands"
            a1, a2 = atoms[lhs_id], atoms[rhs_id]
            if dw != out_a.width or a1.width != dw or a2.width != dw:
                return None, None, f"deriv[{did}] BITWISE width mismatch"
            if not isinstance(smap, list) or len(smap) != dw:
                return None, None, f"deriv[{did}] BITWISE state_map length mismatch"
            R: List[Dict[Tuple[int, int], int]] = []
            for i, layer_entries in enumerate(smap):
                if not isinstance(layer_entries, list) or not layer_entries:
                    return None, None, f"deriv[{did}] empty BITWISE state_map layer {i}"
                mp: Dict[Tuple[int, int], int] = {}
                for ent in layer_entries:
                    if not isinstance(ent, list) or len(ent) != 3 or not all(_is_int(x) for x in ent):
                        return None, None, f"deriv[{did}] malformed BITWISE entry at layer {i}"
                    q1, q2, qo = ent
                    if not (0 <= q1 < len(a1.outs[i]) and 0 <= q2 < len(a2.outs[i]) and 0 <= qo < len(out_a.outs[i])):
                        return None, None, f"deriv[{did}] BITWISE state index out of bounds at layer {i}"
                    if (q1, q2) in mp and mp[(q1, q2)] != qo:
                        return None, None, f"deriv[{did}] conflicting BITWISE bisimulation at layer {i}"
                    mp[(q1, q2)] = qo
                R.append(mp)
            if R[0].get((0, 0)) != 0:
                return None, None, f"deriv[{did}] BITWISE initial state (0,0)->0 missing"

            U = tuple(sorted(set(a1.streams) | set(a2.streams) | set(out_a.streams)))
            if len(U) > MAX_STREAM_VARS:
                return None, None, f"[STREAM_VARS] deriv[{did}] BITWISE union streams {len(U)} exceeds {MAX_STREAM_VARS}"
            S = 1 << len(U)
            p1 = _proj_table(a1.streams, U) if a1.streams != U else None
            p2 = _proj_table(a2.streams, U) if a2.streams != U else None
            po = _proj_table(out_a.streams, U) if out_a.streams != U else None

            def _lift_v(om: int, pm: Optional[List[int]]) -> int:
                if pm is None:
                    return om
                res = 0
                for sig_i, sub_s in enumerate(pm):
                    if (om >> sub_s) & 1:
                        res |= 1 << sig_i
                return res

            if a1.is_stateless and a2.is_stateless and out_a.is_stateless:
                for i in range(dw):
                    if R[i] != {(0, 0): 0}:
                        return None, None, f"deriv[{did}] stateless BITWISE state_map mismatch at layer {i}"
                    m1 = _lift_v(a1.outs[i][0], p1)
                    m2 = _lift_v(a2.outs[i][0], p2)
                    mo = _lift_v(out_a.outs[i][0], po)
                    exp_m = (m1 & m2) if op == "AND" else ((m1 | m2) if op == "OR" else (m1 ^ m2))
                    if mo != exp_m:
                        return None, None, f"deriv[{did}] BITWISE output mask mismatch at layer {i}"
            else:
                for i in range(dw):
                    for (q1, q2), qo in R[i].items():
                        o1, o2, oo = a1.outs[i][q1], a2.outs[i][q2], out_a.outs[i][qo]
                        for sig in range(S):
                            s1 = sig if p1 is None else p1[sig]
                            s2 = sig if p2 is None else p2[sig]
                            so = sig if po is None else po[sig]
                            b1 = (o1 >> s1) & 1
                            b2 = (o2 >> s2) & 1
                            bo = (oo >> so) & 1
                            exp = (b1 & b2) if op == "AND" else ((b1 | b2) if op == "OR" else (b1 ^ b2))
                            if bo != exp:
                                return None, None, f"deriv[{did}] BITWISE output mismatch at layer {i} state {(q1, q2)} sig {sig}"
                            if i < dw - 1:
                                nq1 = a1.nexts[i][q1][s1]
                                nq2 = a2.nexts[i][q2][s2]
                                nqo = out_a.nexts[i][qo][so]
                                if R[i + 1].get((nq1, nq2)) != nqo:
                                    return None, None, f"deriv[{did}] BITWISE transition mismatch at layer {i} state {(q1, q2)} sig {sig}"

        elif kind == "TRUNC":
            src_id = d.get("src")
            dw = d.get("width")
            smap = d.get("state_map")
            if not _is_int(src_id) or src_id not in verified_atom_ids:
                return None, None, f"deriv[{did}] TRUNC unverified src {_fmt_int(src_id)}"
            sa = atoms[src_id]
            if not _is_int(dw) or dw != out_a.width or not (1 <= dw <= sa.width):
                return None, None, f"deriv[{did}] TRUNC invalid width"
            if not isinstance(smap, list) or len(smap) != dw:
                return None, None, f"deriv[{did}] TRUNC state_map length mismatch"
            R_tr: List[Dict[int, int]] = []
            for i, layer_entries in enumerate(smap):
                if not isinstance(layer_entries, list) or not layer_entries:
                    return None, None, f"deriv[{did}] empty TRUNC layer {i}"
                mp_tr: Dict[int, int] = {}
                for ent in layer_entries:
                    if not isinstance(ent, list) or len(ent) != 2 or not all(_is_int(x) for x in ent):
                        return None, None, f"deriv[{did}] malformed TRUNC entry"
                    qs, qo = ent
                    if not (0 <= qs < len(sa.outs[i]) and 0 <= qo < len(out_a.outs[i])):
                        return None, None, f"deriv[{did}] TRUNC state index out of bounds"
                    if qs in mp_tr and mp_tr[qs] != qo:
                        return None, None, f"deriv[{did}] conflicting TRUNC bisimulation"
                    mp_tr[qs] = qo
                R_tr.append(mp_tr)
            if R_tr[0].get(0) != 0:
                return None, None, f"deriv[{did}] TRUNC initial state 0->0 missing"
            U = tuple(sorted(set(sa.streams) | set(out_a.streams)))
            if len(U) > MAX_STREAM_VARS:
                return None, None, f"[STREAM_VARS] deriv[{did}] TRUNC union streams {len(U)} exceeds {MAX_STREAM_VARS}"
            S = 1 << len(U)
            ps = _proj_table(sa.streams, U)
            po = _proj_table(out_a.streams, U)
            for i in range(dw):
                for qs, qo in R_tr[i].items():
                    os_, oo = sa.outs[i][qs], out_a.outs[i][qo]
                    for sig in range(S):
                        ss, so = ps[sig], po[sig]
                        if ((os_ >> ss) & 1) != ((oo >> so) & 1):
                            return None, None, f"deriv[{did}] TRUNC output mismatch at layer {i}"
                        if i < dw - 1:
                            nqs = sa.nexts[i][qs][ss]
                            nqo = out_a.nexts[i][qo][so]
                            if R_tr[i + 1].get(nqs) != nqo:
                                return None, None, f"deriv[{did}] TRUNC transition mismatch at layer {i}"

        elif kind == "SHL_CONST":
            src_id = d.get("src")
            shift = d.get("shift")
            dw = d.get("width")
            smap = d.get("state_map")
            if not _is_int(src_id) or src_id not in verified_atom_ids:
                return None, None, f"deriv[{did}] SHL_CONST unverified src {_fmt_int(src_id)}"
            sa = atoms[src_id]
            if not _is_int(shift) or not _is_int(dw) or dw != out_a.width or not (0 < shift < dw):
                return None, None, f"deriv[{did}] SHL_CONST bad shift/width"
            eff_w = dw - shift
            if sa.width < eff_w:
                return None, None, f"deriv[{did}] SHL_CONST src width < target_w - shift"
            if not isinstance(smap, list) or len(smap) != dw:
                return None, None, f"deriv[{did}] SHL_CONST state_map length mismatch"
            R_sh: List[Dict[Tuple[int, int], int]] = []
            for i, layer_entries in enumerate(smap):
                if not isinstance(layer_entries, list) or not layer_entries:
                    return None, None, f"deriv[{did}] empty SHL_CONST layer {i}"
                mp_sh: Dict[Tuple[int, int], int] = {}
                for ent in layer_entries:
                    if not isinstance(ent, list) or len(ent) != 3 or not all(_is_int(x) for x in ent):
                        return None, None, f"deriv[{did}] malformed SHL_CONST entry"
                    qb, buf, qo = ent
                    if i < eff_w:
                        if not (0 <= qb < len(sa.outs[i])):
                            return None, None, f"deriv[{did}] SHL_CONST qb out of bounds at layer {i}"
                    else:
                        if qb != -1:
                            return None, None, f"deriv[{did}] SHL_CONST qb must be -1 when i >= eff_w"
                    if buf < 0 or not (0 <= qo < len(out_a.outs[i])):
                        return None, None, f"deriv[{did}] SHL_CONST buf/qo out of bounds"
                    if (qb, buf) in mp_sh and mp_sh[(qb, buf)] != qo:
                        return None, None, f"deriv[{did}] conflicting SHL_CONST bisimulation"
                    mp_sh[(qb, buf)] = qo
                R_sh.append(mp_sh)
            if R_sh[0].get((0, 0)) != 0:
                return None, None, f"deriv[{did}] SHL_CONST initial state (0,0)->0 missing"

            U = tuple(sorted(set(sa.streams) | set(out_a.streams)))
            if len(U) > MAX_STREAM_VARS:
                return None, None, f"[STREAM_VARS] deriv[{did}] SHL_CONST union streams {len(U)} exceeds {MAX_STREAM_VARS}"
            S = 1 << len(U)
            ps = _proj_table(sa.streams, U)
            po = _proj_table(out_a.streams, U)
            for i in range(dw):
                pushed = min(i, eff_w)
                rem_after_pop = pushed - max(0, i + 1 - shift)
                for (qb, buf), qo in R_sh[i].items():
                    if i < shift:
                        exp_bit = 0
                        popped = buf
                    else:
                        exp_bit = buf & 1
                        popped = buf >> 1
                    oo = out_a.outs[i][qo]
                    for sig in range(S):
                        ss, so = ps[sig], po[sig]
                        if ((oo >> so) & 1) != exp_bit:
                            return None, None, f"deriv[{did}] SHL_CONST output mismatch at layer {i}"
                        if i < dw - 1:
                            if i < eff_w:
                                bit_in = (sa.outs[i][qb] >> ss) & 1
                                nbuf = popped | (bit_in << rem_after_pop)
                                nqb = sa.nexts[i][qb][ss] if i < eff_w - 1 else -1
                            else:
                                nbuf = popped
                                nqb = -1
                            nqo = out_a.nexts[i][qo][so]
                            if R_sh[i + 1].get((nqb, nbuf)) != nqo:
                                return None, None, f"deriv[{did}] SHL_CONST transition mismatch at layer {i}"

        elif kind == "CARRY_DET":
            dw = d.get("width")
            K = d.get("K")
            terms = d.get("terms")
            sf_pos = d.get("stateful_pos")
            smap = d.get("state_map")
            if not _is_int(dw) or dw != out_a.width:
                return None, None, f"deriv[{did}] CARRY_DET width mismatch"
            mask = (1 << dw) - 1
            if not _is_int(K) or not (0 <= K <= mask):
                return None, None, f"deriv[{did}] CARRY_DET K out of range"
            if not isinstance(terms, list) or not terms or not isinstance(sf_pos, list):
                return None, None, f"deriv[{did}] CARRY_DET invalid terms/stateful_pos"

            in_atoms: List[VerifiedAtom] = []
            in_coeffs: List[int] = []
            for ent in terms:
                if not isinstance(ent, list) or len(ent) != 2 or not all(_is_int(x) for x in ent):
                    return None, None, f"deriv[{did}] CARRY_DET malformed term"
                taid, tc = ent
                if taid not in verified_atom_ids or not (0 <= tc <= mask):
                    return None, None, f"deriv[{did}] CARRY_DET unverified atom or bad coeff"
                if atoms[taid].width != dw:
                    return None, None, f"deriv[{did}] CARRY_DET term atom width mismatch"
                in_atoms.append(atoms[taid])
                in_coeffs.append(tc)

            expected_sf = [j for j, at in enumerate(in_atoms) if not at.is_stateless]
            if not all(_is_int(x) for x in sf_pos) or sf_pos != expected_sf:
                return None, None, f"deriv[{did}] CARRY_DET stateful_pos mismatch"
            sl_pos = [j for j, at in enumerate(in_atoms) if at.is_stateless]

            if not isinstance(smap, list) or len(smap) != dw:
                return None, None, f"deriv[{did}] CARRY_DET state_map length mismatch"

            R_cd: List[Dict[Tuple[Tuple[int, ...], int], int]] = []
            for i, layer_entries in enumerate(smap):
                if not isinstance(layer_entries, list) or not layer_entries:
                    return None, None, f"deriv[{did}] empty CARRY_DET layer {i}"
                c_limit = 1 << (dw - i)
                mp_cd: Dict[Tuple[Tuple[int, ...], int], int] = {}
                for ent in layer_entries:
                    if not isinstance(ent, list) or len(ent) != 3:
                        return None, None, f"deriv[{did}] malformed CARRY_DET entry"
                    qt_raw, carry, qo = ent
                    if not isinstance(qt_raw, list) or len(qt_raw) != len(sf_pos) or not _is_int(carry) or not _is_int(qo):
                        return None, None, f"deriv[{did}] bad CARRY_DET tuple/carry/qo"
                    if not (0 <= carry < c_limit) or not (0 <= qo < len(out_a.outs[i])):
                        return None, None, f"deriv[{did}] CARRY_DET carry or qo out of range at layer {i}"
                    for pos_k, j in enumerate(sf_pos):
                        if not _is_int(qt_raw[pos_k]) or not (0 <= qt_raw[pos_k] < len(in_atoms[j].outs[i])):
                            return None, None, f"deriv[{did}] CARRY_DET input state out of range"
                    key_st = (tuple(qt_raw), carry)
                    if key_st in mp_cd and mp_cd[key_st] != qo:
                        return None, None, f"deriv[{did}] conflicting CARRY_DET bisimulation"
                    mp_cd[key_st] = qo
                R_cd.append(mp_cd)

            init_key = ((0,) * len(sf_pos), 0)
            if R_cd[0].get(init_key) != 0:
                return None, None, f"deriv[{did}] CARRY_DET initial state missing"

            U_set = set(out_a.streams)
            for at in in_atoms:
                U_set.update(at.streams)
            U = tuple(sorted(U_set))
            if len(U) > MAX_STREAM_VARS:
                return None, None, f"[STREAM_VARS] deriv[{did}] CARRY_DET union streams {len(U)} exceeds {MAX_STREAM_VARS}"
            S = 1 << len(U)
            p_in = [_proj_table(at.streams, U) for at in in_atoms]
            p_out = _proj_table(out_a.streams, U)

            for i in range(dw):
                mod_i_mask = (1 << (dw - i)) - 1
                next_c_mask = (1 << (dw - i - 1)) - 1 if i < dw - 1 else 0
                ki = (K >> i) & 1
                base_sum = [ki] * S
                for j in sl_pos:
                    cj = in_coeffs[j] & mod_i_mask
                    om = in_atoms[j].outs[i][0]
                    pj = p_in[j]
                    for sig in range(S):
                        if (om >> pj[sig]) & 1:
                            base_sum[sig] += cj
                for (q_tup, carry), qo in R_cd[i].items():
                    oo = out_a.outs[i][qo]
                    for sig in range(S):
                        tot = carry + base_sum[sig]
                        for pos_k, j in enumerate(sf_pos):
                            if (in_atoms[j].outs[i][q_tup[pos_k]] >> p_in[j][sig]) & 1:
                                tot += in_coeffs[j] & mod_i_mask
                        if (tot & 1) != ((oo >> p_out[sig]) & 1):
                            return None, None, f"deriv[{did}] CARRY_DET output bit mismatch at layer {i}"
                        if i < dw - 1:
                            c_next = (tot >> 1) & next_c_mask
                            nq_tup = tuple(in_atoms[j].nexts[i][q_tup[pos_k]][p_in[j][sig]] for pos_k, j in enumerate(sf_pos))
                            nqo = out_a.nexts[i][qo][p_out[sig]]
                            if R_cd[i + 1].get((nq_tup, c_next)) != nqo:
                                return None, None, f"deriv[{did}] CARRY_DET transition mismatch at layer {i}"
        else:
            return None, None, f"deriv[{did}] unknown derivation kind {_fmt_int(kind)}"

        verified_atom_ids.add(aid)
        verified_derivs.append(d)

    if len(verified_atom_ids) != len(atoms):
        return None, None, "Unverified orphan atom present in atoms list"

    return atoms, verified_derivs, None


def _parse_weighted(obj: Any, n_atoms: int, mask: int) -> Tuple[Optional[Tuple[int, Dict[int, int]]], Optional[str]]:
    if not isinstance(obj, dict):
        return None, "weighted must be a dict"
    K = obj.get("K")
    terms = obj.get("terms")
    if not _is_int(K) or not (0 <= K <= mask) or not isinstance(terms, list):
        return None, "weighted invalid K or terms"
    out: Dict[int, int] = {}
    prev_aid = -1
    for ent in terms:
        if not isinstance(ent, list) or len(ent) != 2 or not all(_is_int(x) for x in ent):
            return None, "weighted malformed term"
        aid, c = ent
        if not (0 <= aid < n_atoms) or aid <= prev_aid or not (1 <= c <= mask):
            return None, "weighted invalid atom_id ordering or zero/out-of-range coeff"
        out[aid] = c
        prev_aid = aid
    return (K, out), None


def _w_add(w1: Tuple[int, Dict[int, int]], w2: Tuple[int, Dict[int, int]], mask: int, sign: int = 1) -> Tuple[int, Dict[int, int]]:
    K = (w1[0] + sign * w2[0]) & mask
    t = dict(w1[1])
    for aid, c in w2[1].items():
        nv = (t.get(aid, 0) + sign * c) & mask
        if nv == 0:
            t.pop(aid, None)
        else:
            t[aid] = nv
    return K, t


def _w_scale(w1: Tuple[int, Dict[int, int]], fac: int, mask: int) -> Tuple[int, Dict[int, int]]:
    f = fac & mask
    if f == 0:
        return 0, {}
    K = (w1[0] * f) & mask
    t = {aid: (c * f) & mask for aid, c in w1[1].items() if (c * f) & mask}
    return K, t


def _verify_lowering_proof(
    low: Any,
    child_w: Tuple[int, Dict[int, int]],
    child_bit_atom: Optional[int],
    w: int,
    atoms: List[VerifiedAtom],
    derivs: List[Dict[str, Any]],
) -> Tuple[Optional[int], Optional[str]]:
    """Verify that `low` validly lowers `child_w` (or cached `child_bit_atom`) to `atoms[atom_id]`."""
    if not isinstance(low, dict):
        return None, "lowering proof must be a dict"
    kind = low.get("lowering")
    aid = low.get("atom_id")
    if not _is_int(aid) or not (0 <= aid < len(atoms)) or atoms[aid].width != w:
        return None, f"lowering invalid atom_id {_fmt_int(aid)}"
    mask = (1 << w) - 1
    K, terms = child_w

    if kind == "CACHE":
        if child_bit_atom is None or aid != child_bit_atom:
            return None, "CACHE lowering does not match child's verified bit_atom"
        return aid, None

    if kind == "CONST":
        did = low.get("deriv_id")
        if terms or not _is_int(did) or not (0 <= did < len(derivs)):
            return None, "CONST lowering invalid"
        d = derivs[did]
        if d["kind"] != "CONST" or d["atom_id"] != aid or d["width"] != w or d["val"] != K:
            return None, "CONST lowering derivation mismatch"
        return aid, None

    if kind == "IDENTITY":
        if K != 0 or len(terms) != 1 or terms.get(aid) != 1:
            return None, "IDENTITY lowering mismatch"
        return aid, None

    if kind == "NOT":
        did = low.get("deriv_id")
        if K != mask or len(terms) != 1 or not _is_int(did) or not (0 <= did < len(derivs)):
            return None, "NOT lowering invalid"
        (src_aid, src_c) = next(iter(terms.items()))
        d = derivs[did]
        if src_c != mask or d["kind"] != "NOT" or d["src"] != src_aid or d["atom_id"] != aid:
            return None, "NOT lowering derivation mismatch"
        return aid, None

    if kind == "CARRY_DET":
        did = low.get("deriv_id")
        if not _is_int(did) or not (0 <= did < len(derivs)):
            return None, "CARRY_DET lowering invalid deriv_id"
        d = derivs[did]
        exp_terms = sorted([[a, c] for a, c in terms.items()], key=lambda x: x[0])
        if d["kind"] != "CARRY_DET" or d["width"] != w or d["K"] != K or d["terms"] != exp_terms or d["atom_id"] != aid:
            return None, "CARRY_DET lowering derivation mismatch"
        return aid, None

    if kind in ("FACTOR2_ZERO", "FACTOR2_SHL", "FACTOR2_SHL_ADDK"):
        shift = low.get("shift")
        trunc_dids = low.get("trunc_derivs")
        if not _is_int(shift) or not (0 < shift < w):
            return None, f"{kind} invalid shift"
        if kind == "FACTOR2_SHL" and K != 0:
            return None, "FACTOR2_SHL requires K == 0"
        if not isinstance(trunc_dids, list) or len(trunc_dids) != len(terms):
            return None, f"{kind} trunc_derivs count mismatch"
        eff_w = w - shift
        eff_mask = (1 << eff_w) - 1
        trunc_by_src: Dict[int, int] = {}
        for tdid in trunc_dids:
            if not _is_int(tdid) or not (0 <= tdid < len(derivs)):
                return None, f"{kind} invalid trunc_deriv id"
            td = derivs[tdid]
            if td["kind"] != "TRUNC" or td["width"] != eff_w:
                return None, f"{kind} bad TRUNC derivation"
            trunc_by_src[td["src"]] = td["atom_id"]

        exp_inner_terms: Dict[int, int] = {}
        for src_aid, c in terms.items():
            if (c & ((1 << shift) - 1)) != 0:
                return None, f"{kind} coeff {c} not divisible by 2^{shift}"
            if src_aid not in trunc_by_src:
                return None, f"{kind} missing TRUNC for atom {src_aid}"
            t_aid = trunc_by_src[src_aid]
            c_red = (c >> shift) & eff_mask
            nv = (exp_inner_terms.get(t_aid, 0) + c_red) & eff_mask
            if nv == 0:
                exp_inner_terms.pop(t_aid, None)
            else:
                exp_inner_terms[t_aid] = nv

        if kind == "FACTOR2_ZERO":
            if exp_inner_terms:
                return None, "FACTOR2_ZERO requires truncated inner terms to cancel to 0"
            cdid = low.get("const_deriv")
            if not _is_int(cdid) or not (0 <= cdid < len(derivs)):
                return None, "FACTOR2_ZERO invalid const_deriv"
            cd = derivs[cdid]
            if cd["kind"] != "CONST" or cd["width"] != w or cd["val"] != K or cd["atom_id"] != aid:
                return None, "FACTOR2_ZERO CONST derivation mismatch"
            return aid, None

        inner_did = low.get("inner_deriv")
        shl_did = low.get("shl_deriv")
        if not _is_int(inner_did) or not (0 <= inner_did < len(derivs)):
            return None, f"{kind} invalid inner_deriv"
        ind = derivs[inner_did]
        exp_inner_list = sorted([[a, c] for a, c in exp_inner_terms.items()], key=lambda x: x[0])
        if ind["kind"] != "CARRY_DET" or ind["width"] != eff_w or ind["K"] != 0 or ind["terms"] != exp_inner_list:
            return None, f"{kind} inner CARRY_DET mismatch"

        if not _is_int(shl_did) or not (0 <= shl_did < len(derivs)):
            return None, f"{kind} invalid shl_deriv"
        shd = derivs[shl_did]
        if shd["kind"] != "SHL_CONST" or shd["src"] != ind["atom_id"] or shd["shift"] != shift or shd["width"] != w:
            return None, f"{kind} SHL_CONST mismatch"

        if kind == "FACTOR2_SHL":
            if shd["atom_id"] != aid:
                return None, "FACTOR2_SHL output atom mismatch"
            return aid, None

        addk_did = low.get("addk_deriv")
        if not _is_int(addk_did) or not (0 <= addk_did < len(derivs)):
            return None, "FACTOR2_SHL_ADDK invalid addk_deriv"
        ad = derivs[addk_did]
        if (
            ad["kind"] != "CARRY_DET"
            or ad["width"] != w
            or ad["K"] != K
            or ad["terms"] != [[shd["atom_id"], 1]]
            or ad["atom_id"] != aid
        ):
            return None, "FACTOR2_SHL_ADDK addk CARRY_DET mismatch"
        return aid, None

    return None, f"Unknown lowering kind {_fmt_int(kind)}"


def verify_dag_node_proofs(
    node_map: Dict[int, Dict[str, Any]],
    topo: List[int],
    node_proofs: Any,
    w: int,
    atoms: List[VerifiedAtom],
    derivs: List[Dict[str, Any]],
) -> Tuple[Optional[Tuple[int, Dict[int, int]]], Optional[int], Optional[str]]:
    """Verify per-node WeightedForm & bit-lowering proofs across a validated acyclic DAG."""
    if not isinstance(node_proofs, dict):
        return None, None, "node_proofs must be a dict"
    if len(node_proofs) != len(topo):
        return None, None, "node_proofs count mismatch with DAG nodes"

    mask = (1 << w) - 1
    w_map: Dict[int, Tuple[int, Dict[int, int]]] = {}
    bit_map: Dict[int, int] = {}

    for u in topo:
        np_u = node_proofs.get(str(u))
        if not isinstance(np_u, dict):
            return None, None, f"Missing node_proof for node {u}"
        wu, err = _parse_weighted(np_u.get("weighted"), len(atoms), mask)
        if err or wu is None:
            return None, None, f"Node {u}: {err}"
        nd = node_map[u]
        op = nd["op"]

        if op == "VAR":
            ba = np_u.get("bit_atom")
            did = np_u.get("deriv_id")
            if not (_is_int(ba) and _is_int(did) and 0 <= did < len(derivs)):
                return None, None, f"VAR node {u} missing valid bit_atom/deriv_id"
            d = derivs[did]
            if d["kind"] != "VAR" or d["stream"] != nd["lhs"] or d["width"] != w or d["atom_id"] != ba:
                return None, None, f"VAR node {u} derivation mismatch"
            if wu != (0, {ba: 1}):
                return None, None, f"VAR node {u} weighted mismatch"
            bit_map[u] = ba

        elif op == "CONST":
            c = nd["val"] & mask
            ba = np_u.get("bit_atom")
            did = np_u.get("deriv_id")
            if not (_is_int(ba) and _is_int(did) and 0 <= did < len(derivs)):
                return None, None, f"CONST node {u} missing valid bit_atom/deriv_id"
            d = derivs[did]
            if d["kind"] != "CONST" or d["val"] != c or d["width"] != w or d["atom_id"] != ba:
                return None, None, f"CONST node {u} derivation mismatch"
            if wu != (c, {}):
                return None, None, f"CONST node {u} weighted mismatch"
            bit_map[u] = ba

        elif op == "NEG":
            exp = _w_scale(w_map[nd["lhs"]], -1, mask)
            if wu != exp:
                return None, None, f"NEG node {u} weighted mismatch"

        elif op == "NOT":
            neg_l = _w_scale(w_map[nd["lhs"]], -1, mask)
            exp = _w_add(neg_l, (mask, {}), mask, 1)
            if wu != exp:
                return None, None, f"NOT node {u} weighted mismatch"
            if "bit_atom" in np_u:
                ba = np_u.get("bit_atom")
                did = np_u.get("deriv_id")
                if nd["lhs"] not in bit_map or not (_is_int(ba) and _is_int(did) and 0 <= did < len(derivs)):
                    return None, None, f"NOT node {u} invalid bit_atom/deriv_id"
                d = derivs[did]
                if d["kind"] != "NOT" or d["src"] != bit_map[nd["lhs"]] or d["atom_id"] != ba:
                    return None, None, f"NOT node {u} derivation mismatch"
                bit_map[u] = ba

        elif op == "ADD":
            if wu != _w_add(w_map[nd["lhs"]], w_map[nd["rhs"]], mask, 1):
                return None, None, f"ADD node {u} weighted mismatch"

        elif op == "SUB":
            if wu != _w_add(w_map[nd["lhs"]], w_map[nd["rhs"]], mask, -1):
                return None, None, f"SUB node {u} weighted mismatch"

        elif op == "MUL":
            wl, wr = w_map[nd["lhs"]], w_map[nd["rhs"]]
            if not wl[1]:
                exp = _w_scale(wr, wl[0], mask)
            elif not wr[1]:
                exp = _w_scale(wl, wr[0], mask)
            else:
                return None, None, f"MUL node {u} has two non-constant operands (out of in-fragment class)"
            if wu != exp:
                return None, None, f"MUL node {u} weighted mismatch"

        elif op == "SHL":
            wl, wr = w_map[nd["lhs"]], w_map[nd["rhs"]]
            if wr[1]:
                return None, None, f"[SHIFT_RANGE] SHL node {u} has non-constant shift"
            sv_z = validate_shl_shift_z(eval_cert_dag_const_z(node_map, nd["rhs"], w), w)
            sz_decl = np_u.get("shift_z")
            if not _is_int(sz_decl) or sz_decl != sv_z:
                return None, None, f"SHL node {u} shift_z mismatch"
            exp = (0, {}) if sv_z >= w else _w_scale(wl, 1 << sv_z, mask)
            if wu != exp:
                return None, None, f"SHL node {u} weighted mismatch"

        elif op in ("AND", "OR", "XOR"):
            lhs_aid, err1 = _verify_lowering_proof(
                np_u.get("lhs_bit"), w_map[nd["lhs"]], bit_map.get(nd["lhs"]), w, atoms, derivs
            )
            if err1 or lhs_aid is None:
                return None, None, f"{op} node {u} lhs_bit: {err1}"
            rhs_aid, err2 = _verify_lowering_proof(
                np_u.get("rhs_bit"), w_map[nd["rhs"]], bit_map.get(nd["rhs"]), w, atoms, derivs
            )
            if err2 or rhs_aid is None:
                return None, None, f"{op} node {u} rhs_bit: {err2}"
            ba = np_u.get("bit_atom")
            did = np_u.get("deriv_id")
            if not (_is_int(ba) and _is_int(did) and 0 <= did < len(derivs)):
                return None, None, f"{op} node {u} missing bit_atom/deriv_id"
            d = derivs[did]
            if d["kind"] != "BITWISE" or d["op"] != op or d["lhs"] != lhs_aid or d["rhs"] != rhs_aid or d["atom_id"] != ba:
                return None, None, f"{op} node {u} BITWISE derivation mismatch"
            at = atoms[ba]
            exp = (at.const_val & mask, {}) if at.is_const else (0, {ba: 1})
            if wu != exp:
                return None, None, f"{op} node {u} weighted mismatch"
            bit_map[u] = ba
        else:
            return None, None, f"Unsupported op {op!r} in A6 DAG node {u}"

        w_map[u] = wu

    root = topo[-1]
    return w_map[root], bit_map.get(root), None


def verify_a6_certificate(obf: str, out_expr: str, width: int, cert: Dict[str, Any]) -> VerifyResult:
    """Independently verify a complete A6 carry-automaton + potential-function certificate."""
    if not isinstance(cert, dict):
        return VerifyResult(False, "Certificate must be a JSON object")
    if cert.get("cert_type") != "A6_CARRY_AUTOMATON_POTENTIAL":
        return VerifyResult(False, f"Unexpected cert_type: {_fmt_int(cert.get('cert_type'))}")
    if not _is_int(width) or not (1 <= width <= MAX_WIDTH):
        return VerifyResult(False, f"[WIDTH_LIMIT] Invalid width: {_fmt_int(width)}")
    if not _is_int(cert.get("width")) or cert.get("width") != width:
        return VerifyResult(False, f"Width mismatch: cert={_fmt_int(cert.get('width'))} expected={width}")

    var_names = cert.get("var_names")
    if not isinstance(var_names, list) or not all(isinstance(v, str) for v in var_names) or var_names != sorted(set(var_names)):
        return VerifyResult(False, "Invalid var_names")

    try:
        g1 = parse_standalone(obf, width)
        g2 = parse_standalone(out_expr, width)
    except (StandaloneParseError, VerifierLimitError) as exc:
        return VerifyResult(False, f"Expression parse error: {exc}")

    expected_vars = sorted(g1.var_set | g2.var_set)
    if var_names != expected_vars:
        return VerifyResult(False, f"var_names {var_names} != parsed vars {expected_vars}")

    nm1, topo1, err = parse_cert_dag_and_match(cert.get("dag1"), var_names, g1, width)
    if err or nm1 is None or topo1 is None:
        return VerifyResult(False, f"dag1 check failed: {err}")
    nm2, topo2, err = parse_cert_dag_and_match(cert.get("dag2"), var_names, g2, width)
    if err or nm2 is None or topo2 is None:
        return VerifyResult(False, f"dag2 check failed: {err}")

    atoms, derivs, err = verify_atoms_and_derivations(cert.get("atoms"), cert.get("derivations"), len(var_names), width)
    if err or atoms is None or derivs is None:
        return VerifyResult(False, f"Atom/derivation check failed: {err}")

    w1, _, err = verify_dag_node_proofs(nm1, topo1, cert.get("node_proofs_1"), width, atoms, derivs)
    if err or w1 is None:
        return VerifyResult(False, f"node_proofs_1 failed: {err}")
    w2, _, err = verify_dag_node_proofs(nm2, topo2, cert.get("node_proofs_2"), width, atoms, derivs)
    if err or w2 is None:
        return VerifyResult(False, f"node_proofs_2 failed: {err}")

    mask = (1 << width) - 1
    diff_w, err = _parse_weighted(cert.get("diff_weighted"), len(atoms), mask)
    if err or diff_w is None:
        return VerifyResult(False, f"diff_weighted invalid: {err}")
    exp_diff = _w_add(w1, w2, mask, -1)
    if diff_w != exp_diff:
        return VerifyResult(False, "diff_weighted != W(obf) - W(out) mod 2^w")

    pot = cert.get("potential")
    if not isinstance(pot, dict):
        return VerifyResult(False, "potential must be a dict")
    if not _is_int(pot.get("K")) or pot.get("K") != diff_w[0]:
        return VerifyResult(False, "potential.K mismatch")
    exp_terms = sorted([[a, c] for a, c in diff_w[1].items()], key=lambda x: x[0])
    pot_terms = pot.get("terms")
    if (
        not isinstance(pot_terms, list)
        or any(not isinstance(e, list) or len(e) != 2 or not all(_is_int(x) for x in e) for e in pot_terms)
        or pot_terms != exp_terms
    ):
        return VerifyResult(False, "potential.terms mismatch")

    term_atoms = [atoms[a] for a, _ in exp_terms]
    term_coeffs = [c for _, c in exp_terms]
    exp_streams = sorted({s for at in term_atoms for s in at.streams})
    if len(exp_streams) > MAX_STREAM_VARS:
        return VerifyResult(False, f"[STREAM_VARS] potential.streams count {len(exp_streams)} exceeds {MAX_STREAM_VARS}")
    pot_streams = pot.get("streams")
    if not isinstance(pot_streams, list) or not all(_is_int(x) for x in pot_streams) or pot_streams != exp_streams:
        return VerifyResult(False, "potential.streams mismatch")
    exp_sf = [j for j, at in enumerate(term_atoms) if not at.is_stateless]
    pot_sf = pot.get("stateful_pos")
    if not isinstance(pot_sf, list) or not all(_is_int(x) for x in pot_sf) or pot_sf != exp_sf:
        return VerifyResult(False, "potential.stateful_pos mismatch")
    sl_pos = [j for j, at in enumerate(term_atoms) if at.is_stateless]

    layers_raw = pot.get("layers")
    U_raw = pot.get("U")
    if not isinstance(layers_raw, list) or len(layers_raw) != width:
        return VerifyResult(False, "potential.layers length mismatch")
    if not isinstance(U_raw, list) or len(U_raw) != width:
        return VerifyResult(False, "potential.U length mismatch")

    layer_maps: List[Dict[Tuple[int, ...], int]] = []
    layers_tuples: List[List[Tuple[int, ...]]] = []
    U_clean: List[List[int]] = []

    for i in range(width):
        lr = layers_raw[i]
        ur = U_raw[i]
        if not isinstance(lr, list) or not isinstance(ur, list) or len(lr) == 0 or len(lr) != len(ur):
            return VerifyResult(False, f"potential layer {i} size mismatch")
        mod_limit = 1 << (width - i)
        lmap: Dict[Tuple[int, ...], int] = {}
        ltups: List[Tuple[int, ...]] = []
        uvec: List[int] = []
        for q_idx, (qt, uv) in enumerate(zip(lr, ur)):
            if not isinstance(qt, list) or len(qt) != len(exp_sf):
                return VerifyResult(False, f"potential state tuple malformed at layer {i}")
            for pos_k, j in enumerate(exp_sf):
                if not _is_int(qt[pos_k]) or not (0 <= qt[pos_k] < len(term_atoms[j].outs[i])):
                    return VerifyResult(False, f"potential state index out of bounds at layer {i}")
            if not _is_int(uv) or not (0 <= uv < mod_limit):
                return VerifyResult(False, f"potential U[{i}][{q_idx}] out of range [0, 2^(w-i))")
            tup = tuple(qt)
            if tup in lmap:
                return VerifyResult(False, f"duplicate state tuple in potential layer {i}")
            lmap[tup] = q_idx
            ltups.append(tup)
            uvec.append(uv)
        layer_maps.append(lmap)
        layers_tuples.append(ltups)
        U_clean.append(uvec)

    init_tup = (0,) * len(exp_sf)
    if layer_maps[0].get(init_tup) != 0:
        return VerifyResult(False, "potential layer 0 must have initial state tuple at index 0")

    streams_t = tuple(exp_streams)
    S = 1 << len(streams_t)
    p_term = [_proj_table(at.streams, streams_t) for at in term_atoms]

    for i in range(width):
        mod_mask = (1 << (width - i)) - 1
        g_sl = [0] * S
        for j in sl_pos:
            c = term_coeffs[j] & mod_mask
            om = term_atoms[j].outs[i][0]
            pj = p_term[j]
            for sig in range(S):
                if (om >> pj[sig]) & 1:
                    g_sl[sig] = (g_sl[sig] + c) & mod_mask

        for q_idx, qt in enumerate(layers_tuples[i]):
            u_cur = U_clean[i][q_idx]
            for sig in range(S):
                g_val = g_sl[sig]
                for pos_k, j in enumerate(exp_sf):
                    if (term_atoms[j].outs[i][qt[pos_k]] >> p_term[j][sig]) & 1:
                        g_val = (g_val + term_coeffs[j]) & mod_mask
                if i < width - 1:
                    nq_tup = tuple(term_atoms[j].nexts[i][qt[pos_k]][p_term[j][sig]] for pos_k, j in enumerate(exp_sf))
                    nq_idx = layer_maps[i + 1].get(nq_tup)
                    if nq_idx is None:
                        return VerifyResult(False, f"potential state closure broken at layer {i} state {qt} sig {sig}")
                    u_next = U_clean[i + 1][nq_idx]
                else:
                    u_next = 0
                rhs_val = (g_val + (u_next << 1)) & mod_mask
                if u_cur != rhs_val:
                    return VerifyResult(
                        False, f"potential recurrence failed at layer {i} state {qt} sig {sig}: {u_cur} != {rhs_val}"
                    )

    if ((diff_w[0] + U_clean[0][0]) & mask) != 0:
        return VerifyResult(False, "Final potential identity failed: (K + U[0][0]) mod 2^w != 0")

    return VerifyResult(True, None)


# ---------------------------------------------------------------------------
# Section 3: Rule 1 Minterm-Polynomial Certificate Verifier (Syntactic & Atom-Simp)
# ---------------------------------------------------------------------------

Poly = Dict[Tuple[int, ...], int]


def _poly_add(p1: Poly, p2: Poly, mask: int, sign: int = 1, cap: int = POLY_CAP) -> Poly:
    out = dict(p1)
    for mon, c in p2.items():
        nv = (out.get(mon, 0) + sign * c) & mask
        if nv == 0:
            out.pop(mon, None)
        else:
            out[mon] = nv
    if len(out) > cap:
        raise VerifierLimitError(f"[POLY_CAP] Rule 1 polynomial term cap ({cap}) exceeded")
    return out


def _poly_scale(p: Poly, fac: int, mask: int) -> Poly:
    f = fac & mask
    if f == 0:
        return {}
    return {m: (c * f) & mask for m, c in p.items() if (c * f) & mask}


def _poly_mul(p1: Poly, p2: Poly, mask: int, cap: int = POLY_CAP) -> Poly:
    if not p1 or not p2:
        return {}
    out: Poly = {}
    for m1, c1 in p1.items():
        for m2, c2 in p2.items():
            if len(m1) + len(m2) > MAX_MONOMIAL_EXP:
                raise VerifierLimitError(
                    f"[EXP_LIMIT] Rule 1 multiset monomial degree exceeds {MAX_MONOMIAL_EXP}"
                )
            mon = tuple(sorted(m1 + m2))
            nv = (out.get(mon, 0) + c1 * c2) & mask
            if nv == 0:
                out.pop(mon, None)
            else:
                out[mon] = nv
                if len(out) > cap:
                    raise VerifierLimitError(f"[POLY_CAP] Rule 1 polynomial term cap ({cap}) exceeded")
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


def _outer_nodes(g: ParsedGraph, width: int) -> Set[int]:
    outer: Set[int] = set()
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
            validate_shl_shift_z(eval_const_graph_z(g, nd.rhs, width), width)
            stk.append(nd.lhs)
    return outer


def _tt_to_minterm_poly(tt: Tuple[int, ...], mask: int) -> Tuple[Poly, Set[int]]:
    S = len(tt)
    b0 = tt[0]
    p: Poly = {}
    used: Set[int] = set()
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
        if not isinstance(mon_raw, list):
            return None, "malformed monomial"
        if len(mon_raw) > MAX_MONOMIAL_EXP:
            return None, f"[EXP_LIMIT] monomial length {len(mon_raw)} exceeds {MAX_MONOMIAL_EXP}"
        if not all(_is_int(m) and m >= 0 for m in mon_raw):
            return None, "malformed monomial"
        if not _is_int(c) or not (1 <= c <= mask):
            return None, "invalid poly coefficient"
        mon = tuple(mon_raw)
        if mon != tuple(sorted(mon)) or mon in out:
            return None, "unsorted or duplicate monomial in poly"
        out[mon] = c
    return out, None


def _verify_minterm_basis(raw_basis: Any, var_names: Sequence[str], S: int) -> Tuple[Optional[Set[int]], Optional[str]]:
    if not isinstance(raw_basis, list):
        return None, "minterm_basis must be a list"
    sigs: Set[int] = set()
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
            return None, "minterm_basis invalid sig/sym_id"
        if form != _minterm_formula(sig, var_names):
            return None, f"minterm_basis formula mismatch for sig={sig}"
        sigs.add(sig)
        prev_sig = sig
    return sigs, None


def _verify_rule1_syntactic(obf: str, out_expr: str, width: int, cert: Dict[str, Any]) -> VerifyResult:
    if not _is_int(width) or not (1 <= width <= MAX_WIDTH):
        return VerifyResult(False, f"[WIDTH_LIMIT] Invalid width: {_fmt_int(width)}")
    if not _is_int(cert.get("width")) or cert.get("width") != width:
        return VerifyResult(False, "Width mismatch")
    var_names = cert.get("var_names")
    if not isinstance(var_names, list) or not all(isinstance(v, str) for v in var_names) or var_names != sorted(set(var_names)):
        return VerifyResult(False, "Invalid var_names")
    if cert.get("expanded_poly") != []:
        return VerifyResult(False, "expanded_poly must be empty (zero polynomial)")

    try:
        g1 = parse_standalone(obf, width)
        g2 = parse_standalone(out_expr, width)
    except (StandaloneParseError, VerifierLimitError) as exc:
        return VerifyResult(False, f"Parse error: {exc}")

    if var_names != sorted(g1.var_set | g2.var_set):
        return VerifyResult(False, "var_names != parsed variables")

    t = len(var_names)
    if t > MAX_STREAM_VARS:
        return VerifyResult(False, f"[STREAM_VARS] Too many variables ({t}) for Rule 1 minterm basis")
    S = 1 << t
    mask = (1 << width) - 1
    var_to_idx = {nm: i for i, nm in enumerate(var_names)}

    declared_sigs, err = _verify_minterm_basis(cert.get("minterm_basis"), var_names, S)
    if err or declared_sigs is None:
        return VerifyResult(False, f"minterm_basis invalid: {err}")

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
            go = parse_standalone(expr_s, width)
        except (StandaloneParseError, VerifierLimitError) as exc:
            return VerifyResult(False, f"opaque_atoms[{idx}] parse failed: {exc}")
        if not go.var_set.issubset(set(var_names)):
            return VerifyResult(False, f"opaque_atoms[{idx}] unknown variable")
        ck = canonical_ast_key(go, go.root, interner=interner)
        if ck in opaque_key_to_sid:
            return VerifyResult(False, f"opaque_atoms[{idx}] duplicate AST")
        opaque_key_to_sid[ck] = sid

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
            ga = parse_standalone(ent["expr"], width)
        except (StandaloneParseError, VerifierLimitError) as exc:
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

    used_sigs_actual: Set[int] = set()
    used_opaque_sids: Set[int] = set()

    def expand_graph(g: ParsedGraph) -> Tuple[Optional[Poly], Optional[str]]:
        tts = _pure_bool_tts(g, var_to_idx, width, t)
        outer = _outer_nodes(g, width)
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
                sv = validate_shl_shift_z(eval_const_graph_z(g, nd.rhs, width), width)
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
    except (StandaloneParseError, VerifierLimitError) as exc:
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
    if not _is_int(width) or not (1 <= width <= MAX_WIDTH):
        return VerifyResult(False, f"[WIDTH_LIMIT] Invalid width: {_fmt_int(width)}")
    if not _is_int(cert.get("width")) or cert.get("width") != width:
        return VerifyResult(False, "Width mismatch")
    var_names = cert.get("var_names")
    if not isinstance(var_names, list) or not all(isinstance(v, str) for v in var_names) or var_names != sorted(set(var_names)):
        return VerifyResult(False, "Invalid var_names")
    if cert.get("expanded_poly") != []:
        return VerifyResult(False, "expanded_poly must be empty (zero polynomial)")

    try:
        g1 = parse_standalone(obf, width)
        g2 = parse_standalone(out_expr, width)
    except (StandaloneParseError, VerifierLimitError) as exc:
        return VerifyResult(False, f"Parse error: {exc}")

    if var_names != sorted(g1.var_set | g2.var_set):
        return VerifyResult(False, "var_names != parsed variables")

    t = len(var_names)
    if t > MAX_STREAM_VARS:
        return VerifyResult(False, f"[STREAM_VARS] Too many variables ({t}) for Rule 1 minterm basis")
    S = 1 << t
    mask = (1 << width) - 1
    var_to_idx = {nm: i for i, nm in enumerate(var_names)}

    declared_sigs, err = _verify_minterm_basis(cert.get("minterm_basis"), var_names, S)
    if err or declared_sigs is None:
        return VerifyResult(False, f"minterm_basis invalid: {err}")

    atoms, derivs, err = verify_atoms_and_derivations(cert.get("atoms"), cert.get("derivations"), t, width)
    if err or atoms is None or derivs is None:
        return VerifyResult(False, f"Embedded atom/derivation verification failed: {err}")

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

    simp_raw = cert.get("simplified_subtrees")
    if not isinstance(simp_raw, list):
        return VerifyResult(False, "simplified_subtrees must be a list")
    interner = CanonicalAstInterner()
    simp_key_to_poly: Dict[int, Tuple[Poly, Set[int]]] = {}
    for idx, ent in enumerate(simp_raw):
        if not isinstance(ent, dict) or not isinstance(ent.get("expr"), str):
            return VerifyResult(False, f"simplified_subtrees[{idx}] malformed")
        try:
            gs = parse_standalone(ent["expr"], width)
        except (StandaloneParseError, VerifierLimitError) as exc:
            return VerifyResult(False, f"simplified_subtrees[{idx}] parse failed: {exc}")
        if not gs.var_set.issubset(set(var_names)):
            return VerifyResult(False, f"simplified_subtrees[{idx}] unknown variable")
        nm_s, topo_s, err = parse_cert_dag_and_match(ent.get("subdag"), var_names, gs, width)
        if err or nm_s is None or topo_s is None:
            return VerifyResult(False, f"simplified_subtrees[{idx}] subdag mismatch: {err}")
        _, root_ba, err = verify_dag_node_proofs(nm_s, topo_s, ent.get("node_proofs"), width, atoms, derivs)
        if err or root_ba is None:
            return VerifyResult(False, f"simplified_subtrees[{idx}] node_proofs failed: {err}")
        res_aid = ent.get("result_atom_id")
        if not _is_int(res_aid) or res_aid != root_ba:
            return VerifyResult(False, f"simplified_subtrees[{idx}] result_atom_id != verified root bit_atom")
        at = atoms[res_aid]
        used_sub: Set[int] = set()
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
            return VerifyResult(False, f"simplified_subtrees[{idx}] poly does not match verified BitMachine: {err}")
        ck = canonical_ast_key(gs, gs.root, interner=interner)
        if ck in simp_key_to_poly:
            return VerifyResult(False, f"simplified_subtrees[{idx}] duplicate subtree AST")
        simp_key_to_poly[ck] = (true_p, used_sub)

    used_sigs_actual: Set[int] = set()
    used_simp_keys: Set[int] = set()

    def expand_graph(g: ParsedGraph) -> Tuple[Optional[Poly], Optional[str]]:
        tts = _pure_bool_tts(g, var_to_idx, width, t)
        outer = _outer_nodes(g, width)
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
                sv = validate_shl_shift_z(eval_const_graph_z(g, nd.rhs, width), width)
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
    except (StandaloneParseError, VerifierLimitError) as exc:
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
    return VerifyResult(False, f"Unexpected Rule 1 cert_type: {_fmt_int(ct)}")


# ---------------------------------------------------------------------------
# Section 4: Rule 2 Multivariate Falling-Factorial Certificate Verifier
# ---------------------------------------------------------------------------

ExpPoly = Dict[Tuple[int, ...], int]

_STIRLING_CACHE_LIMIT = 128
_STIRLING_SMALL: List[Tuple[int, ...]] = [(1,)]


def _v2_int(n: int) -> int:
    assert n > 0
    return (n & -n).bit_length() - 1


def _v2_fact(k: int) -> int:
    assert k >= 0
    return k - k.bit_count()


def _stirling2_row(n: int) -> Sequence[int]:
    """Iterative exact Stirling numbers S(n, 0..n) with bounded small-row cache (zero recursion)."""
    if n < 0 or n > MAX_MONOMIAL_EXP:
        raise VerifierLimitError(f"[EXP_LIMIT] Stirling degree {_fmt_int(n)} exceeds {MAX_MONOMIAL_EXP}")
    target_cache = min(n, _STIRLING_CACHE_LIMIT)
    while len(_STIRLING_SMALL) <= target_cache:
        m = len(_STIRLING_SMALL)
        prev = _STIRLING_SMALL[m - 1]
        cur = [0] * (m + 1)
        for k in range(1, m):
            cur[k] = prev[k - 1] + k * prev[k]
        cur[m] = 1
        _STIRLING_SMALL.append(tuple(cur))
    if n <= _STIRLING_CACHE_LIMIT:
        return _STIRLING_SMALL[n]
    row = list(_STIRLING_SMALL[_STIRLING_CACHE_LIMIT])
    for m in range(_STIRLING_CACHE_LIMIT + 1, n + 1):
        nxt = [0] * (m + 1)
        for k in range(1, m):
            nxt[k] = row[k - 1] + k * row[k]
        nxt[m] = 1
        row = nxt
    return row


def _ep_add(p1: ExpPoly, p2: ExpPoly, mask: int, sign: int = 1, cap: int = POLY_CAP) -> ExpPoly:
    out = dict(p1)
    for e, c in p2.items():
        nv = (out.get(e, 0) + sign * c) & mask
        if nv == 0:
            out.pop(e, None)
        else:
            out[e] = nv
    if len(out) > cap:
        raise VerifierLimitError(f"[POLY_CAP] Rule 2 polynomial term cap ({cap}) exceeded")
    return out


def _ep_scale(p: ExpPoly, fac: int, mask: int) -> ExpPoly:
    f = fac & mask
    if f == 0:
        return {}
    return {e: (c * f) & mask for e, c in p.items() if (c * f) & mask}


def _ep_mul(p1: ExpPoly, p2: ExpPoly, mask: int, cap: int = POLY_CAP) -> ExpPoly:
    if not p1 or not p2:
        return {}
    out: ExpPoly = {}
    for e1, c1 in p1.items():
        for e2, c2 in p2.items():
            ek = tuple(a + b for a, b in zip(e1, e2))
            for exp_v in ek:
                if exp_v > MAX_MONOMIAL_EXP:
                    raise VerifierLimitError(
                        f"[EXP_LIMIT] Monomial exponent {exp_v} exceeds {MAX_MONOMIAL_EXP}"
                    )
            nv = (out.get(ek, 0) + c1 * c2) & mask
            if nv == 0:
                out.pop(ek, None)
            else:
                out[ek] = nv
                if len(out) > cap:
                    raise VerifierLimitError(f"[POLY_CAP] Rule 2 polynomial term cap ({cap}) exceeded")
    return out


def _graph_to_power_poly(g: ParsedGraph, var_to_idx: Dict[str, int], w: int) -> Tuple[Optional[ExpPoly], Optional[str]]:
    mask = (1 << w) - 1
    nv = len(var_to_idx)
    zk = (0,) * nv
    memo: Dict[int, ExpPoly] = {}
    for u in g.reachable():
        nd = g.nodes[u]
        op = nd.op
        if op == "CONST":
            v = nd.val & mask
            memo[u] = {} if v == 0 else {zk: v}
        elif op == "VAR":
            k = [0] * nv
            k[var_to_idx[nd.var_name]] = 1
            memo[u] = {tuple(k): 1}
        elif op == "NEG":
            memo[u] = _ep_scale(memo[nd.lhs], -1, mask)
        elif op == "NOT":
            memo[u] = _ep_add(_ep_scale(memo[nd.lhs], -1, mask), {zk: mask}, mask, 1)
        elif op == "ADD":
            memo[u] = _ep_add(memo[nd.lhs], memo[nd.rhs], mask, 1)
        elif op == "SUB":
            memo[u] = _ep_add(memo[nd.lhs], memo[nd.rhs], mask, -1)
        elif op == "MUL":
            memo[u] = _ep_mul(memo[nd.lhs], memo[nd.rhs], mask)
        elif op == "SHL":
            sv = validate_shl_shift_z(eval_const_graph_z(g, nd.rhs, w), w)
            memo[u] = {} if sv >= w else _ep_scale(memo[nd.lhs], 1 << sv, mask)
        else:
            return None, f"Non-polynomial operator {op}"
    return memo[g.root], None


def _power_to_ff_exact(poly: ExpPoly, nv: int, w: int, cap: int = POLY_CAP) -> ExpPoly:
    """Iteratively convert power-monomial polynomial into falling-factorial basis mod 2^w (zero recursion)."""
    mask = (1 << w) - 1
    zk = (0,) * nv
    ff_out: ExpPoly = {}
    for exps, coeff in poly.items():
        c = coeff & mask
        if c == 0:
            continue
        active = [(i, exps[i]) for i in range(nv) if exps[i] > 0]
        if not active:
            nv_c = (ff_out.get(zk, 0) + c) & mask
            if nv_c == 0:
                ff_out.pop(zk, None)
            else:
                ff_out[zk] = nv_c
                if len(ff_out) > cap:
                    raise VerifierLimitError(f"[POLY_CAP] Rule 2 falling-factorial cap ({cap}) exceeded")
            continue

        n_act = len(active)
        choices: List[List[Tuple[int, int]]] = []
        vanishes = False
        for _, ei in active:
            srow = _stirling2_row(ei)
            nz = [(ki, srow[ki] & mask) for ki in range(1, ei + 1) if (srow[ki] & mask) != 0]
            if not nz:
                vanishes = True
                break
            choices.append(nz)
        if vanishes:
            continue

        cur = [0] * nv
        pos_stack = [0] * n_act
        acc_stack = [0] * (n_act + 1)
        acc_stack[0] = c
        depth = 0

        while depth >= 0:
            if depth == n_act:
                key = tuple(cur)
                nv_c = (ff_out.get(key, 0) + acc_stack[depth]) & mask
                if nv_c == 0:
                    ff_out.pop(key, None)
                else:
                    ff_out[key] = nv_c
                    if len(ff_out) > cap:
                        raise VerifierLimitError(f"[POLY_CAP] Rule 2 falling-factorial cap ({cap}) exceeded")
                depth -= 1
                continue

            clist = choices[depth]
            idx = pos_stack[depth]
            if idx >= len(clist):
                pos_stack[depth] = 0
                cur[active[depth][0]] = 0
                depth -= 1
                continue

            pos_stack[depth] = idx + 1
            ki, sk = clist[idx]
            nc = (acc_stack[depth] * sk) & mask
            if nc == 0:
                continue
            cur[active[depth][0]] = ki
            acc_stack[depth + 1] = nc
            depth += 1

    return ff_out


def verify_rule2_certificate(obf: str, out_expr: str, width: int, cert: Dict[str, Any]) -> VerifyResult:
    if not isinstance(cert, dict):
        return VerifyResult(False, "Certificate must be a JSON object")
    if cert.get("cert_type") != "RULE2_FALLING_FACTORIAL":
        return VerifyResult(False, f"Unexpected cert_type: {_fmt_int(cert.get('cert_type'))}")
    if not _is_int(width) or not (1 <= width <= MAX_WIDTH):
        return VerifyResult(False, f"[WIDTH_LIMIT] Invalid width: {_fmt_int(width)}")
    if not _is_int(cert.get("width")) or cert.get("width") != width:
        return VerifyResult(False, "Width mismatch")

    var_names = cert.get("var_names")
    if not isinstance(var_names, list) or not all(isinstance(v, str) for v in var_names) or var_names != sorted(set(var_names)):
        return VerifyResult(False, "Invalid var_names")

    try:
        g1 = parse_standalone(obf, width)
        g2 = parse_standalone(out_expr, width)
    except (StandaloneParseError, VerifierLimitError) as exc:
        return VerifyResult(False, f"Parse error: {exc}")

    if var_names != sorted(g1.var_set | g2.var_set):
        return VerifyResult(False, "var_names != parsed variables")

    nv = len(var_names)
    mask = (1 << width) - 1
    v2i = {nm: i for i, nm in enumerate(var_names)}

    try:
        p1, err = _graph_to_power_poly(g1, v2i, width)
        if err or p1 is None:
            return VerifyResult(False, f"obf poly check failed: {err}")
        p2, err = _graph_to_power_poly(g2, v2i, width)
        if err or p2 is None:
            return VerifyResult(False, f"out poly check failed: {err}")
        true_mon = _ep_add(p1, p2, mask, -1)
    except (StandaloneParseError, VerifierLimitError) as exc:
        return VerifyResult(False, str(exc))

    mon_raw = cert.get("monomial_poly")
    if not isinstance(mon_raw, list):
        return VerifyResult(False, "monomial_poly must be a list")
    decl_mon: ExpPoly = {}
    prev_e: Optional[Tuple[int, ...]] = None
    for ent in mon_raw:
        if not isinstance(ent, dict):
            return VerifyResult(False, "monomial_poly entry not dict")
        exps = ent.get("exps")
        c = ent.get("coeff")
        if not isinstance(exps, list) or len(exps) != nv or not all(_is_int(x) for x in exps):
            return VerifyResult(False, "monomial_poly invalid exps")
        if any(x < 0 or x > MAX_MONOMIAL_EXP for x in exps):
            return VerifyResult(False, f"[EXP_LIMIT] monomial_poly exponent outside [0, {MAX_MONOMIAL_EXP}]")
        if not _is_int(c) or not (1 <= c <= mask):
            return VerifyResult(False, "monomial_poly invalid coeff")
        ek = tuple(exps)
        if prev_e is not None and ek <= prev_e:
            return VerifyResult(False, "monomial_poly not strictly sorted")
        prev_e = ek
        decl_mon[ek] = c
    if decl_mon != true_mon:
        return VerifyResult(False, "monomial_poly does not match independently expanded (obf)-(out)")

    try:
        true_ff = _power_to_ff_exact(true_mon, nv, width)
    except VerifierLimitError as exc:
        return VerifyResult(False, str(exc))

    ff_raw = cert.get("ff_terms")
    if not isinstance(ff_raw, list):
        return VerifyResult(False, "ff_terms must be a list")
    decl_ff: ExpPoly = {}
    prev_fe: Optional[Tuple[int, ...]] = None
    for idx, ent in enumerate(ff_raw):
        if not isinstance(ent, dict):
            return VerifyResult(False, f"ff_terms[{idx}] not dict")
        exps = ent.get("exps")
        c = ent.get("coeff")
        v2c = ent.get("v2_coeff")
        v2fs = ent.get("v2_facts")
        v2s = ent.get("v2_sum")
        if not isinstance(exps, list) or len(exps) != nv or not all(_is_int(x) for x in exps):
            return VerifyResult(False, f"ff_terms[{idx}] invalid exps")
        if any(x < 0 or x > MAX_MONOMIAL_EXP for x in exps):
            return VerifyResult(False, f"[EXP_LIMIT] ff_terms[{idx}] exponent outside [0, {MAX_MONOMIAL_EXP}]")
        if not _is_int(c) or not (1 <= c <= mask):
            return VerifyResult(False, f"ff_terms[{idx}] invalid coeff")
        if not _is_int(v2c) or not isinstance(v2fs, list) or len(v2fs) != nv or not all(_is_int(x) for x in v2fs) or not _is_int(v2s):
            return VerifyResult(False, f"ff_terms[{idx}] invalid valuation fields")
        ek = tuple(exps)
        if prev_fe is not None and ek <= prev_fe:
            return VerifyResult(False, f"ff_terms[{idx}] not strictly sorted")
        prev_fe = ek
        true_v2c = _v2_int(c)
        true_v2fs = [_v2_fact(d) for d in ek]
        true_v2s = true_v2c + sum(true_v2fs)
        if v2c != true_v2c or v2fs != true_v2fs or v2s != true_v2s:
            return VerifyResult(False, f"ff_terms[{idx}] 2-adic valuation mismatch")
        if true_v2s < width:
            return VerifyResult(False, f"ff_terms[{idx}] fails Hungerbuhler-Specker bound: {true_v2s} < {width}")
        decl_ff[ek] = c

    if decl_ff != true_ff:
        return VerifyResult(False, "ff_terms does not match independently computed falling-factorial basis")

    return VerifyResult(True, None)


# ---------------------------------------------------------------------------
# Section 5: Unified Entry Point & CLI (Single + Streaming Batch)
# ---------------------------------------------------------------------------


def _decode_utf8_no_bom(raw_bytes: bytes) -> str:
    if raw_bytes.startswith(b"\xef\xbb\xbf"):
        raise ValueError("[UTF8_INVALID] UTF-8 BOM is forbidden")
    try:
        return raw_bytes.decode("utf-8", errors="strict")
    except UnicodeDecodeError as exc:
        raise ValueError(f"[UTF8_INVALID] Invalid UTF-8 byte sequence: {exc}") from exc


def _parse_json_strict(raw_json: str) -> Any:
    """Parse JSON while rejecting BOM, floating-point tokens, >MAX_INT_DIGITS integers, and NaN/Infinity."""
    if not isinstance(raw_json, str):
        raise ValueError("JSON input must be a string")
    if raw_json.startswith("\ufeff"):
        raise ValueError("[UTF8_INVALID] Leading UTF-8 BOM in JSON string")

    def bad_float(tok: str) -> Any:
        raise ValueError(f"[JSON_FLOAT] Floating-point JSON token {tok!r} is forbidden")

    def bad_const(tok: str) -> Any:
        raise ValueError(f"Non-standard JSON constant {tok}")

    def checked_int(tok: str) -> int:
        digits = len(tok) - (1 if tok.startswith("-") else 0)
        if digits > MAX_INT_DIGITS:
            raise ValueError(f"[INT_DIGITS] JSON integer digit count {digits} exceeds {MAX_INT_DIGITS}")
        return int(tok, 10)

    return json.loads(raw_json, parse_float=bad_float, parse_int=checked_int, parse_constant=bad_const)


def verify_certificate(
    obf: str,
    out_expr: str,
    width: int,
    cert_or_path: Union[Dict[str, Any], str, Path],
) -> VerifyResult:
    """Verify any MBA equivalence certificate (A6, Rule 1 syntactic/atom-simp, Rule 2 falling factorial)."""
    try:
        if not isinstance(obf, str) or not isinstance(out_expr, str):
            return VerifyResult(False, "obf and out_expr must be strings")
        if not _is_int(width) or not (1 <= width <= MAX_WIDTH):
            return VerifyResult(False, f"[WIDTH_LIMIT] Invalid width: {_fmt_int(width)}")

        if isinstance(cert_or_path, (str, Path)):
            p = Path(cert_or_path)
            if not p.exists():
                return VerifyResult(False, f"Certificate file does not exist: {p}")
            try:
                raw_bytes = p.read_bytes()
                if p.name.endswith(".gz"):
                    raw_bytes = gzip.decompress(raw_bytes)
                raw_text = _decode_utf8_no_bom(raw_bytes)
                cert = _parse_json_strict(raw_text)
            except Exception as exc:
                return VerifyResult(False, f"Failed to parse JSON certificate: {exc}")
        elif isinstance(cert_or_path, dict):
            cert = cert_or_path
        else:
            return VerifyResult(False, "cert_or_path must be a dict or path")

        if not isinstance(cert, dict):
            return VerifyResult(False, "Certificate payload must be a JSON object")

        ct = cert.get("cert_type")
        if ct == "A6_CARRY_AUTOMATON_POTENTIAL":
            return verify_a6_certificate(obf, out_expr, width, cert)
        if ct in ("RULE1_SYNTACTIC_MINTERM_POLY", "RULE1_ATOM_SIMP_MINTERM_POLY"):
            return verify_rule1_certificate(obf, out_expr, width, cert)
        if ct == "RULE2_FALLING_FACTORIAL":
            return verify_rule2_certificate(obf, out_expr, width, cert)
        return VerifyResult(False, f"Unsupported or uncertified cert_type: {_fmt_int(ct)}")
    except Exception as exc:
        return VerifyResult(False, f"Verifier exception: {exc}")


def _open_binary_or_gz(path_str: str) -> BinaryIO:
    if path_str == "-":
        return sys.stdin.buffer
    if path_str.endswith(".gz"):
        return gzip.open(path_str, "rb")  # type: ignore[return-value]
    return open(path_str, "rb")


def _run_batch_stream(batch_path: str) -> int:
    try:
        fin = _open_binary_or_gz(batch_path)
    except Exception as exc:
        print(json.dumps({"id": None, "ok": False, "error": f"Failed to open batch stream: {exc}"}, separators=(",", ":")))
        sys.stdout.flush()
        return 1
    try:
        while True:
            try:
                raw_line_bytes = fin.readline()
            except Exception as exc:
                print(json.dumps({"id": None, "ok": False, "error": f"Batch stream read error: {exc}"}, separators=(",", ":")))
                sys.stdout.flush()
                return 1
            if not raw_line_bytes:
                break
            if raw_line_bytes.endswith(b"\n"):
                raw_line_bytes = raw_line_bytes[:-1]
            if raw_line_bytes.endswith(b"\r"):
                raw_line_bytes = raw_line_bytes[:-1]
            if not raw_line_bytes.startswith(b"\xef\xbb\xbf") and raw_line_bytes.strip(b" \t\r\n") == b"":
                continue

            rid: Any = None
            try:
                s = _decode_utf8_no_bom(raw_line_bytes).strip(ASCII_WS)
                rec = _parse_json_strict(s)
                if not isinstance(rec, dict):
                    raise ValueError("Batch line must be a JSON object")
                if "id" in rec:
                    cand_id = rec["id"]
                    if cand_id is not None and not isinstance(cand_id, str) and not _is_int(cand_id):
                        raise ValueError("Invalid batch record id")
                    rid = cand_id
                obf = rec.get("obf")
                out_e = rec.get("out")
                if not isinstance(obf, str) or not isinstance(out_e, str):
                    raise ValueError("Batch record missing string 'obf' or 'out'")
                w = 64 if "width" not in rec else rec["width"]
                if not _is_int(w):
                    raise ValueError("Batch record 'width' must be an integer")

                has_cert = "cert" in rec
                has_cert_json = "cert_json" in rec
                if has_cert and has_cert_json:
                    raise ValueError("[BATCH_AMBIGUOUS_CERT] Batch record cannot contain both 'cert' and 'cert_json'")
                if has_cert:
                    cert_obj = rec["cert"]
                elif has_cert_json:
                    cj = rec["cert_json"]
                    if not isinstance(cj, str):
                        raise ValueError("Batch record 'cert_json' must be a string")
                    cert_obj = _parse_json_strict(cj)
                else:
                    raise ValueError("Batch record must provide 'cert' or 'cert_json'")

                vr = verify_certificate(obf, out_e, w, cert_obj)
            except Exception as exc:
                vr = VerifyResult(False, str(exc))

            print(json.dumps({"id": rid, "ok": vr.ok, "error": vr.error}, separators=(",", ":")))
            sys.stdout.flush()
    finally:
        if fin is not sys.stdin.buffer:
            try:
                fin.close()
            except Exception:
                pass
    return 0


def _parse_cli_args(argv: Sequence[str]) -> Optional[Dict[str, Any]]:
    batch_jsonl: Optional[str] = None
    obf: Optional[str] = None
    out_expr: Optional[str] = None
    cert_path: Optional[str] = None
    width = 64
    has_width = False

    i = 0
    n = len(argv)
    while i < n:
        arg = argv[i]
        if "=" in arg and arg.startswith("--"):
            flag, val = arg.split("=", 1)
            i += 1
        else:
            flag = arg
            if flag not in ("--batch-jsonl", "--obf", "--out", "--cert", "--width") or i + 1 >= n:
                return None
            val = argv[i + 1]
            i += 2

        if flag == "--batch-jsonl":
            if batch_jsonl is not None:
                return None
            batch_jsonl = val
        elif flag == "--obf":
            if obf is not None:
                return None
            obf = val
        elif flag == "--out":
            if out_expr is not None:
                return None
            out_expr = val
        elif flag == "--cert":
            if cert_path is not None:
                return None
            cert_path = val
        elif flag == "--width":
            if has_width or not re.fullmatch(r"[+-]?[0-9]+", val):
                return None
            if len(val.lstrip("+-")) > MAX_INT_DIGITS:
                return None
            width = int(val, 10)
            has_width = True
        else:
            return None

    if batch_jsonl is not None:
        if obf is not None or out_expr is not None or cert_path is not None or has_width:
            return None
        return {"mode": "batch", "batch_jsonl": batch_jsonl}

    if obf is not None and out_expr is not None and cert_path is not None:
        return {"mode": "single", "obf": obf, "out": out_expr, "width": width, "cert": cert_path}

    return None


def main(argv: Optional[Sequence[str]] = None) -> int:
    raw_argv = list(sys.argv[1:] if argv is None else argv)
    parsed = _parse_cli_args(raw_argv)
    if parsed is None:
        sys.stderr.write(
            "Usage:\n"
            '  python3 verify_cert_standalone.py --obf "<expr1>" --out "<expr2>" [--width <int, default 64>] --cert <path>\n'
            "  python3 verify_cert_standalone.py --batch-jsonl <path_or_dash>\n"
        )
        return 2

    if parsed["mode"] == "batch":
        return _run_batch_stream(parsed["batch_jsonl"])

    res = verify_certificate(parsed["obf"], parsed["out"], parsed["width"], parsed["cert"])
    print(json.dumps({"ok": res.ok, "error": res.error}))
    return 0 if res.ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
