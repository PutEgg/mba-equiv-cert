"""Standalone stdlib-only iterative expression parser and AST/DAG matching for independent verifiers.

Imports ONLY Python standard library modules (ZERO imports from any prover module).
"""

from __future__ import annotations

import re
from dataclasses import dataclass
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

_TOK_RE = re.compile(
    r"\s*(?:"
    r"(?P<HEX>0[xX][0-9a-fA-F]+)"
    r"|(?P<DEC>[0-9]+)"
    r"|(?P<IDENT>[A-Za-z_][A-Za-z0-9_]*)"
    r"|(?P<OP2>\*\*|<<|>>|//)"
    r"|(?P<OP1>[+\-*&|^~()%])"
    r"|(?P<BAD>.)"
    r")"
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
        return self._add(VNode("CONST", val=int(v)))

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


def eval_const_graph_z(g: ParsedGraph, u: int) -> Optional[int]:
    """Iteratively evaluate a pure-constant node in ParsedGraph over exact Z."""
    memo: Dict[int, Optional[int]] = {}
    stk: List[Tuple[int, bool]] = [(u, False)]
    while stk:
        cur, done = stk.pop()
        if cur in memo:
            continue
        nd = g.nodes[cur]
        if nd.op == "CONST":
            memo[cur] = nd.val
        elif nd.op == "VAR":
            memo[cur] = None
        elif nd.op in UNARY_OPS:
            if not done:
                stk.append((cur, True))
                stk.append((nd.lhs, False))
            else:
                v = memo[nd.lhs]
                memo[cur] = None if v is None else (-v if nd.op == "NEG" else ~v)
        elif nd.op in ("ADD", "SUB", "MUL", "AND", "OR", "XOR", "SHL"):
            if not done:
                stk.append((cur, True))
                stk.append((nd.rhs, False))
                stk.append((nd.lhs, False))
            else:
                a, b = memo[nd.lhs], memo[nd.rhs]
                if a is None or b is None:
                    memo[cur] = None
                elif nd.op == "ADD":
                    memo[cur] = a + b
                elif nd.op == "SUB":
                    memo[cur] = a - b
                elif nd.op == "MUL":
                    memo[cur] = a * b
                elif nd.op == "AND":
                    memo[cur] = a & b
                elif nd.op == "OR":
                    memo[cur] = a | b
                elif nd.op == "XOR":
                    memo[cur] = a ^ b
                elif nd.op == "SHL":
                    memo[cur] = None if (b < 0 or b > 1024) else (a << b)
        else:
            memo[cur] = None
    return memo[u]


def parse_standalone(expr: str) -> ParsedGraph:
    """Standalone iterative Pratt parser (stdlib-only) matching Python MBA grammar."""
    s = expr.strip()
    if not s:
        raise StandaloneParseError("Empty expression")
    g = ParsedGraph()
    ops: List[Tuple[str, str, int, bool]] = []
    vals: List[int] = []
    expect_operand = True

    def apply_top() -> None:
        kind, op, _, _ = ops.pop()
        if kind == "U":
            if not vals:
                raise StandaloneParseError(f"Missing unary operand for {op}")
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
                raise StandaloneParseError(f"Bad unary op {op}")
        elif kind == "B":
            if len(vals) < 2:
                raise StandaloneParseError(f"Missing binary operands for {op}")
            r = vals.pop()
            l = vals.pop()
            if op == "**":
                ev = eval_const_graph_z(g, r)
                if ev is None or ev < 0 or ev > 1024:
                    raise StandaloneParseError(f"Unsupported exponent in '**': {ev}")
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
            raise StandaloneParseError(f"Bad operator frame {kind}")

    pos, n = 0, len(s)
    while pos < n:
        m = _TOK_RE.match(s, pos)
        if m is None:
            raise StandaloneParseError(f"Lexer failed at {pos}")
        pos = m.end()
        grp = m.lastgroup
        assert grp is not None
        tok = m.group(grp)
        if grp == "BAD":
            raise StandaloneParseError(f"Unexpected char {tok!r}")
        if expect_operand:
            if grp == "HEX":
                vals.append(g.const(int(tok, 16)))
                expect_operand = False
            elif grp == "DEC":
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
                raise StandaloneParseError(f"Expected operand, got {tok!r}")
        else:
            if tok == ")":
                while ops and ops[-1][0] != "LP":
                    apply_top()
                if not ops or ops[-1][0] != "LP":
                    raise StandaloneParseError("Unmatched ')'")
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
                raise StandaloneParseError(f"Expected operator or ')', got {tok!r}")

    if expect_operand:
        raise StandaloneParseError("Expression truncated")
    while ops:
        if ops[-1][0] == "LP":
            raise StandaloneParseError("Unmatched '('")
        apply_top()
    if len(vals) != 1:
        raise StandaloneParseError("Malformed expression")
    g.root = vals[0]
    return g


class CanonicalAstInterner:
    """Flat hash-consing table mapping normalized ASTs (NEG(CONST(v)) -> CONST(-v)) to exact integer IDs.

    Every intern key has depth 1 (primitives + int IDs), eliminating both Python and C recursion
    during traversal, hashing, and equality checks even on arbitrarily deep or shared DAGs.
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


def parse_cert_dag_and_match(
    cert_dag: Dict[str, Any], var_names: Sequence[str], expected_graph: ParsedGraph
) -> Tuple[Optional[Dict[int, Dict[str, Any]]], Optional[List[int]], Optional[str]]:
    """Validate certificate DAG schema, acyclicity, and exact structural equality with `expected_graph`.

    Returns (node_map, topo_order, error_msg).
    """
    if not isinstance(cert_dag, dict):
        return None, None, "cert_dag must be a dict"
    root = cert_dag.get("root")
    raw_nodes = cert_dag.get("nodes")
    if not isinstance(root, int) or isinstance(root, bool) or not isinstance(raw_nodes, list) or not raw_nodes:
        return None, None, "cert_dag missing valid root or nodes"

    node_map: Dict[int, Dict[str, Any]] = {}
    for nd in raw_nodes:
        if not isinstance(nd, dict):
            return None, None, "cert_dag node is not a dict"
        nid = nd.get("id")
        op = nd.get("op")
        if not isinstance(nid, int) or isinstance(nid, bool) or nid in node_map:
            return None, None, f"Invalid or duplicate DAG node id: {nid}"
        if not isinstance(op, str):
            return None, None, f"Invalid op at node {nid}"
        node_map[nid] = nd

    if root not in node_map:
        return None, None, f"DAG root {root} not in node_map"

    # Iterative DFS topological sort + cycle check + child existence check
    state: Dict[int, int] = {}  # 0=unvisited, 1=visiting, 2=done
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
            if not isinstance(vid, int) or isinstance(vid, bool) or not (0 <= vid < len(var_names)):
                return None, None, f"Invalid VAR index {vid} at node {u}"
        elif op == "CONST":
            v = nd.get("val")
            if not isinstance(v, int) or isinstance(v, bool):
                return None, None, f"Invalid CONST val at node {u}"
        elif op in UNARY_OPS:
            lhs = nd.get("lhs")
            if not isinstance(lhs, int) or isinstance(lhs, bool) or lhs not in node_map:
                return None, None, f"Invalid unary child {lhs} at node {u}"
            if state.get(lhs, 0) == 1:
                return None, None, f"Cycle detected at node {lhs}"
            stk.append((lhs, False))
        elif op in BINARY_OPS:
            lhs = nd.get("lhs")
            rhs = nd.get("rhs")
            if (
                not isinstance(lhs, int)
                or isinstance(lhs, bool)
                or lhs not in node_map
                or not isinstance(rhs, int)
                or isinstance(rhs, bool)
                or rhs not in node_map
            ):
                return None, None, f"Invalid binary children ({lhs}, {rhs}) at node {u}"
            if state.get(lhs, 0) == 1 or state.get(rhs, 0) == 1:
                return None, None, f"Cycle detected at node {u}"
            stk.append((rhs, False))
            stk.append((lhs, False))
        else:
            return None, None, f"Unsupported op {op!r} at node {u}"

    if len(topo) != len(node_map):
        return None, None, "Unreachable orphan nodes present in cert_dag"

    # Build canonical AST integer ID for cert_dag root and compare against independently parsed expression!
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


def eval_cert_dag_const_z(node_map: Dict[int, Dict[str, Any]], u: int) -> Optional[int]:
    """Evaluate a pure-constant node in a validated acyclic cert_dag over exact Z."""
    memo: Dict[int, Optional[int]] = {}
    stk: List[Tuple[int, bool]] = [(u, False)]
    while stk:
        cur, done = stk.pop()
        if cur in memo:
            continue
        nd = node_map[cur]
        op = nd["op"]
        if op == "CONST":
            memo[cur] = nd["val"]
        elif op == "VAR":
            memo[cur] = None
        elif op in UNARY_OPS:
            if not done:
                stk.append((cur, True))
                stk.append((nd["lhs"], False))
            else:
                v = memo[nd["lhs"]]
                memo[cur] = None if v is None else (-v if op == "NEG" else ~v)
        elif op in ("ADD", "SUB", "MUL", "AND", "OR", "XOR", "SHL"):
            if not done:
                stk.append((cur, True))
                stk.append((nd["rhs"], False))
                stk.append((nd["lhs"], False))
            else:
                a, b = memo[nd["lhs"]], memo[nd["rhs"]]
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
                    memo[cur] = None if (b < 0 or b > 1024) else (a << b)
        else:
            memo[cur] = None
    return memo[u]
