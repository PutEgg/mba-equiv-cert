"""Width-parametric hash-consed expression DAG (IR) and syntactic IN/OUT classifier."""

from __future__ import annotations

from dataclasses import dataclass
from typing import Dict, List, Optional, Tuple

UNARY_OPS = frozenset({"NEG", "NOT"})
BINARY_OPS = frozenset(
    {"ADD", "SUB", "MUL", "AND", "OR", "XOR", "SHL", "LSHR", "ROTL", "ROTR", "UDIV", "UREM"}
)
COMMUTATIVE_OPS = frozenset({"ADD", "MUL", "AND", "OR", "XOR"})
IN_CLASS_BINARY_OPS = frozenset({"ADD", "SUB", "MUL", "AND", "OR", "XOR", "SHL"})


@dataclass(frozen=True, slots=True)
class Node:
    op: str
    lhs: int = -1
    rhs: int = -1
    val: int = 0


class ExprDAG:
    """Hash-consed topological DAG representing a bit-vector expression."""

    def __init__(self, var_names: Optional[List[str]] = None) -> None:
        self.nodes: List[Node] = []
        self._intern: Dict[Node, int] = {}
        self.var_names: List[str] = list(var_names) if var_names else []
        self._var_to_idx: Dict[str, int] = {nm: i for i, nm in enumerate(self.var_names)}
        self.root: int = -1

    def _add(self, node: Node) -> int:
        idx = self._intern.get(node)
        if idx is not None:
            return idx
        idx = len(self.nodes)
        self.nodes.append(node)
        self._intern[node] = idx
        return idx

    def var_index(self, name: str) -> int:
        idx = self._var_to_idx.get(name)
        if idx is None:
            idx = len(self.var_names)
            self.var_names.append(name)
            self._var_to_idx[name] = idx
        return idx

    def var(self, name_or_idx: str | int) -> int:
        idx = self.var_index(name_or_idx) if isinstance(name_or_idx, str) else int(name_or_idx)
        while len(self.var_names) <= idx:
            nm = f"x{len(self.var_names)}"
            self._var_to_idx[nm] = len(self.var_names)
            self.var_names.append(nm)
        return self._add(Node("VAR", lhs=idx))

    def const(self, value: int) -> int:
        return self._add(Node("CONST", val=int(value)))

    def unary(self, op: str, arg: int) -> int:
        assert op in UNARY_OPS, f"Unknown unary op {op}"
        return self._add(Node(op, lhs=arg))

    def binary(self, op: str, lhs: int, rhs: int) -> int:
        assert op in BINARY_OPS, f"Unknown binary op {op}"
        return self._add(Node(op, lhs=lhs, rhs=rhs))

    def pow_const(self, base: int, exp: int) -> int:
        """Lower base ** exp (nonnegative integer exp) via binary exponentiation into MUL."""
        if exp < 0:
            raise ValueError(f"Negative exponent not supported: {exp}")
        if exp == 0:
            return self.const(1)
        if exp == 1:
            return base
        result = -1
        cur = base
        e = exp
        while e > 0:
            if e & 1:
                result = cur if result == -1 else self.binary("MUL", result, cur)
            e >>= 1
            if e > 0:
                cur = self.binary("MUL", cur, cur)
        return result

    @property
    def n_vars(self) -> int:
        return len(self.var_names)

    def size(self) -> int:
        return len(self.nodes)

    def reachable_nodes(self) -> List[int]:
        """Return reachable node indices from root in topological order (iterative)."""
        if self.root < 0:
            return []
        visited = [False] * len(self.nodes)
        stack = [self.root]
        visited[self.root] = True
        while stack:
            u = stack.pop()
            nd = self.nodes[u]
            if nd.op in UNARY_OPS:
                if not visited[nd.lhs]:
                    visited[nd.lhs] = True
                    stack.append(nd.lhs)
            elif nd.op in BINARY_OPS:
                if not visited[nd.lhs]:
                    visited[nd.lhs] = True
                    stack.append(nd.lhs)
                if not visited[nd.rhs]:
                    visited[nd.rhs] = True
                    stack.append(nd.rhs)
        # Since nodes are inserted in topological order, ascending index is topological.
        return [u for u, v in enumerate(visited) if v]

    def active_var_indices(self) -> List[int]:
        """Return sorted variable indices actually referenced by reachable nodes."""
        seen = set()
        for u in self.reachable_nodes():
            nd = self.nodes[u]
            if nd.op == "VAR":
                seen.add(nd.lhs)
        return sorted(seen)

    def is_const_flags(self) -> List[bool]:
        """For each node u, True iff its subtree contains no VAR nodes (pure constant expression)."""
        flags = [False] * len(self.nodes)
        for u, nd in enumerate(self.nodes):
            if nd.op == "CONST":
                flags[u] = True
            elif nd.op == "VAR":
                flags[u] = False
            elif nd.op in UNARY_OPS:
                flags[u] = flags[nd.lhs]
            elif nd.op in BINARY_OPS:
                flags[u] = flags[nd.lhs] and flags[nd.rhs]
        return flags

    def out_of_class_reasons(self) -> List[str]:
        """Return syntactic out-of-class operator tags per DIRECTIVE_01 Revision B."""
        c_flags = self.is_const_flags()
        reasons: set[str] = set()
        for u in self.reachable_nodes():
            nd = self.nodes[u]
            if nd.op == "MUL":
                if not c_flags[nd.lhs] and not c_flags[nd.rhs]:
                    reasons.add("mul_nonconst")
            elif nd.op == "SHL":
                if not c_flags[nd.rhs]:
                    reasons.add("shl_nonconst")
            elif nd.op == "LSHR":
                reasons.add("lshr")
            elif nd.op in ("ROTL", "ROTR"):
                reasons.add("rotate")
            elif nd.op == "UDIV":
                reasons.add("udiv")
            elif nd.op == "UREM":
                reasons.add("urem")
        return sorted(reasons)

    def to_infix(self, node_id: Optional[int] = None) -> str:
        """Iterative serialization to parenthesized Python/C-compatible infix string."""
        target = self.root if node_id is None else node_id
        op_sym = {
            "ADD": "+",
            "SUB": "-",
            "MUL": "*",
            "AND": "&",
            "OR": "|",
            "XOR": "^",
            "SHL": "<<",
            "LSHR": ">>",
            "UDIV": "//",
            "UREM": "%",
        }
        strs: Dict[int, str] = {}
        for u in self.reachable_nodes():
            nd = self.nodes[u]
            if nd.op == "VAR":
                strs[u] = self.var_names[nd.lhs]
            elif nd.op == "CONST":
                strs[u] = str(nd.val)
            elif nd.op == "NEG":
                strs[u] = f"(-{strs[nd.lhs]})"
            elif nd.op == "NOT":
                strs[u] = f"(~{strs[nd.lhs]})"
            elif nd.op in op_sym:
                strs[u] = f"({strs[nd.lhs]} {op_sym[nd.op]} {strs[nd.rhs]})"
            elif nd.op == "ROTL":
                strs[u] = f"rotl({strs[nd.lhs]}, {strs[nd.rhs]})"
            elif nd.op == "ROTR":
                strs[u] = f"rotr({strs[nd.lhs]}, {strs[nd.rhs]})"
            else:
                raise ValueError(f"Unsupported op for infix: {nd.op}")
            if u == target:
                break
        return strs[target]


def classify_pair(d1: ExprDAG, d2: ExprDAG) -> Tuple[str, List[str]]:
    """Classify (d1, d2) as ('IN', []) or ('OUT', reasons) per DIRECTIVE_01 Revision B."""
    reasons = sorted(set(d1.out_of_class_reasons()) | set(d2.out_of_class_reasons()))
    return ("IN", []) if not reasons else ("OUT", reasons)


def _eval_const_mod(dag: ExprDAG, u: int, mask: int) -> int:
    """Evaluate a pure-constant node u modulo (mask + 1)."""
    nd = dag.nodes[u]
    op = nd.op
    if op == "CONST":
        return nd.val & mask
    if op == "NEG":
        return (-_eval_const_mod(dag, nd.lhs, mask)) & mask
    if op == "NOT":
        return (~_eval_const_mod(dag, nd.lhs, mask)) & mask
    a = _eval_const_mod(dag, nd.lhs, mask)
    b = _eval_const_mod(dag, nd.rhs, mask)
    if op == "ADD":
        return (a + b) & mask
    if op == "SUB":
        return (a - b) & mask
    if op == "MUL":
        return (a * b) & mask
    if op == "AND":
        return a & b
    if op == "OR":
        return a | b
    if op == "XOR":
        return a ^ b
    if op == "SHL":
        w = mask.bit_length()
        return 0 if b >= w else ((a << b) & mask)
    if op == "LSHR":
        w = mask.bit_length()
        return 0 if b >= w else (a >> b)
    if op == "UDIV":
        return mask if b == 0 else (a // b)
    if op == "UREM":
        return a if b == 0 else (a % b)
    if op == "ROTL":
        w = mask.bit_length()
        s = b % w
        return ((a << s) | (a >> (w - s))) & mask if s else a
    if op == "ROTR":
        w = mask.bit_length()
        s = b % w
        return ((a >> s) | (a << (w - s))) & mask if s else a
    raise ValueError(f"Unsupported op {op}")


def compute_tags_dag(dag: ExprDAG, w: int = 64) -> List[str]:
    """Compute DIRECTIVE_02 Section 4 problem-type tags (subset of P, N, M, S) for one DAG.

    - P: MUL where both operands are non-constant.
    - N: AND/OR/XOR where at least one operand contains ADD, SUB, NEG, const-MUL, or SHL.
    - M: AND/OR/XOR where at least one operand contains a constant other than 0 and -1 (mod 2^w).
    - S: contains LSHR, ROTL, ROTR, UDIV, or UREM.
    """
    mask = (1 << w) - 1
    c_flags = dag.is_const_flags()
    reach = dag.reachable_nodes()
    has_arith = [False] * len(dag.nodes)
    has_mask_const = [False] * len(dag.nodes)
    tags: set[str] = set()

    for u in reach:
        nd = dag.nodes[u]
        op = nd.op
        if c_flags[u]:
            val = _eval_const_mod(dag, u, mask)
            has_mask_const[u] = val not in (0, mask)
            has_arith[u] = False
            continue

        if op == "VAR":
            continue
        elif op in UNARY_OPS:
            child_arith = has_arith[nd.lhs]
            child_mask = has_mask_const[nd.lhs]
            has_arith[u] = child_arith or (op == "NEG")
            has_mask_const[u] = child_mask
        else:
            la, ra = has_arith[nd.lhs], has_arith[nd.rhs]
            lm, rm = has_mask_const[nd.lhs], has_mask_const[nd.rhs]
            has_mask_const[u] = lm or rm

            if op == "MUL":
                if not c_flags[nd.lhs] and not c_flags[nd.rhs]:
                    tags.add("P")
                    has_arith[u] = la or ra
                else:
                    has_arith[u] = True
            elif op in ("ADD", "SUB", "SHL"):
                has_arith[u] = True
            elif op in ("AND", "OR", "XOR"):
                if la or ra:
                    tags.add("N")
                if lm or rm:
                    tags.add("M")
                has_arith[u] = la or ra
            elif op in ("LSHR", "ROTL", "ROTR", "UDIV", "UREM"):
                tags.add("S")
                has_arith[u] = la or ra
            else:
                has_arith[u] = la or ra

    return sorted(tags)


def compute_tags(d1: ExprDAG, d2: ExprDAG, w: int = 64) -> List[str]:
    """Union of DIRECTIVE_02 Section 4 tags across both sides."""
    return sorted(set(compute_tags_dag(d1, w)) | set(compute_tags_dag(d2, w)))


def has_outer_large_coeff(d1: ExprDAG, d2: ExprDAG, w: int = 64, threshold: int = 1 << 16) -> bool:
    """True if either DAG has an outer linear-layer multiplier |signed_w(c)| > threshold
    (walking ADD/SUB/NEG/NOT/const-MUL/const-SHL from root without crossing bitwise ops)."""
    mask = (1 << w) - 1
    half = 1 << (w - 1)
    mod = 1 << w

    def signed_w(v: int) -> int:
        u = v & mask
        return u - mod if u > half else u

    def check_dag(dag: ExprDAG) -> bool:
        c_flags = dag.is_const_flags()
        stack: List[Tuple[int, int]] = [(dag.root, 1)]
        seen: set[Tuple[int, int]] = set()
        while stack:
            u, scale = stack.pop()
            key = (u, scale)
            if key in seen:
                continue
            seen.add(key)
            if c_flags[u]:
                continue
            nd = dag.nodes[u]
            op = nd.op
            if op in ("ADD", "SUB"):
                stack.append((nd.lhs, scale))
                stack.append((nd.rhs, (-scale) & mask if op == "SUB" else scale))
            elif op in ("NEG", "NOT"):
                stack.append((nd.lhs, (-scale) & mask))
            elif op == "MUL":
                cl_flag, cr_flag = c_flags[nd.lhs], c_flags[nd.rhs]
                if cl_flag and not cr_flag:
                    cl = _eval_const_mod(dag, nd.lhs, mask)
                    nscale = (scale * cl) & mask
                    if abs(signed_w(cl)) > threshold or abs(signed_w(nscale)) > threshold:
                        return True
                    stack.append((nd.rhs, nscale))
                elif cr_flag and not cl_flag:
                    cr = _eval_const_mod(dag, nd.rhs, mask)
                    nscale = (scale * cr) & mask
                    if abs(signed_w(cr)) > threshold or abs(signed_w(nscale)) > threshold:
                        return True
                    stack.append((nd.lhs, nscale))
                elif abs(signed_w(scale)) > threshold:
                    return True
            elif op == "SHL":
                if c_flags[nd.rhs]:
                    cr = _eval_const_mod(dag, nd.rhs, mask)
                    if cr < w:
                        nscale = (scale << cr) & mask
                        if abs(signed_w(nscale)) > threshold:
                            return True
                        stack.append((nd.lhs, nscale))
                elif abs(signed_w(scale)) > threshold:
                    return True
            else:
                if abs(signed_w(scale)) > threshold:
                    return True
        return False

    return check_dag(d1) or check_dag(d2)


def align_var_names(d1: ExprDAG, d2: ExprDAG) -> Tuple[ExprDAG, ExprDAG, List[str]]:
    """Rebuild d1 and d2 over a unified sorted variable table so variable indices match."""
    names = sorted(set(d1.var_names) | set(d2.var_names))
    if d1.var_names == names and d2.var_names == names:
        return d1, d2, names

    def remap(src: ExprDAG) -> ExprDAG:
        dst = ExprDAG(names)
        o2n: Dict[int, int] = {}
        for u in src.reachable_nodes():
            nd = src.nodes[u]
            if nd.op == "VAR":
                o2n[u] = dst.var(src.var_names[nd.lhs])
            elif nd.op == "CONST":
                o2n[u] = dst.const(nd.val)
            elif nd.op in UNARY_OPS:
                o2n[u] = dst.unary(nd.op, o2n[nd.lhs])
            else:
                o2n[u] = dst.binary(nd.op, o2n[nd.lhs], o2n[nd.rhs])
        dst.root = o2n[src.root]
        return dst

    return remap(d1), remap(d2), names
