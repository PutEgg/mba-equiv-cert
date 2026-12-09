"""Self-contained 2-regular / layered linear-representation zero prover over Z/2^w Z (Task N1).

Shares ZERO code with src/ or explore/n1_regular/bruteforce_ref.py.
Implements:
  1. Incremental Howell normal form over Z/2^w Z (with Howell closure property).
  2. Self-contained expression parser (iterative Pratt parser) & layered Mealy compiler for
     carry-bounded bitwise atoms (including constant masks and arithmetic inside bitwise ops).
  3. Minterm/linear compression of stateless Boolean atoms + downward-closed reachable monomial
     basis for outer polynomial combinations (+, -, *, const-mul, const-shl).
  4. Exact w-step forward submodule propagation V_0 -> V_1 -> ... -> V_w using Howell normal form,
     plus exact degree-(r*k >= w) zero-column verification/pruning.
"""

from __future__ import annotations

import re
import time
from collections import deque
from dataclasses import dataclass
from typing import Dict, List, Optional, Sequence, Tuple

import numpy as np

np.seterr(over="ignore", under="ignore")


# ---------------------------------------------------------------------------
# 1. Howell Normal Form over Z / 2^w Z (exact ring submodule canonizer)
# ---------------------------------------------------------------------------


def _v2_and_odd(x: int) -> Tuple[int, int]:
    """Return (e, odd) such that x == (1 << e) * odd with odd % 2 == 1 (x > 0)."""
    lsb = x & -x
    e = lsb.bit_length() - 1
    return e, x >> e


def _inv_odd_mod_2w(odd: int, w: int) -> int:
    """Multiplicative inverse of an odd integer modulo 2^w via Newton-Hensel lifting."""
    mask = (1 << w) - 1
    inv = 1
    bits = 1
    while bits < w:
        inv = (inv * (2 - odd * inv)) & mask
        bits <<= 1
    return inv


class HowellSubmodule:
    """Incremental Howell basis over (Z / 2^w Z)^d using uint64 vectors (supports 1 <= w <= 64)."""

    def __init__(self, d: int, w: int) -> None:
        assert 1 <= w <= 64
        self.d = d
        self.w = w
        self.mask = (1 << w) - 1
        self.mask_u64 = np.uint64(self.mask)
        # col -> (pivot_exp e, row ndarray[uint64] with row[col] == 1 << e and row[:col] == 0)
        self.pivots: Dict[int, Tuple[int, np.ndarray]] = {}

    def insert(self, vec: np.ndarray) -> None:
        """Insert a row vector into the submodule while preserving exact Howell closure."""
        w = self.w
        mask_u64 = self.mask_u64
        d = self.d
        pivots = self.pivots

        queue: deque[np.ndarray] = deque()
        r0 = np.asarray(vec, dtype=np.uint64)
        if w < 64:
            r0 = r0 & mask_u64
        queue.append(r0.copy())

        while queue:
            r = queue.popleft()
            nz = np.flatnonzero(r)
            if nz.size == 0:
                continue
            start_col = int(nz[0])
            col = start_col
            while col < d:
                val = int(r[col])
                if val == 0:
                    col += 1
                    continue
                e, odd = _v2_and_odd(val)
                existing = pivots.get(col)
                if existing is None:
                    if odd != 1:
                        inv = np.uint64(_inv_odd_mod_2w(odd, w))
                        r[col:] = r[col:] * inv
                        if w < 64:
                            r[col:] &= mask_u64
                    pivots[col] = (e, r)
                    if e > 0:
                        # Howell closure: 2^(w - e) * r zeros out col (and earlier cols)
                        shift = np.uint64(w - e)
                        ann = np.zeros(d, dtype=np.uint64)
                        ann[col + 1 :] = r[col + 1 :] << shift
                        if w < 64:
                            ann[col + 1 :] &= mask_u64
                        if np.any(ann[col + 1 :]):
                            queue.append(ann)
                    break
                pe, prow = existing
                if e < pe:
                    if odd != 1:
                        inv = np.uint64(_inv_odd_mod_2w(odd, w))
                        r[col:] = r[col:] * inv
                        if w < 64:
                            r[col:] &= mask_u64
                    pivots[col] = (e, r)
                    # Reduce old pivot row against new stronger pivot row
                    mult = np.uint64(1 << (pe - e))
                    rem = prow.copy()
                    rem[col:] = rem[col:] - mult * r[col:]
                    if w < 64:
                        rem[col:] &= mask_u64
                    if np.any(rem[col + 1 :]):
                        queue.append(rem)
                    if e > 0:
                        shift = np.uint64(w - e)
                        ann = np.zeros(d, dtype=np.uint64)
                        ann[col + 1 :] = r[col + 1 :] << shift
                        if w < 64:
                            ann[col + 1 :] &= mask_u64
                        if np.any(ann[col + 1 :]):
                            queue.append(ann)
                    break
                else:
                    # Eliminate col using existing pivot (val is divisible by 2^pe)
                    q = np.uint64(val >> pe)
                    r[col:] = r[col:] - q * prow[col:]
                    if w < 64:
                        r[col:] &= mask_u64
                    col += 1

    def canonical_matrix(self) -> np.ndarray:
        """Return the unique canonical Howell normal form matrix (upward-reduced)."""
        if not self.pivots:
            return np.zeros((0, self.d), dtype=np.uint64)
        cols = sorted(self.pivots.keys())
        rows = [self.pivots[c][1].copy() for c in cols]
        exps = [self.pivots[c][0] for c in cols]
        w = self.w
        mask_u64 = self.mask_u64
        # Upward reduction left-to-right so reducing col c does not disturb already-reduced cols < c
        for idx in range(len(cols)):
            c = cols[idx]
            e = exps[idx]
            prow = rows[idx]
            for up in range(idx):
                val = int(rows[up][c])
                q = val >> e
                if q != 0:
                    rows[up][c:] = rows[up][c:] - np.uint64(q) * prow[c:]
                    if w < 64:
                        rows[up][c:] &= mask_u64
        return np.vstack(rows)

    def generator_rows(self) -> List[np.ndarray]:
        """Return current basis rows (already a valid generating set of the exact submodule)."""
        return [self.pivots[c][1] for c in sorted(self.pivots.keys())]

    def contains(self, vec: np.ndarray) -> bool:
        """Exact membership test in the submodule (valid thanks to Howell closure!)."""
        r = np.asarray(vec, dtype=np.uint64).copy()
        w = self.w
        if w < 64:
            r &= self.mask_u64
        for col in range(self.d):
            val = int(r[col])
            if val == 0:
                continue
            existing = self.pivots.get(col)
            if existing is None:
                return False
            pe, prow = existing
            if (val & ((1 << pe) - 1)) != 0:
                return False
            q = np.uint64(val >> pe)
            r[col:] = r[col:] - q * prow[col:]
            if w < 64:
                r[col:] &= self.mask_u64
        return True


def howell_form(rows: Sequence[Sequence[int]] | np.ndarray, w: int) -> np.ndarray:
    """Compute unique canonical Howell normal form of a matrix over Z / 2^w Z."""
    arr = np.asarray(rows, dtype=np.uint64)
    if arr.ndim == 1:
        arr = arr.reshape(1, -1)
    if arr.shape[0] == 0:
        return np.zeros((0, arr.shape[1]), dtype=np.uint64)
    sub = HowellSubmodule(arr.shape[1], w)
    for i in range(arr.shape[0]):
        sub.insert(arr[i])
    return sub.canonical_matrix()


# ---------------------------------------------------------------------------
# 2. Independent Expression Parser & AST (zero shared code with src/)
# ---------------------------------------------------------------------------

_TOK = re.compile(
    r"\s*(?:(?P<HEX>0[xX][0-9a-fA-F]+)|(?P<DEC>[0-9]+)|(?P<ID>[A-Za-z_][A-Za-z0-9_]*)"
    r"|(?P<OP2>\*\*|<<|>>|//)|(?P<OP1>[+\-*&|^~()%])|(?P<BAD>.))"
)
_PREC = {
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


@dataclass(frozen=True)
class _Node:
    op: str
    a: int = -1
    b: int = -1
    val: int = 0


class _N1DAG:
    def __init__(self, var_names: Optional[List[str]] = None) -> None:
        self.nodes: List[_Node] = []
        self._tab: Dict[_Node, int] = {}
        self.var_names: List[str] = list(var_names) if var_names else []
        self._vmap: Dict[str, int] = {nm: i for i, nm in enumerate(self.var_names)}
        self.root: int = -1

    def add(self, nd: _Node) -> int:
        i = self._tab.get(nd)
        if i is None:
            i = len(self.nodes)
            self.nodes.append(nd)
            self._tab[nd] = i
        return i

    def var(self, name: str) -> int:
        idx = self._vmap.get(name)
        if idx is None:
            idx = len(self.var_names)
            self.var_names.append(name)
            self._vmap[name] = idx
        return self.add(_Node("VAR", a=idx))

    def const(self, v: int) -> int:
        return self.add(_Node("CONST", val=int(v)))

    def unary(self, op: str, a: int) -> int:
        return self.add(_Node(op, a=a))

    def binary(self, op: str, a: int, b: int) -> int:
        return self.add(_Node(op, a=a, b=b))

    def reachable(self) -> List[int]:
        vis = [False] * len(self.nodes)
        stk = [self.root]
        vis[self.root] = True
        while stk:
            u = stk.pop()
            nd = self.nodes[u]
            if nd.op in ("NEG", "NOT"):
                if not vis[nd.a]:
                    vis[nd.a] = True
                    stk.append(nd.a)
            elif nd.op not in ("VAR", "CONST"):
                if not vis[nd.a]:
                    vis[nd.a] = True
                    stk.append(nd.a)
                if not vis[nd.b]:
                    vis[nd.b] = True
                    stk.append(nd.b)
        return [u for u, v in enumerate(vis) if v]


def _const_eval_z(dag: _N1DAG, u: int) -> Optional[int]:
    nd = dag.nodes[u]
    if nd.op == "CONST":
        return nd.val
    if nd.op == "NEG":
        v = _const_eval_z(dag, nd.a)
        return None if v is None else -v
    if nd.op == "NOT":
        v = _const_eval_z(dag, nd.a)
        return None if v is None else ~v
    if nd.op in ("ADD", "SUB", "MUL"):
        a = _const_eval_z(dag, nd.a)
        b = _const_eval_z(dag, nd.b)
        if a is None or b is None:
            return None
        return a + b if nd.op == "ADD" else (a - b if nd.op == "SUB" else a * b)
    return None


def parse_n1_expr(expr: str, var_names: Optional[List[str]] = None) -> _N1DAG:
    s = expr.strip()
    if not s:
        raise ValueError("Empty expression")
    dag = _N1DAG(var_names)
    ops: List[Tuple[str, str, int, bool]] = []
    vals: List[int] = []
    expect_val = True
    op_map = {"+": "ADD", "-": "SUB", "*": "MUL", "&": "AND", "|": "OR", "^": "XOR", "<<": "SHL", ">>": "LSHR", "//": "UDIV", "%": "UREM"}

    def pop_op() -> None:
        kind, op, _, _ = ops.pop()
        if kind == "U":
            a = vals.pop()
            if op == "+":
                vals.append(a)
            elif op == "-":
                vals.append(dag.const(-dag.nodes[a].val) if dag.nodes[a].op == "CONST" else dag.unary("NEG", a))
            else:
                vals.append(dag.unary("NOT", a))
        else:
            r = vals.pop()
            l = vals.pop()
            if op == "**":
                ev = _const_eval_z(dag, r)
                if ev is None or ev < 0 or ev > 128:
                    raise ValueError(f"Unsupported power exponent: {ev}")
                if ev == 0:
                    vals.append(dag.const(1))
                elif ev == 1:
                    vals.append(l)
                else:
                    acc = -1
                    base = l
                    e = ev
                    while e > 0:
                        if e & 1:
                            acc = base if acc == -1 else dag.binary("MUL", acc, base)
                        e >>= 1
                        if e > 0:
                            base = dag.binary("MUL", base, base)
                    vals.append(acc)
            else:
                vals.append(dag.binary(op_map[op], l, r))

    pos, n = 0, len(s)
    while pos < n:
        m = _TOK.match(s, pos)
        if m is None:
            raise ValueError(f"Bad token at {pos}")
        pos = m.end()
        g = m.lastgroup
        tok = m.group(g)
        if g == "BAD":
            raise ValueError(f"Bad char {tok!r}")
        if expect_val:
            if g == "HEX":
                vals.append(dag.const(int(tok, 16)))
                expect_val = False
            elif g == "DEC":
                vals.append(dag.const(int(tok, 10)))
                expect_val = False
            elif g == "ID":
                vals.append(dag.var(tok))
                expect_val = False
            elif tok == "(":
                ops.append(("LP", "(", 0, False))
            elif tok in ("+", "-", "~"):
                ops.append(("U", tok, _UPREC, True))
            else:
                raise ValueError(f"Unexpected {tok!r}")
        else:
            if tok == ")":
                while ops and ops[-1][0] != "LP":
                    pop_op()
                if not ops:
                    raise ValueError("Unmatched ')'")
                ops.pop()
            elif tok in _PREC:
                prec, ra = _PREC[tok]
                while ops and ops[-1][0] != "LP":
                    _, _, tp, _ = ops[-1]
                    if tp > prec or (tp == prec and not ra):
                        pop_op()
                    else:
                        break
                ops.append(("B", tok, prec, ra))
                expect_val = True
            else:
                raise ValueError(f"Unexpected {tok!r}")
    if expect_val:
        raise ValueError("Truncated expression")
    while ops:
        if ops[-1][0] == "LP":
            raise ValueError("Unmatched '('")
        pop_op()
    dag.root = vals[0]
    return dag


# ---------------------------------------------------------------------------
# 3. Layered Mealy Atom Compiler (self-contained for carry-bounded atoms)
# ---------------------------------------------------------------------------


class _AtomLimitError(Exception):
    def __init__(self, reason: str) -> None:
        super().__init__(reason)
        self.reason = reason


@dataclass(frozen=True)
class _LayeredAtom:
    """Minimized layered deterministic Mealy machine over full alphabet {0..2^t - 1}.

    outs[i][q] is tuple of length S with values in {0, 1}.
    nexts[i][q] is tuple of length S with next state index in layer i+1 (None for i == w - 1).
    """

    w: int
    t: int
    outs: Tuple[Tuple[Tuple[int, ...], ...], ...]
    nexts: Tuple[Optional[Tuple[Tuple[int, ...], ...]], ...]

    @property
    def max_states(self) -> int:
        return max(len(layer) for layer in self.outs)

    @property
    def is_stateless_layer_invariant(self) -> bool:
        if self.max_states != 1:
            return False
        o0 = self.outs[0][0]
        return all(self.outs[i][0] == o0 for i in range(1, self.w))


def _min_atom(
    w: int,
    t: int,
    raw_o: List[List[Tuple[int, ...]]],
    raw_n: List[Optional[List[Tuple[int, ...]]]],
) -> _LayeredAtom:
    # Backward Myhill-Nerode merge + forward reachable BFS canonicalization
    min_o: List[List[Tuple[int, ...]]] = [[] for _ in range(w)]
    min_n: List[Optional[List[Tuple[int, ...]]]] = [None] * w
    remap: Optional[List[int]] = None
    for i in range(w - 1, -1, -1):
        sig_id: Dict[tuple, int] = {}
        cur_map = [0] * len(raw_o[i])
        no: List[Tuple[int, ...]] = []
        nn: Optional[List[Tuple[int, ...]]] = [] if i < w - 1 else None
        if i == w - 1:
            for q, o in enumerate(raw_o[i]):
                nid = sig_id.get(o)
                if nid is None:
                    nid = len(no)
                    sig_id[o] = nid
                    no.append(o)
                cur_map[q] = nid
        else:
            assert raw_n[i] is not None and remap is not None and nn is not None
            for q, o in enumerate(raw_o[i]):
                nt = tuple(remap[nx] for nx in raw_n[i][q])
                sig = (o, nt)
                nid = sig_id.get(sig)
                if nid is None:
                    nid = len(no)
                    sig_id[sig] = nid
                    no.append(o)
                    nn.append(nt)
                cur_map[q] = nid
        min_o[i] = no
        min_n[i] = nn
        remap = cur_map

    assert remap is not None
    order = [remap[0]]
    co: List[Tuple[Tuple[int, ...], ...]] = []
    cn: List[Optional[Tuple[Tuple[int, ...], ...]]] = []
    for i in range(w):
        if i == w - 1:
            co.append(tuple(min_o[i][q] for q in order))
            cn.append(None)
        else:
            ln = min_n[i]
            assert ln is not None
            seen: Dict[int, int] = {}
            nxt_order: List[int] = []
            lo = []
            lnxt = []
            for q in order:
                lo.append(min_o[i][q])
                mapped = []
                for nx in ln[q]:
                    nid = seen.get(nx)
                    if nid is None:
                        nid = len(nxt_order)
                        seen[nx] = nid
                        nxt_order.append(nx)
                    mapped.append(nid)
                lnxt.append(tuple(mapped))
            co.append(tuple(lo))
            cn.append(tuple(lnxt))
            order = nxt_order
    return _LayeredAtom(w, t, tuple(co), tuple(cn))


def _atom_const(val: int, w: int, t: int) -> _LayeredAtom:
    S = 1 << t
    outs = tuple((((val >> i) & 1,) * S,) for i in range(w))
    nxts = tuple(((0,) * S,) for _ in range(w - 1)) + (None,)
    return _LayeredAtom(w, t, outs, nxts)


def _atom_var(vidx: int, w: int, t: int) -> _LayeredAtom:
    S = 1 << t
    row = tuple((sig >> vidx) & 1 for sig in range(S))
    outs = tuple((row,) for _ in range(w))
    nxts = tuple(((0,) * S,) for _ in range(w - 1)) + (None,)
    return _LayeredAtom(w, t, outs, nxts)


def _atom_not(a: _LayeredAtom) -> _LayeredAtom:
    outs = tuple(tuple(tuple(1 - b for b in o) for o in layer) for layer in a.outs)
    return _LayeredAtom(a.w, a.t, outs, a.nexts)


def _atom_bitwise(op: str, a: _LayeredAtom, b: _LayeredAtom, state_cap: int) -> _LayeredAtom:
    w, t = a.w, a.t
    S = 1 << t
    cur: List[Tuple[int, int]] = [(0, 0)]
    raw_o: List[List[Tuple[int, ...]]] = []
    raw_n: List[Optional[List[Tuple[int, ...]]]] = []
    for i in range(w):
        if len(cur) > state_cap:
            raise _AtomLimitError("state_cap")
        lo: List[Tuple[int, ...]] = []
        ln: List[Tuple[int, ...]] = []
        nmap: Dict[Tuple[int, int], int] = {}
        nlist: List[Tuple[int, int]] = []
        an = a.nexts[i]
        bn = b.nexts[i]
        for qa, qb in cur:
            oa = a.outs[i][qa]
            ob = b.outs[i][qb]
            if op == "AND":
                lo.append(tuple(x & y for x, y in zip(oa, ob)))
            elif op == "OR":
                lo.append(tuple(x | y for x, y in zip(oa, ob)))
            else:
                lo.append(tuple(x ^ y for x, y in zip(oa, ob)))
            if i < w - 1:
                assert an is not None and bn is not None
                na = an[qa]
                nb = bn[qb]
                nt = []
                for sig in range(S):
                    pair = (na[sig], nb[sig])
                    nid = nmap.get(pair)
                    if nid is None:
                        nid = len(nlist)
                        if nid >= state_cap:
                            raise _AtomLimitError("state_cap")
                        nmap[pair] = nid
                        nlist.append(pair)
                    nt.append(nid)
                ln.append(tuple(nt))
        raw_o.append(lo)
        raw_n.append(ln if i < w - 1 else None)
        cur = nlist
    return _min_atom(w, t, raw_o, raw_n)


def _signed_rep(c: int, w: int) -> int:
    mask = (1 << w) - 1
    u = c & mask
    half = 1 << (w - 1)
    return u - (1 << w) if u > half else u


def _weighted_to_atom(
    w: int,
    t: int,
    K: int,
    terms: List[Tuple[int, _LayeredAtom]],
    state_cap: int,
    deadline: float,
) -> _LayeredAtom:
    """Carry-determinize K + sum c_j * atom_j (mod 2^w) into a minimized layered Mealy machine."""
    mask = (1 << w) - 1
    K &= mask
    agg: Dict[_LayeredAtom, int] = {}
    for c, a in terms:
        nc = (agg.get(a, 0) + c) & mask
        if nc == 0:
            agg.pop(a, None)
        else:
            agg[a] = nc
    if not agg:
        return _atom_const(K, w, t)
    atoms = list(agg.keys())
    scoeffs = [_signed_rep(agg[a], w) for a in atoms]
    if len(atoms) == 1 and K == 0 and scoeffs[0] == 1:
        return atoms[0]

    S = 1 << t
    # Separate stateful vs stateless atoms
    sf_idx = [j for j, a in enumerate(atoms) if a.max_states > 1]
    sl_idx = [j for j, a in enumerate(atoms) if a.max_states == 1]

    cur: List[Tuple[Tuple[int, ...], int]] = [((0,) * len(sf_idx), 0)]
    raw_o: List[List[Tuple[int, ...]]] = []
    raw_n: List[Optional[List[Tuple[int, ...]]]] = []
    for i in range(w):
        if time.perf_counter() > deadline:
            raise _AtomLimitError("timeout")
        if len(cur) > state_cap:
            raise _AtomLimitError("state_cap")
        ki = (K >> i) & 1
        base = [ki] * S
        for j in sl_idx:
            cj = scoeffs[j]
            oj = atoms[j].outs[i][0]
            for sig in range(S):
                if oj[sig]:
                    base[sig] += cj
        rem_bits = w - i - 1
        c_mask = (1 << rem_bits) - 1 if rem_bits > 0 else 0

        lo: List[Tuple[int, ...]] = []
        ln: List[Tuple[int, ...]] = []
        nmap: Dict[Tuple[Tuple[int, ...], int], int] = {}
        nlist: List[Tuple[Tuple[int, ...], int]] = []
        for qtup, carry in cur:
            obits = [0] * S
            nt = [0] * S
            for sig in range(S):
                tot = carry + base[sig]
                for p, j in enumerate(sf_idx):
                    if atoms[j].outs[i][qtup[p]][sig]:
                        tot += scoeffs[j]
                obits[sig] = tot & 1
                if i < w - 1:
                    cnext = (tot >> 1) & c_mask
                    nq = tuple(atoms[j].nexts[i][qtup[p]][sig] for p, j in enumerate(sf_idx))
                    st = (nq, cnext)
                    nid = nmap.get(st)
                    if nid is None:
                        nid = len(nlist)
                        if nid >= state_cap:
                            raise _AtomLimitError("state_cap")
                        nmap[st] = nid
                        nlist.append(st)
                    nt[sig] = nid
            lo.append(tuple(obits))
            if i < w - 1:
                ln.append(tuple(nt))
        raw_o.append(lo)
        raw_n.append(ln if i < w - 1 else None)
        cur = nlist
    return _min_atom(w, t, raw_o, raw_n)


def _compile_bitwise_subtree(
    dag: _N1DAG,
    u: int,
    w: int,
    t: int,
    state_cap: int,
    deadline: float,
    memo: Dict[int, Tuple[int, List[Tuple[int, _LayeredAtom]]]],
) -> Tuple[int, List[Tuple[int, _LayeredAtom]]]:
    """Compile a carry-bounded inner subtree into (K, [(c_j, _LayeredAtom)])."""
    if u in memo:
        return memo[u]
    if time.perf_counter() > deadline:
        raise _AtomLimitError("timeout")
    mask = (1 << w) - 1
    nd = dag.nodes[u]
    op = nd.op
    if op == "VAR":
        res = (0, [(1, _atom_var(nd.a, w, t))])
    elif op == "CONST":
        res = (nd.val & mask, [])
    elif op == "NEG":
        k, ts = _compile_bitwise_subtree(dag, nd.a, w, t, state_cap, deadline, memo)
        res = ((-k) & mask, [((-c) & mask, a) for c, a in ts])
    elif op == "NOT":
        k, ts = _compile_bitwise_subtree(dag, nd.a, w, t, state_cap, deadline, memo)
        res = (((-k) - 1) & mask, [((-c) & mask, a) for c, a in ts])
    elif op == "ADD":
        k1, t1 = _compile_bitwise_subtree(dag, nd.a, w, t, state_cap, deadline, memo)
        k2, t2 = _compile_bitwise_subtree(dag, nd.b, w, t, state_cap, deadline, memo)
        res = ((k1 + k2) & mask, t1 + t2)
    elif op == "SUB":
        k1, t1 = _compile_bitwise_subtree(dag, nd.a, w, t, state_cap, deadline, memo)
        k2, t2 = _compile_bitwise_subtree(dag, nd.b, w, t, state_cap, deadline, memo)
        res = ((k1 - k2) & mask, t1 + [((-c) & mask, a) for c, a in t2])
    elif op == "MUL":
        k1, t1 = _compile_bitwise_subtree(dag, nd.a, w, t, state_cap, deadline, memo)
        k2, t2 = _compile_bitwise_subtree(dag, nd.b, w, t, state_cap, deadline, memo)
        if not t1:
            res = ((k1 * k2) & mask, [((k1 * c) & mask, a) for c, a in t2 if (k1 * c) & mask])
        elif not t2:
            res = ((k1 * k2) & mask, [((k2 * c) & mask, a) for c, a in t1 if (k2 * c) & mask])
        else:
            raise _AtomLimitError("mul_inside_bitwise")
    elif op == "SHL":
        k1, t1 = _compile_bitwise_subtree(dag, nd.a, w, t, state_cap, deadline, memo)
        k2, t2 = _compile_bitwise_subtree(dag, nd.b, w, t, state_cap, deadline, memo)
        if t2:
            raise _AtomLimitError("nonconst_shl_inside_bitwise")
        if k2 >= w:
            res = (0, [])
        else:
            fac = 1 << k2
            res = ((k1 * fac) & mask, [((c * fac) & mask, a) for c, a in t1 if (c * fac) & mask])
    elif op in ("AND", "OR", "XOR"):
        k1, t1 = _compile_bitwise_subtree(dag, nd.a, w, t, state_cap, deadline, memo)
        k2, t2 = _compile_bitwise_subtree(dag, nd.b, w, t, state_cap, deadline, memo)
        a1 = _weighted_to_atom(w, t, k1, t1, state_cap, deadline)
        a2 = _weighted_to_atom(w, t, k2, t2, state_cap, deadline)
        res = (0, [(1, _atom_bitwise(op, a1, a2, state_cap))])
    else:
        raise _AtomLimitError(f"unsupported_op:{op}")
    memo[u] = res
    return res


# ---------------------------------------------------------------------------
# 4. Outer Polynomial Expansion + Linear-Representation Exact w-Step Zero Test
# ---------------------------------------------------------------------------


@dataclass
class N1Result:
    verdict: str  # "PROVED_EQUAL", "REFUTED", "UNKNOWN"
    reason: Optional[str]
    elapsed_ms: float
    n_vars: int
    n_atoms: int
    max_degree: int
    max_dim: int
    max_howell_rows: int


def _poly_add(p1: Dict[Tuple[int, ...], int], p2: Dict[Tuple[int, ...], int], mask: int, sign: int = 1) -> Dict[Tuple[int, ...], int]:
    out = dict(p1)
    for mon, c in p2.items():
        nv = (out.get(mon, 0) + sign * c) & mask
        if nv == 0:
            out.pop(mon, None)
        else:
            out[mon] = nv
    return out


def _poly_scale(p: Dict[Tuple[int, ...], int], fac: int, mask: int) -> Dict[Tuple[int, ...], int]:
    f = fac & mask
    if f == 0:
        return {}
    out: Dict[Tuple[int, ...], int] = {}
    for mon, c in p.items():
        nv = (c * f) & mask
        if nv != 0:
            out[mon] = nv
    return out


def _poly_mul(p1: Dict[Tuple[int, ...], int], p2: Dict[Tuple[int, ...], int], mask: int, poly_cap: int) -> Dict[Tuple[int, ...], int]:
    out: Dict[Tuple[int, ...], int] = {}
    for m1, c1 in p1.items():
        for m2, c2 in p2.items():
            mon = tuple(sorted(m1 + m2))
            nv = (out.get(mon, 0) + c1 * c2) & mask
            if nv == 0:
                out.pop(mon, None)
            else:
                out[mon] = nv
                if len(out) > poly_cap:
                    raise _AtomLimitError("poly_term_cap")
    return out


def prove_zero_linear_rep(
    expr_str: str,
    w: int = 64,
    var_names: Optional[List[str]] = None,
    dim_cap: int = 2048,
    state_cap: int = 1024,
    alphabet_cap: int = 8,
    timeout_s: float = 10.0,
    check_degree_annihilation: bool = False,
    enable_minterm_compress: bool = True,
) -> N1Result:
    """Decide whether expr_str == 0 (mod 2^w) via exact w-step Howell submodule propagation."""
    t0 = time.perf_counter()
    deadline = t0 + timeout_s
    mask = (1 << w) - 1

    try:
        dag = parse_n1_expr(expr_str, var_names)
    except Exception as exc:
        return N1Result("UNKNOWN", f"parse_error:{str(exc)[:60]}", (time.perf_counter() - t0) * 1000.0, 0, 0, 0, 0, 0)

    # Compact to active variables only
    reach = dag.reachable()
    active_v = sorted({dag.nodes[u].a for u in reach if dag.nodes[u].op == "VAR"})
    t = len(active_v)
    if t > alphabet_cap:
        return N1Result("UNKNOWN", "alphabet_cap", (time.perf_counter() - t0) * 1000.0, t, 0, 0, 0, 0)
    if t < len(dag.var_names):
        vremap = {old: new for new, old in enumerate(active_v)}
        cdag = _N1DAG([dag.var_names[old] for old in active_v])
        o2n: Dict[int, int] = {}
        for u in reach:
            nd = dag.nodes[u]
            if nd.op == "VAR":
                o2n[u] = cdag.add(_Node("VAR", a=vremap[nd.a]))
            elif nd.op == "CONST":
                o2n[u] = cdag.const(nd.val)
            elif nd.op in ("NEG", "NOT"):
                o2n[u] = cdag.unary(nd.op, o2n[nd.a])
            else:
                o2n[u] = cdag.binary(nd.op, o2n[nd.a], o2n[nd.b])
        cdag.root = o2n[dag.root]
        dag = cdag
        reach = dag.reachable()

    # Step 1: Collect outer polynomial over distinct BIT atoms
    atom_list: List[_LayeredAtom] = []
    atom_to_id: Dict[_LayeredAtom, int] = {}
    inner_memo: Dict[int, Tuple[int, List[Tuple[int, _LayeredAtom]]]] = {}
    poly_memo: Dict[int, Dict[Tuple[int, ...], int]] = {}

    def intern_atom(a: _LayeredAtom) -> Dict[Tuple[int, ...], int]:
        # Check if constant atom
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
            atom_list.append(a)
            atom_to_id[a] = aid
        return {(aid,): 1}

    try:
        # Identify outer polynomial nodes reachable from root through ADD/SUB/NEG/NOT/MUL/SHL
        outer_ops = {"ADD", "SUB", "NEG", "NOT", "MUL", "SHL", "CONST", "VAR"}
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
                # Only outer if shift amount is constant
                if _const_eval_z(dag, nd.b) is not None:
                    stk.append(nd.a)

        for u in reach:
            if u not in outer_nodes:
                continue
            if time.perf_counter() > deadline:
                raise _AtomLimitError("timeout")
            nd = dag.nodes[u]
            op = nd.op
            if op == "CONST":
                v = nd.val & mask
                poly_memo[u] = {(): v} if v else {}
            elif op == "VAR":
                poly_memo[u] = intern_atom(_atom_var(nd.a, w, t))
            elif op == "NEG":
                poly_memo[u] = _poly_scale(poly_memo[nd.a], -1, mask)
            elif op == "NOT":
                # ~P = -P - 1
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
                if sv is None:
                    raise _AtomLimitError("nonconst_shl")
                poly_memo[u] = {} if sv >= w else _poly_scale(poly_memo[nd.a], 1 << sv, mask)
            elif op in ("AND", "OR", "XOR"):
                k_sub, t_sub = _compile_bitwise_subtree(dag, u, w, t, state_cap, deadline, inner_memo)
                atom = _weighted_to_atom(w, t, k_sub, t_sub, state_cap, deadline)
                poly_memo[u] = intern_atom(atom)
            else:
                raise _AtomLimitError(f"out_of_class_op:{op}")
    except _AtomLimitError as exc:
        return N1Result(
            "UNKNOWN",
            exc.reason,
            (time.perf_counter() - t0) * 1000.0,
            t,
            len(atom_list),
            0,
            0,
            0,
        )

    poly = poly_memo[dag.root]
    if not poly:
        return N1Result("PROVED_EQUAL", None, (time.perf_counter() - t0) * 1000.0, t, len(atom_list), 0, 1, 0)

    # Step 2: Optional minterm compression for stateless layer-invariant Boolean atoms when n_stateless > 2^t - 1
    S = 1 << t
    sl_ids = [aid for aid, a in enumerate(atom_list) if a.is_stateless_layer_invariant]
    if enable_minterm_compress and t > 0 and len(sl_ids) > S - 1:
        # Replace all stateless layer-invariant atoms with the (2^t - 1) nonzero minterms + constant 1
        # Every Boolean function with truth table tt satisfies:
        #   B(x) = sum_{sig=1..S-1} tt[sig] * m_sig(x) + tt[0] * (-1 - sum_{sig=1..S-1} m_sig(x))
        #        = -tt[0] + sum_{sig=1..S-1} (tt[sig] - tt[0]) * m_sig(x) (mod 2^w)
        new_atoms: List[_LayeredAtom] = []
        old_to_poly: Dict[int, Dict[Tuple[int, ...], int]] = {}
        # Keep stateful/masked atoms first
        for aid, a in enumerate(atom_list):
            if not a.is_stateless_layer_invariant:
                nid = len(new_atoms)
                new_atoms.append(a)
                old_to_poly[aid] = {(nid,): 1}
        # Add only the nonzero minterms actually referenced
        minterm_ids: Dict[int, int] = {}
        for aid in sl_ids:
            tt = atom_list[aid].outs[0][0]
            b0 = tt[0]
            p_atom: Dict[Tuple[int, ...], int] = {}
            if b0:
                p_atom[()] = (-1) & mask
            for sig in range(1, S):
                coeff = (tt[sig] - b0) & mask
                if coeff != 0:
                    mid = minterm_ids.get(sig)
                    if mid is None:
                        row = tuple(1 if s == sig else 0 for s in range(S))
                        ma = _LayeredAtom(w, t, tuple((row,) for _ in range(w)), tuple(((0,) * S,) for _ in range(w - 1)) + (None,))
                        mid = len(new_atoms)
                        new_atoms.append(ma)
                        minterm_ids[sig] = mid
                    p_atom[(mid,)] = coeff
            old_to_poly[aid] = p_atom
        # Substitute into poly
        try:
            new_poly: Dict[Tuple[int, ...], int] = {}
            for mon, c in poly.items():
                term_p: Dict[Tuple[int, ...], int] = {(): c}
                for aid in mon:
                    term_p = _poly_mul(term_p, old_to_poly[aid], mask, poly_cap=dim_cap * 8)
                new_poly = _poly_add(new_poly, term_p, mask, 1)
        except _AtomLimitError as exc:
            return N1Result("UNKNOWN", exc.reason, (time.perf_counter() - t0) * 1000.0, t, len(new_atoms), 0, 0, 0)
        atom_list = new_atoms
        poly = new_poly
        if not poly:
            return N1Result("PROVED_EQUAL", None, (time.perf_counter() - t0) * 1000.0, t, len(atom_list), 0, 1, 0)

    max_deg = max(len(m) for m in poly.keys())
    if max_deg == 0:
        # Pure non-zero constant!
        return N1Result("REFUTED", None, (time.perf_counter() - t0) * 1000.0, t, len(atom_list), 0, 1, 1)

    # Step 3: Exact w-step forward Howell submodule propagation with dynamic layer basis
    # Each basis element at layer i is a sorted tuple of (atom_id, state_q_at_layer_i).
    # Empty tuple () is constant 1 (degree 0).
    init_monomials = sorted({tuple((aid, 0) for aid in mon) for mon in poly.keys()})
    # Build downward-closed set of initial monomials? No, only initial monomials appear in v_0!
    cur_basis: List[Tuple[Tuple[int, int], ...]] = [()] + [m for m in init_monomials if m != ()]
    cur_idx: Dict[Tuple[Tuple[int, int], ...], int] = {m: idx for idx, m in enumerate(cur_basis)}
    if len(cur_basis) > dim_cap:
        return N1Result("UNKNOWN", "dim_cap", (time.perf_counter() - t0) * 1000.0, t, len(atom_list), max_deg, len(cur_basis), 0)

    v0 = np.zeros(len(cur_basis), dtype=np.uint64)
    for mon, c in poly.items():
        key = tuple((aid, 0) for aid in mon)
        v0[cur_idx[key]] = np.uint64(c & mask)

    sub = HowellSubmodule(len(cur_basis), w)
    sub.insert(v0)
    max_dim = len(cur_basis)
    max_rows = len(sub.pivots)

    for i in range(w):
        if time.perf_counter() > deadline:
            return N1Result("UNKNOWN", "timeout", (time.perf_counter() - t0) * 1000.0, t, len(atom_list), max_deg, max_dim, max_rows)

        gen_rows = sub.generator_rows()
        if not gen_rows:
            return N1Result("PROVED_EQUAL", None, (time.perf_counter() - t0) * 1000.0, t, len(atom_list), max_deg, max_dim, max_rows)

        # Early refutation check: if a generator is pure constant (nonzero at col 0, zero elsewhere)
        for gr in gen_rows:
            if int(gr[0]) != 0 and not np.any(gr[1:]):
                return N1Result("REFUTED", None, (time.perf_counter() - t0) * 1000.0, t, len(atom_list), max_deg, max_dim, max_rows)

        # Active columns actually nonzero in at least one generator row
        active_cols = [col for col in range(len(cur_basis)) if any(int(gr[col]) != 0 for gr in gen_rows)]

        # At final step i == w - 1: every degree >= 1 factor gets multiplied by 2^(i+1) == 2^w == 0 mod 2^w,
        # so ONLY the constant column () survives at layer w!
        is_last = i == w - 1
        next_basis: List[Tuple[Tuple[int, int], ...]] = [()]
        next_idx: Dict[Tuple[Tuple[int, int], ...], int] = {(): 0}

        # Precompute transitions for each active basis monomial and each sig in 0..S-1:
        # trans[sig][col] = list of (next_col, coeff_u64)
        # Note: for monomial (a1, q1)...(ar, qr), under sig:
        #   prod_j (b_j + 2 * (a_j, q'_j))  (with 2*(a_j, q'_j) dropped when degree*step >= w unless checking!)
        trans_by_sig: List[Dict[int, List[Tuple[int, int]]]] = [{} for _ in range(S)]
        next_step = i + 1

        for col in active_cols:
            mon = cur_basis[col]
            if not mon:
                for sig in range(S):
                    trans_by_sig[sig][col] = [(0, 1)]
                continue
            for sig in range(S):
                # Expand product of (b_j + 2 * nxt_factor_j)
                terms_acc: Dict[Tuple[Tuple[int, int], ...], int] = {(): 1}
                for aid, q in mon:
                    atom = atom_list[aid]
                    bit = atom.outs[i][q][sig]
                    nq = 0 if is_last else atom.nexts[i][q][sig]
                    nxt_acc: Dict[Tuple[Tuple[int, int], ...], int] = {}
                    for m_part, cp in terms_acc.items():
                        if bit:
                            nv = (nxt_acc.get(m_part, 0) + cp) & mask
                            if nv:
                                nxt_acc[m_part] = nv
                            else:
                                nxt_acc.pop(m_part, None)
                        if not is_last:
                            # Multiply by 2 * (aid, nq)
                            m2 = tuple(sorted(m_part + ((aid, nq),)))
                            # Degree-2^(r*k) annihilation: if len(m2) * next_step >= w and not verifying,
                            # wait: we keep it if check_degree_annihilation is True so we verify it's 0 mod 2^w!
                            if check_degree_annihilation or (len(m2) * next_step < w):
                                nv2 = (nxt_acc.get(m2, 0) + (cp << 1)) & mask
                                if nv2:
                                    nxt_acc[m2] = nv2
                                else:
                                    nxt_acc.pop(m2, None)
                    terms_acc = nxt_acc
                    if not terms_acc:
                        break
                col_entries: List[Tuple[int, int]] = []
                for nm, nc in terms_acc.items():
                    nidx = next_idx.get(nm)
                    if nidx is None:
                        nidx = len(next_basis)
                        if nidx >= dim_cap:
                            return N1Result(
                                "UNKNOWN",
                                "dim_cap",
                                (time.perf_counter() - t0) * 1000.0,
                                t,
                                len(atom_list),
                                max_deg,
                                nidx,
                                max_rows,
                            )
                        next_idx[nm] = nidx
                        next_basis.append(nm)
                    col_entries.append((nidx, nc))
                if col_entries:
                    trans_by_sig[sig][col] = col_entries

        d_next = len(next_basis)
        if d_next > max_dim:
            max_dim = d_next

        next_sub = HowellSubmodule(d_next, w)
        G_act = np.vstack(gen_rows)[:, active_cols]  # shape (k, n_act), uint64
        act_pos = {col: pos for pos, col in enumerate(active_cols)}
        n_act = len(active_cols)
        mask_u64 = np.uint64(mask)

        for sig in range(S):
            if (sig & 7) == 0 and time.perf_counter() > deadline:
                return N1Result("UNKNOWN", "timeout", (time.perf_counter() - t0) * 1000.0, t, len(atom_list), max_deg, max_dim, max_rows)
            tsig = trans_by_sig[sig]
            if not tsig:
                continue
            M_act = np.zeros((n_act, d_next), dtype=np.uint64)
            for col, entries in tsig.items():
                p = act_pos[col]
                for nidx, nc in entries:
                    M_act[p, nidx] = np.uint64(nc)
            out_mat = G_act @ M_act
            if w < 64:
                out_mat &= mask_u64
            for r_i in range(out_mat.shape[0]):
                row_vec = out_mat[r_i]
                if np.any(row_vec):
                    if check_degree_annihilation:
                        for nidx, nm in enumerate(next_basis):
                            if nm and len(nm) * next_step >= w:
                                assert int(row_vec[nidx]) == 0, f"Annihilation lemma violated at step {next_step}, mon={nm}, val={row_vec[nidx]}"
                    next_sub.insert(row_vec)

        cur_basis = next_basis
        sub = next_sub
        if len(sub.pivots) > max_rows:
            max_rows = len(sub.pivots)

    # At layer w: check all generators in H_w against e_w (only col 0 = constant 1 survives!)
    gen_final = sub.generator_rows()
    for gr in gen_final:
        if int(gr[0]) != 0:
            return N1Result("REFUTED", None, (time.perf_counter() - t0) * 1000.0, t, len(atom_list), max_deg, max_dim, max_rows)
    return N1Result("PROVED_EQUAL", None, (time.perf_counter() - t0) * 1000.0, t, len(atom_list), max_deg, max_dim, max_rows)


def prove_pair_linear_rep(
    e1: str,
    e2: str,
    w: int = 64,
    dim_cap: int = 2048,
    state_cap: int = 1024,
    alphabet_cap: int = 8,
    timeout_s: float = 10.0,
    check_degree_annihilation: bool = False,
) -> N1Result:
    return prove_zero_linear_rep(
        f"({e1}) - ({e2})",
        w=w,
        dim_cap=dim_cap,
        state_cap=state_cap,
        alphabet_cap=alphabet_cap,
        timeout_s=timeout_s,
        check_degree_annihilation=check_degree_annihilation,
    )
