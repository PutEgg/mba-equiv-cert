"""CUDD-backed bit-blasting BDD equivalence prover (Arms A7a and A7b, DIRECTIVE_01 Revision A).

Variable order: LSB-interleaved (bit_idx ascending, var_idx ascending):
  b0_v0, b0_v1, ..., b0_v{t-1}, b1_v0, ..., b{w-1}_v{t-1}.
Supports both fixed variable ordering (reordering=False) and dynamic sifting (reordering=True).
A7b shares the same out-of-class abstraction and commutative equivalence deduplication policy as A6.
"""

from __future__ import annotations

import time
from dataclasses import dataclass
from typing import Dict, List, Optional, Tuple

import dd.cudd as _cudd

from src.eval_ref import eval_dag_scalar
from src.ir import ExprDAG, UNARY_OPS, align_var_names


class _BDDNodeCap(Exception):
    pass


class _BDDTimeout(Exception):
    pass


class _BDDOutOfClass(Exception):
    pass


@dataclass
class BDDConfig:
    w: int = 64
    node_cap: int = 200_000
    alphabet_cap: int = 12
    enable_abstraction: bool = True
    reordering: bool = False
    bit_order: str = "lsb_asc"  # "lsb_asc" (bit 0 at top) or "msb_desc" (bit w-1 at top, shares carries)
    timeout_s: float = 10.0


@dataclass
class BDDResult:
    verdict: str  # "PROVED_EQUAL", "REFUTED", "UNKNOWN"
    reason: Optional[str]  # None | "state_cap" | "alphabet_cap" | "abstract_conflict" | "timeout"
    counterexample: Optional[Dict[str, int]] = None
    elapsed_ms: float = 0.0
    peak_nodes: int = 0
    n_active_vars: int = 0
    n_abstract_streams: int = 0
    reordering: bool = False


class _BitVecBDD:
    """Helper over a single CUDD manager for w-bit bit-blasted vectors."""

    def __init__(self, cfg: BDDConfig, n_orig_vars: int, deadline: float) -> None:
        self.cfg = cfg
        self.w = cfg.w
        self.n_orig_vars = n_orig_vars
        self.deadline = deadline
        self.bdd = _cudd.BDD()
        self.bdd.configure(reordering=cfg.reordering, garbage_collection=True)
        self.peak_nodes = 0

        # Pre-declare interleaved variables for original active streams; abstract streams added on demand.
        self.stream_vars: List[List[object]] = []
        self.total_streams = 0
        self._declare_initial_streams(n_orig_vars)

        # Abstraction registry: list of (stream_id, op_tag, args_tuple_of_bitvecs)
        self.abstract_entries: List[Tuple[int, str, Tuple[Tuple[object, ...], ...]]] = []
        self.used_abstraction = False

    def _check_limits(self) -> None:
        if time.perf_counter() > self.deadline:
            raise _BDDTimeout()
        n = len(self.bdd)
        if n > self.peak_nodes:
            self.peak_nodes = n
        if n > self.cfg.node_cap:
            raise _BDDNodeCap()

    def _bit_sequence(self) -> List[int]:
        if self.cfg.bit_order == "msb_desc":
            return list(range(self.w - 1, -1, -1))
        return list(range(self.w))

    def _declare_initial_streams(self, n_streams: int) -> None:
        var_names: List[str] = []
        for bit in self._bit_sequence():
            for s in range(n_streams):
                var_names.append(f"s{s}_b{bit}")
        if var_names:
            self.bdd.declare(*var_names)
        for s in range(n_streams):
            self.stream_vars.append([self.bdd.var(f"s{s}_b{bit}") for bit in range(self.w)])
        self.total_streams = n_streams

    def _alloc_abstract_stream(self) -> Tuple[int, Tuple[object, ...]]:
        if self.total_streams >= self.cfg.alphabet_cap:
            raise _BDDOutOfClass("alphabet_cap")
        sid = self.total_streams
        self.total_streams += 1
        bits: List[object] = []
        for bit in range(self.w):
            nm = f"s{sid}_b{bit}"
            self.bdd.add_var(nm, index=None)
            bits.append(self.bdd.var(nm))
        if not self.cfg.reordering:
            order = {}
            lv = 0
            for bit in self._bit_sequence():
                for s in range(self.total_streams):
                    order[f"s{s}_b{bit}"] = lv
                    lv += 1
            self.bdd.reorder(order)
        self.stream_vars.append(bits)
        return sid, tuple(bits)

    def const_vec(self, val: int) -> Tuple[object, ...]:
        t, f = self.bdd.true, self.bdd.false
        return tuple(t if ((val >> i) & 1) else f for i in range(self.w))

    def is_const_vec(self, vec: Tuple[object, ...]) -> Optional[int]:
        t, f = self.bdd.true, self.bdd.false
        val = 0
        for i, b in enumerate(vec):
            if b == t:
                val |= 1 << i
            elif b != f:
                return None
        return val

    def bv_not(self, a: Tuple[object, ...]) -> Tuple[object, ...]:
        self._check_limits()
        return tuple(~b for b in a)

    def bv_and(self, a: Tuple[object, ...], b: Tuple[object, ...]) -> Tuple[object, ...]:
        out = []
        for x, y in zip(a, b):
            out.append(x & y)
            self._check_limits()
        return tuple(out)

    def bv_or(self, a: Tuple[object, ...], b: Tuple[object, ...]) -> Tuple[object, ...]:
        out = []
        for x, y in zip(a, b):
            out.append(x | y)
            self._check_limits()
        return tuple(out)

    def bv_xor(self, a: Tuple[object, ...], b: Tuple[object, ...]) -> Tuple[object, ...]:
        apply = self.bdd.apply
        out = []
        for x, y in zip(a, b):
            out.append(apply("xor", x, y))
            self._check_limits()
        return tuple(out)

    def bv_add(self, a: Tuple[object, ...], b: Tuple[object, ...]) -> Tuple[object, ...]:
        apply = self.bdd.apply
        carry = self.bdd.false
        out = []
        for i in range(self.w):
            x, y = a[i], b[i]
            x_xor_y = apply("xor", x, y)
            out.append(apply("xor", x_xor_y, carry))
            if i < self.w - 1:
                carry = (x & y) | (carry & x_xor_y)
            self._check_limits()
        return tuple(out)

    def bv_neg(self, a: Tuple[object, ...]) -> Tuple[object, ...]:
        # Two's complement: ~a + 1 (ripple half-adder)
        apply = self.bdd.apply
        carry = self.bdd.true
        out = []
        for i in range(self.w):
            na = ~a[i]
            out.append(apply("xor", na, carry))
            if i < self.w - 1:
                carry = na & carry
            self._check_limits()
        return tuple(out)

    def bv_sub(self, a: Tuple[object, ...], b: Tuple[object, ...]) -> Tuple[object, ...]:
        # a - b = a + ~b + 1
        apply = self.bdd.apply
        carry = self.bdd.true
        out = []
        for i in range(self.w):
            x, nb = a[i], ~b[i]
            x_xor_nb = apply("xor", x, nb)
            out.append(apply("xor", x_xor_nb, carry))
            if i < self.w - 1:
                carry = (x & nb) | (carry & x_xor_nb)
            self._check_limits()
        return tuple(out)

    def bv_shl_const(self, a: Tuple[object, ...], sh: int) -> Tuple[object, ...]:
        if sh <= 0:
            return a
        if sh >= self.w:
            return self.const_vec(0)
        f = self.bdd.false
        return tuple([f] * sh + list(a[: self.w - sh]))

    def bv_mul_const(self, a: Tuple[object, ...], c: int) -> Tuple[object, ...]:
        """Multiply by w-bit constant using signed NAF/binary decomposition (fair for negative constants like -1, -2)."""
        mask = (1 << self.w) - 1
        u = c & mask
        if u == 0:
            return self.const_vec(0)
        if u == 1:
            return a
        half = 1 << (self.w - 1)
        signed_c = u - (1 << self.w) if u > half else u
        negate = signed_c < 0
        mag = -signed_c if negate else signed_c
        # Use non-adjacent form (NAF) to minimize additions/subtractions for runs of 1-bits
        pos_terms: List[int] = []
        neg_terms: List[int] = []
        bit = 0
        m = mag
        while m > 0 and bit < self.w:
            if m & 1:
                if (m & 3) == 3:
                    neg_terms.append(bit)
                    m += 1
                else:
                    pos_terms.append(bit)
                    m -= 1
            m >>= 1
            bit += 1

        acc = self.const_vec(0)
        for s in pos_terms:
            acc = self.bv_add(acc, self.bv_shl_const(a, s))
        for s in neg_terms:
            acc = self.bv_sub(acc, self.bv_shl_const(a, s))
        return self.bv_neg(acc) if negate else acc

    def intern_abstract(self, op_tag: str, args: Tuple[Tuple[object, ...], ...]) -> Tuple[object, ...]:
        """Deduplicate out-of-class nodes by exact BDD node equality (commutative for MUL)."""
        self.used_abstraction = True
        for sid, e_op, e_args in self.abstract_entries:
            if e_op != op_tag or len(e_args) != len(args):
                continue
            if op_tag == "MUL" and len(args) == 2:
                if (args[0] == e_args[0] and args[1] == e_args[1]) or (
                    args[0] == e_args[1] and args[1] == e_args[0]
                ):
                    return tuple(self.stream_vars[sid])
            else:
                if args == e_args:
                    return tuple(self.stream_vars[sid])
        sid, vec = self._alloc_abstract_stream()
        self.abstract_entries.append((sid, op_tag, args))
        return vec

    def build_dag(self, dag: ExprDAG) -> Tuple[object, ...]:
        mask = (1 << self.w) - 1
        vals: Dict[int, Tuple[object, ...]] = {}
        for u in dag.reachable_nodes():
            self._check_limits()
            nd = dag.nodes[u]
            op = nd.op
            if op == "VAR":
                vals[u] = tuple(self.stream_vars[nd.lhs])
            elif op == "CONST":
                vals[u] = self.const_vec(nd.val & mask)
            elif op == "NEG":
                vals[u] = self.bv_neg(vals[nd.lhs])
            elif op == "NOT":
                vals[u] = self.bv_not(vals[nd.lhs])
            elif op == "ADD":
                vals[u] = self.bv_add(vals[nd.lhs], vals[nd.rhs])
            elif op == "SUB":
                vals[u] = self.bv_sub(vals[nd.lhs], vals[nd.rhs])
            elif op == "AND":
                vals[u] = self.bv_and(vals[nd.lhs], vals[nd.rhs])
            elif op == "OR":
                vals[u] = self.bv_or(vals[nd.lhs], vals[nd.rhs])
            elif op == "XOR":
                vals[u] = self.bv_xor(vals[nd.lhs], vals[nd.rhs])
            elif op == "SHL":
                cr = self.is_const_vec(vals[nd.rhs])
                if cr is not None:
                    vals[u] = self.bv_shl_const(vals[nd.lhs], cr)
                elif self.cfg.enable_abstraction:
                    vals[u] = self.intern_abstract("SHL", (vals[nd.lhs], vals[nd.rhs]))
                else:
                    raise _BDDOutOfClass("out_of_class")
            elif op == "MUL":
                cl = self.is_const_vec(vals[nd.lhs])
                cr = self.is_const_vec(vals[nd.rhs])
                if cl is not None:
                    vals[u] = self.bv_mul_const(vals[nd.rhs], cl)
                elif cr is not None:
                    vals[u] = self.bv_mul_const(vals[nd.lhs], cr)
                elif self.cfg.enable_abstraction:
                    vals[u] = self.intern_abstract("MUL", (vals[nd.lhs], vals[nd.rhs]))
                else:
                    raise _BDDOutOfClass("out_of_class")
            elif op in ("LSHR", "ROTL", "ROTR", "UDIV", "UREM"):
                cl = self.is_const_vec(vals[nd.lhs])
                cr = self.is_const_vec(vals[nd.rhs])
                if cl is not None and cr is not None:
                    tmp = ExprDAG()
                    tmp.root = tmp.binary(op, tmp.const(cl), tmp.const(cr))
                    vals[u] = self.const_vec(eval_dag_scalar(tmp, [], self.w))
                elif self.cfg.enable_abstraction:
                    vals[u] = self.intern_abstract(op, (vals[nd.lhs], vals[nd.rhs]))
                else:
                    raise _BDDOutOfClass("out_of_class")
            else:
                raise ValueError(f"Unsupported op {op}")
        return vals[dag.root]


def prove_bdd(d1: ExprDAG, d2: ExprDAG, cfg: Optional[BDDConfig] = None) -> BDDResult:
    """Prove or refute d1 == d2 (mod 2^w) using CUDD bit-blasting BDDs (A7a / A7b)."""
    t0 = time.perf_counter()
    if cfg is None:
        cfg = BDDConfig()
    deadline = t0 + cfg.timeout_s

    d1, d2, names = align_var_names(d1, d2)
    active = sorted(set(d1.active_var_indices()) | set(d2.active_var_indices()))
    if len(active) > cfg.alphabet_cap:
        return BDDResult(
            "UNKNOWN",
            "alphabet_cap",
            elapsed_ms=(time.perf_counter() - t0) * 1000.0,
            n_active_vars=len(active),
            reordering=cfg.reordering,
        )

    act_names = [names[idx] for idx in active]
    old_to_act = {old: new for new, old in enumerate(active)}

    def compact_vars(src: ExprDAG) -> ExprDAG:
        dst = ExprDAG(act_names)
        o2n: Dict[int, int] = {}
        for u in src.reachable_nodes():
            nd = src.nodes[u]
            if nd.op == "VAR":
                o2n[u] = dst.var(old_to_act[nd.lhs])
            elif nd.op == "CONST":
                o2n[u] = dst.const(nd.val)
            elif nd.op in UNARY_OPS:
                o2n[u] = dst.unary(nd.op, o2n[nd.lhs])
            else:
                o2n[u] = dst.binary(nd.op, o2n[nd.lhs], o2n[nd.rhs])
        dst.root = o2n[src.root]
        return dst

    c1 = compact_vars(d1)
    c2 = compact_vars(d2)

    eng = _BitVecBDD(cfg, len(act_names), deadline)
    try:
        v1 = eng.build_dag(c1)
        v2 = eng.build_dag(c2)
        eng._check_limits()
    except _BDDNodeCap:
        return BDDResult(
            "UNKNOWN",
            "state_cap",
            elapsed_ms=(time.perf_counter() - t0) * 1000.0,
            peak_nodes=eng.peak_nodes,
            n_active_vars=len(act_names),
            n_abstract_streams=len(eng.abstract_entries),
            reordering=cfg.reordering,
        )
    except _BDDTimeout:
        return BDDResult(
            "UNKNOWN",
            "timeout",
            elapsed_ms=(time.perf_counter() - t0) * 1000.0,
            peak_nodes=eng.peak_nodes,
            n_active_vars=len(act_names),
            n_abstract_streams=len(eng.abstract_entries),
            reordering=cfg.reordering,
        )
    except _BDDOutOfClass as exc:
        reason = "alphabet_cap" if str(exc) == "alphabet_cap" else "abstract_conflict"
        return BDDResult(
            "UNKNOWN",
            reason,
            elapsed_ms=(time.perf_counter() - t0) * 1000.0,
            peak_nodes=eng.peak_nodes,
            n_active_vars=len(act_names),
            n_abstract_streams=len(eng.abstract_entries),
            reordering=cfg.reordering,
        )

    elapsed_ms = (time.perf_counter() - t0) * 1000.0
    if v1 == v2:
        return BDDResult(
            "PROVED_EQUAL",
            None,
            elapsed_ms=elapsed_ms,
            peak_nodes=eng.peak_nodes,
            n_active_vars=len(act_names),
            n_abstract_streams=len(eng.abstract_entries),
            reordering=cfg.reordering,
        )

    # Extract counterexample from first differing bit
    for i in range(cfg.w):
        if v1[i] != v2[i]:
            diff_bit = eng.bdd.apply("xor", v1[i], v2[i])
            model = eng.bdd.pick(diff_bit)
            if model is not None:
                env_act = [0] * len(act_names)
                for s_idx in range(len(act_names)):
                    val = 0
                    for bit in range(cfg.w):
                        if model.get(f"s{s_idx}_b{bit}", False):
                            val |= 1 << bit
                    env_act[s_idx] = val
                if eval_dag_scalar(c1, env_act, cfg.w) != eval_dag_scalar(c2, env_act, cfg.w):
                    cex = {nm: 0 for nm in names}
                    for nm, val in zip(act_names, env_act):
                        cex[nm] = val
                    return BDDResult(
                        "REFUTED",
                        None,
                        counterexample=cex,
                        elapsed_ms=(time.perf_counter() - t0) * 1000.0,
                        peak_nodes=eng.peak_nodes,
                        n_active_vars=len(act_names),
                        n_abstract_streams=len(eng.abstract_entries),
                        reordering=cfg.reordering,
                    )
            break

    if eng.used_abstraction:
        return BDDResult(
            "UNKNOWN",
            "abstract_conflict",
            elapsed_ms=(time.perf_counter() - t0) * 1000.0,
            peak_nodes=eng.peak_nodes,
            n_active_vars=len(act_names),
            n_abstract_streams=len(eng.abstract_entries),
            reordering=cfg.reordering,
        )
    raise AssertionError("Unabstracted BDD differed without yielding valid counterexample")
