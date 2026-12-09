"""Layered carry-automaton equivalence prover with backward potential-function DP.

Supports arms A3, A4, A5, and A6 via configuration flags:
  - A3: stateless, layer-invariant only (no constant masks except 0/all-1), no abstraction
  - A4: stateless + constant masks + out-of-class abstraction & equivalence dedup
  - A5: carry determinization + potential DP, no abstraction
  - A6: carry determinization + potential DP + shared out-of-class abstraction & dedup

A4 and A6 share the exact same abstraction and equivalence-dedup machinery;
their sole difference is `enable_carry_det` (False for A4, True for A6).
"""

from __future__ import annotations

import time
from dataclasses import dataclass, field
from typing import Dict, List, Optional, Sequence, Tuple

from src.eval_ref import eval_dag_scalar
from src.ir import BINARY_OPS, UNARY_OPS, ExprDAG, align_var_names


class StateCapExceeded(Exception):
    """Raised when a BIT node or product automaton exceeds state_cap."""


class AlphabetCapExceeded(Exception):
    """Raised when active variables + abstracted streams exceed alphabet_cap."""


class ProverTimeout(Exception):
    """Raised when a single query exceeds its wall-clock deadline."""


@dataclass
class ProverConfig:
    w: int = 64
    state_cap: int = 4096
    alphabet_cap: int = 12
    enable_carry_det: bool = True
    enable_masks: bool = True
    enable_abstraction: bool = True
    distribute_mul_limit: int = 64
    timeout_s: float = 10.0


@dataclass
class ProverResult:
    verdict: str  # "PROVED_EQUAL", "REFUTED", "UNKNOWN"
    reason: Optional[str]  # None | "state_cap" | "alphabet_cap" | "abstract_conflict" | "timeout" | "out_of_class"
    counterexample: Optional[Dict[str, int]] = None
    elapsed_ms: float = 0.0
    max_node_states: int = 1
    product_max_states: int = 1
    n_active_vars: int = 0
    n_abstract_streams: int = 0
    certificate_layers: Optional[int] = None


class BitMachine:
    """Minimized layered deterministic Mealy machine over an ordered subset of input streams.

    At layer i in 0..w-1:
      - n_states = len(outs[i]) (with len(outs[0]) == 1)
      - outs[i][q] is an int bitmask of width S = 2^len(streams): bit sigma is output bit b_i(q, sigma)
      - nexts[i][q] is a tuple of length S mapping sigma -> next state index in layer i+1
        (for i == w - 1, nexts[w - 1][q] is None since layer w has the unique sink state 0).
    """

    __slots__ = (
        "w",
        "streams",
        "outs",
        "nexts",
        "max_states",
        "is_stateless",
        "is_const",
        "const_val",
        "canon_key",
    )

    def __init__(
        self,
        w: int,
        streams: Tuple[int, ...],
        outs: Tuple[Tuple[int, ...], ...],
        nexts: Tuple[Optional[Tuple[Tuple[int, ...], ...]], ...],
    ) -> None:
        self.w = w
        self.streams = streams
        self.outs = outs
        self.nexts = nexts
        self.max_states = max((len(layer) for layer in outs), default=1)
        self.is_stateless = self.max_states == 1
        if len(streams) == 0 and self.is_stateless:
            self.is_const = True
            val = 0
            for i in range(w):
                if outs[i][0] & 1:
                    val |= 1 << i
            self.const_val: Optional[int] = val
        else:
            self.is_const = False
            self.const_val = None
        self.canon_key = (w, streams, outs, nexts)

    def __hash__(self) -> int:
        return hash(self.canon_key)

    def __eq__(self, other: object) -> bool:
        return isinstance(other, BitMachine) and self.canon_key == other.canon_key


def _signed_rep(c: int, w: int) -> int:
    """Return unique representative of c mod 2^w in (-2^(w-1), 2^(w-1)]."""
    mask = (1 << w) - 1
    u = c & mask
    half = 1 << (w - 1)
    return u - (1 << w) if u > half else u


def _make_const_bit(val: int, w: int) -> BitMachine:
    outs = tuple((((val >> i) & 1),) for i in range(w))
    nexts = tuple(((0,),) for _ in range(w - 1)) + (None,)
    return BitMachine(w, (), outs, nexts)


def _make_var_bit(stream_id: int, w: int) -> BitMachine:
    # For single stream (t=1, S=2): sigma=0 -> 0, sigma=1 -> 1 => out_mask = 0b10 = 2
    outs = tuple((2,) for _ in range(w))
    nexts = tuple(((0, 0),) for _ in range(w - 1)) + (None,)
    return BitMachine(w, (stream_id,), outs, nexts)


def _minimize_bit_machine(
    w: int,
    streams: Tuple[int, ...],
    raw_outs: List[List[int]],
    raw_nexts: List[Optional[List[Tuple[int, ...]]]],
    deadline: float,
) -> BitMachine:
    """Minimize layered Mealy machine (backward signature merge + forward BFS canonical numbering + dummy stream pruning)."""
    t = len(streams)
    S = 1 << t
    if w == 0:
        return BitMachine(0, (), (), ())

    # 1. Backward Myhill-Nerode minimization from layer w-1 down to 0
    # Remap layer i+1 IDs as we sweep backward.
    min_outs: List[List[int]] = [[] for _ in range(w)]
    min_nexts: List[Optional[List[Tuple[int, ...]]]] = [None] * w
    next_remap: Optional[List[int]] = None

    for i in range(w - 1, -1, -1):
        if (i & 7) == 0 and time.perf_counter() > deadline:
            raise ProverTimeout()
        layer_o = raw_outs[i]
        layer_n = raw_nexts[i]
        sig_to_id: Dict[tuple, int] = {}
        cur_remap = [0] * len(layer_o)
        new_o: List[int] = []
        new_n: Optional[List[Tuple[int, ...]]] = [] if i < w - 1 else None

        if i == w - 1:
            for q, om in enumerate(layer_o):
                sig = (om,)
                nid = sig_to_id.get(sig)
                if nid is None:
                    nid = len(new_o)
                    sig_to_id[sig] = nid
                    new_o.append(om)
                cur_remap[q] = nid
        else:
            assert layer_n is not None and next_remap is not None and new_n is not None
            for q, om in enumerate(layer_o):
                nt = tuple(next_remap[nxt] for nxt in layer_n[q])
                sig = (om, nt)
                nid = sig_to_id.get(sig)
                if nid is None:
                    nid = len(new_o)
                    sig_to_id[sig] = nid
                    new_o.append(om)
                    new_n.append(nt)
                cur_remap[q] = nid

        min_outs[i] = new_o
        min_nexts[i] = new_n
        next_remap = cur_remap

    # 2. Forward reachable canonical BFS numbering from state 0 at layer 0
    assert next_remap is not None
    cur_order: List[int] = [next_remap[0]]
    canon_outs: List[Tuple[int, ...]] = []
    canon_nexts: List[Optional[Tuple[Tuple[int, ...], ...]]] = []

    for i in range(w):
        if i == w - 1:
            canon_outs.append(tuple(min_outs[i][old_q] for old_q in cur_order))
            canon_nexts.append(None)
        else:
            layer_n = min_nexts[i]
            assert layer_n is not None
            next_seen: Dict[int, int] = {}
            next_order: List[int] = []
            c_o: List[int] = []
            c_n: List[Tuple[int, ...]] = []
            for old_q in cur_order:
                c_o.append(min_outs[i][old_q])
                nt = layer_n[old_q]
                mapped: List[int] = []
                for nxt in nt:
                    nid = next_seen.get(nxt)
                    if nid is None:
                        nid = len(next_order)
                        next_seen[nxt] = nid
                        next_order.append(nxt)
                    mapped.append(nid)
                c_n.append(tuple(mapped))
            canon_outs.append(tuple(c_o))
            canon_nexts.append(tuple(c_n))
            cur_order = next_order

    # 3. Prune dummy input streams that never affect any output or transition across all layers
    if t > 0:
        used_bits: List[int] = []
        for bit in range(t):
            step = 1 << bit
            depends = False
            for i in range(w):
                for om in canon_outs[i]:
                    # Check if bit-flipped pairs in om differ
                    for base in range(0, S, step << 1):
                        lo = (om >> base) & ((1 << step) - 1)
                        hi = (om >> (base + step)) & ((1 << step) - 1)
                        if lo != hi:
                            depends = True
                            break
                    if depends:
                        break
                if depends:
                    break
                if i < w - 1:
                    ln = canon_nexts[i]
                    assert ln is not None
                    for nt in ln:
                        for base in range(0, S, step << 1):
                            if nt[base : base + step] != nt[base + step : base + (step << 1)]:
                                depends = True
                                break
                        if depends:
                            break
                if depends:
                    break
            if depends:
                used_bits.append(bit)

        if len(used_bits) < t:
            new_streams = tuple(streams[b] for b in used_bits)
            new_S = 1 << len(used_bits)
            # Map each new_sigma to a representative old_sigma (dummy bits set to 0)
            rep_old: List[int] = []
            for ns in range(new_S):
                osig = 0
                for nb, ob in enumerate(used_bits):
                    if (ns >> nb) & 1:
                        osig |= 1 << ob
                rep_old.append(osig)
            pruned_outs: List[Tuple[int, ...]] = []
            pruned_nexts: List[Optional[Tuple[Tuple[int, ...], ...]]] = []
            for i in range(w):
                po = []
                for om in canon_outs[i]:
                    nom = 0
                    for ns, osig in enumerate(rep_old):
                        if (om >> osig) & 1:
                            nom |= 1 << ns
                    po.append(nom)
                pruned_outs.append(tuple(po))
                if i < w - 1:
                    ln = canon_nexts[i]
                    assert ln is not None
                    pruned_nexts.append(tuple(tuple(nt[osig] for osig in rep_old) for nt in ln))
                else:
                    pruned_nexts.append(None)
            return BitMachine(w, new_streams, tuple(pruned_outs), tuple(pruned_nexts))

    return BitMachine(w, streams, tuple(canon_outs), tuple(canon_nexts))


def _proj_map(sub_streams: Tuple[int, ...], target_streams: Tuple[int, ...]) -> List[int]:
    """Return list mapping sigma_target in 0..2^|target|-1 -> sigma_sub in 0..2^|sub|-1."""
    pos_in_target = [target_streams.index(s) for s in sub_streams]
    S_t = 1 << len(target_streams)
    out = [0] * S_t
    for sig in range(S_t):
        sub_sig = 0
        for sb, tb in enumerate(pos_in_target):
            if (sig >> tb) & 1:
                sub_sig |= 1 << sb
        out[sig] = sub_sig
    return out


def _lift_mask(om: int, pmap: List[int]) -> int:
    """Expand output bitmask `om` over sub_streams to target_streams using pmap."""
    res = 0
    for sig, sub_sig in enumerate(pmap):
        if (om >> sub_sig) & 1:
            res |= 1 << sig
    return res


def bit_not(b: BitMachine) -> BitMachine:
    """Bitwise NOT of a BitMachine (preserves minimality and state count)."""
    S = 1 << len(b.streams)
    all_ones = (1 << S) - 1
    outs = tuple(tuple(om ^ all_ones for om in layer) for layer in b.outs)
    return BitMachine(b.w, b.streams, outs, b.nexts)


def bit_binary_op(
    op: str,
    b1: BitMachine,
    b2: BitMachine,
    cfg: ProverConfig,
    deadline: float,
) -> BitMachine:
    """Synchronized product + bitwise AND/OR/XOR + minimization."""
    assert b1.w == b2.w
    w = b1.w
    streams = tuple(sorted(set(b1.streams) | set(b2.streams)))
    if len(streams) > cfg.alphabet_cap:
        raise AlphabetCapExceeded()
    S = 1 << len(streams)
    pm1 = _proj_map(b1.streams, streams) if b1.streams != streams else None
    pm2 = _proj_map(b2.streams, streams) if b2.streams != streams else None

    def lift1(om: int) -> int:
        return om if pm1 is None else _lift_mask(om, pm1)

    def lift2(om: int) -> int:
        return om if pm2 is None else _lift_mask(om, pm2)

    # Fast path: both stateless (1 state per layer)
    if b1.is_stateless and b2.is_stateless:
        raw_outs: List[List[int]] = []
        raw_nexts: List[Optional[List[Tuple[int, ...]]]] = []
        zero_nxt = (0,) * S
        for i in range(w):
            m1 = lift1(b1.outs[i][0])
            m2 = lift2(b2.outs[i][0])
            if op == "AND":
                m = m1 & m2
            elif op == "OR":
                m = m1 | m2
            elif op == "XOR":
                m = m1 ^ m2
            else:
                raise ValueError(op)
            raw_outs.append([m])
            raw_nexts.append([zero_nxt] if i < w - 1 else None)
        return _minimize_bit_machine(w, streams, raw_outs, raw_nexts, deadline)

    # General forward reachable product construction
    cur_states: List[Tuple[int, int]] = [(0, 0)]
    raw_outs = []
    raw_nexts = []

    for i in range(w):
        if time.perf_counter() > deadline:
            raise ProverTimeout()
        if len(cur_states) > cfg.state_cap:
            raise StateCapExceeded()

        layer_o: List[int] = []
        if i == w - 1:
            for q1, q2 in cur_states:
                m1 = lift1(b1.outs[i][q1])
                m2 = lift2(b2.outs[i][q2])
                layer_o.append(m1 & m2 if op == "AND" else (m1 | m2 if op == "OR" else m1 ^ m2))
            raw_outs.append(layer_o)
            raw_nexts.append(None)
        else:
            n1 = b1.nexts[i]
            n2 = b2.nexts[i]
            assert n1 is not None and n2 is not None
            next_id_map: Dict[Tuple[int, int], int] = {}
            next_states: List[Tuple[int, int]] = []
            layer_n: List[Tuple[int, ...]] = []
            for q1, q2 in cur_states:
                m1 = lift1(b1.outs[i][q1])
                m2 = lift2(b2.outs[i][q2])
                layer_o.append(m1 & m2 if op == "AND" else (m1 | m2 if op == "OR" else m1 ^ m2))
                t1 = n1[q1]
                t2 = n2[q2]
                nt: List[int] = [0] * S
                for sig in range(S):
                    s1 = sig if pm1 is None else pm1[sig]
                    s2 = sig if pm2 is None else pm2[sig]
                    pair = (t1[s1], t2[s2])
                    nid = next_id_map.get(pair)
                    if nid is None:
                        nid = len(next_states)
                        if nid >= cfg.state_cap:
                            raise StateCapExceeded()
                        next_id_map[pair] = nid
                        next_states.append(pair)
                    nt[sig] = nid
                layer_n.append(tuple(nt))
            raw_outs.append(layer_o)
            raw_nexts.append(layer_n)
            cur_states = next_states

    return _minimize_bit_machine(w, streams, raw_outs, raw_nexts, deadline)


def bit_shift_left_const(b: BitMachine, shift: int, target_w: int, cfg: ProverConfig, deadline: float) -> BitMachine:
    """Construct exact BitMachine for (b << shift) mod 2^target_w using an s-bit shift register."""
    if shift <= 0:
        return b
    if shift >= target_w:
        return _make_const_bit(0, target_w)
    # b must have width >= target_w - shift; we only consume layers 0..effective_w-1 of b.
    eff_w = target_w - shift
    streams = b.streams
    S = 1 << len(streams)

    # State at layer i: (q_b, buf) where q_b = -1 once i >= eff_w, buf holds min(i, shift) buffered output bits
    # (oldest bit in LSB of buf, newest bit pushed at bit position min(i, shift) - 1 or shift - 1).
    cur_states: List[Tuple[int, int]] = [(0, 0)]
    raw_outs: List[List[int]] = []
    raw_nexts: List[Optional[List[Tuple[int, ...]]]] = []
    all_ones = (1 << S) - 1

    for i in range(target_w):
        if time.perf_counter() > deadline:
            raise ProverTimeout()
        if len(cur_states) > cfg.state_cap:
            raise StateCapExceeded()

        layer_o: List[int] = []
        if i == target_w - 1:
            # Emit oldest bit of buf (or 0 if shift > i, impossible since shift < target_w and i = target_w - 1)
            for _qb, buf in cur_states:
                layer_o.append(all_ones if (buf & 1) else 0)
            raw_outs.append(layer_o)
            raw_nexts.append(None)
        else:
            next_map: Dict[Tuple[int, int], int] = {}
            next_states: List[Tuple[int, int]] = []
            layer_n: List[Tuple[int, ...]] = []
            b_layer_n = b.nexts[i] if i < eff_w - 1 else None
            pushed = min(i, eff_w)
            rem_after_pop = pushed - max(0, i + 1 - shift)
            for qb, buf in cur_states:
                if i < shift:
                    out_bit = 0
                    popped_buf = buf
                else:
                    out_bit = buf & 1
                    popped_buf = buf >> 1
                layer_o.append(all_ones if out_bit else 0)
                if i < eff_w:
                    om_b = b.outs[i][qb]
                    tb = b_layer_n[qb] if b_layer_n is not None else None
                    nt: List[int] = [0] * S
                    for sig in range(S):
                        bit_in = (om_b >> sig) & 1
                        nbuf = popped_buf | (bit_in << rem_after_pop)
                        nqb = tb[sig] if tb is not None else -1
                        st = (nqb, nbuf)
                        nid = next_map.get(st)
                        if nid is None:
                            nid = len(next_states)
                            if nid >= cfg.state_cap:
                                raise StateCapExceeded()
                            next_map[st] = nid
                            next_states.append(st)
                        nt[sig] = nid
                    layer_n.append(tuple(nt))
                else:
                    # Input ignored; keep or drain buffer depending on whether i >= shift
                    st = (-1, popped_buf)
                    nid = next_map.get(st)
                    if nid is None:
                        nid = len(next_states)
                        if nid >= cfg.state_cap:
                            raise StateCapExceeded()
                        next_map[st] = nid
                        next_states.append(st)
                    layer_n.append((nid,) * S)
            raw_outs.append(layer_o)
            raw_nexts.append(layer_n)
            cur_states = next_states

    return _minimize_bit_machine(target_w, streams, raw_outs, raw_nexts, deadline)


@dataclass
class WeightedExpr:
    """WEIGHTED form: K + sum_j c_j * B_j (mod 2^w), with canonicalized atoms."""

    w: int
    K: int
    terms: Dict[BitMachine, int] = field(default_factory=dict)  # BitMachine -> coeff in [1, 2^w - 1]

    @staticmethod
    def const(w: int, val: int) -> "WeightedExpr":
        return WeightedExpr(w, val & ((1 << w) - 1), {})

    @staticmethod
    def from_bit(b: BitMachine) -> "WeightedExpr":
        if b.is_const:
            assert b.const_val is not None
            return WeightedExpr.const(b.w, b.const_val)
        return WeightedExpr(b.w, 0, {b: 1 & ((1 << b.w) - 1)} if b.w > 0 else {})

    def is_pure_const(self) -> bool:
        return len(self.terms) == 0

    def add(self, other: "WeightedExpr") -> "WeightedExpr":
        assert self.w == other.w
        mask = (1 << self.w) - 1
        out_terms = dict(self.terms)
        for b, c in other.terms.items():
            nc = (out_terms.get(b, 0) + c) & mask
            if nc == 0:
                out_terms.pop(b, None)
            else:
                out_terms[b] = nc
        return WeightedExpr(self.w, (self.K + other.K) & mask, out_terms)

    def scale(self, factor: int) -> "WeightedExpr":
        mask = (1 << self.w) - 1
        f = factor & mask
        if f == 0:
            return WeightedExpr.const(self.w, 0)
        if f == 1:
            return WeightedExpr(self.w, self.K, dict(self.terms))
        out_terms: Dict[BitMachine, int] = {}
        for b, c in self.terms.items():
            nc = (c * f) & mask
            if nc != 0:
                out_terms[b] = nc
        return WeightedExpr(self.w, (self.K * f) & mask, out_terms)

    def neg(self) -> "WeightedExpr":
        return self.scale(-1)

    def sub(self, other: "WeightedExpr") -> "WeightedExpr":
        return self.add(other.neg())

    def bit_not_weighted(self) -> "WeightedExpr":
        # ~W == -1 - W (mod 2^w)
        mask = (1 << self.w) - 1
        neg_w = self.neg()
        return WeightedExpr(self.w, (neg_w.K - 1) & mask, neg_w.terms)


def _carry_determinize_core(
    w: int,
    K: int,
    atoms: List[BitMachine],
    signed_coeffs: List[int],
    cfg: ProverConfig,
    deadline: float,
) -> BitMachine:
    """Core carry determinization of K + sum_j signed_coeffs[j] * atoms[j] (mod 2^w)."""
    streams = tuple(sorted({s for b in atoms for s in b.streams}))
    if len(streams) > cfg.alphabet_cap:
        raise AlphabetCapExceeded()
    S = 1 << len(streams)
    pmaps = [None if b.streams == streams else _proj_map(b.streams, streams) for b in atoms]

    # Split into stateful vs stateless atoms so stateless atoms do not expand product tuples.
    stateful_idx = [j for j, b in enumerate(atoms) if not b.is_stateless]
    stateless_idx = [j for j, b in enumerate(atoms) if b.is_stateless]

    # Pre-lift stateless atom output masks for every layer
    # State at layer i: (q_stateful_tuple, carry_mod_2^(w-i))
    init_q = (0,) * len(stateful_idx)
    cur_states: List[Tuple[Tuple[int, ...], int]] = [(init_q, 0)]
    raw_outs: List[List[int]] = []
    raw_nexts: List[Optional[List[Tuple[int, ...]]]] = []

    for i in range(w):
        if time.perf_counter() > deadline:
            raise ProverTimeout()
        if len(cur_states) > cfg.state_cap:
            raise StateCapExceeded()

        k_i = (K >> i) & 1
        # Precompute stateless sum[sig] = k_i + sum_{j stateless} c_j * b_{j,i}(sig)
        base_sum = [k_i] * S
        for j in stateless_idx:
            c = signed_coeffs[j]
            om = atoms[j].outs[i][0]
            pm = pmaps[j]
            if pm is None:
                for sig in range(S):
                    if (om >> sig) & 1:
                        base_sum[sig] += c
            else:
                for sig in range(S):
                    if (om >> pm[sig]) & 1:
                        base_sum[sig] += c

        rem_bits = w - i - 1
        next_carry_mask = (1 << rem_bits) - 1 if rem_bits > 0 else 0
        # To keep integer carries small (signed around 0), use signed residue in (-2^(rem_bits-1), 2^(rem_bits-1)]
        # Wait: modulo equivalence (Lemma 1 in THEORY.md) holds for ANY congruent representative, and unsigned
        # mask C & next_carry_mask has exact same cardinality AND avoids negative wrap issues!
        # Let's verify: (C + 2^m + s) // 2 = (C + s) // 2 + 2^(m-1) == (C + s) // 2 (mod 2^(m-1))! Exact!
        layer_o: List[int] = []
        if i == w - 1:
            for q_tup, carry in cur_states:
                om_out = 0
                for sig in range(S):
                    tot = carry + base_sum[sig]
                    for pos, j in enumerate(stateful_idx):
                        pm = pmaps[j]
                        sub_sig = sig if pm is None else pm[sig]
                        if (atoms[j].outs[i][q_tup[pos]] >> sub_sig) & 1:
                            tot += signed_coeffs[j]
                    if tot & 1:
                        om_out |= 1 << sig
                layer_o.append(om_out)
            raw_outs.append(layer_o)
            raw_nexts.append(None)
        else:
            next_map: Dict[Tuple[Tuple[int, ...], int], int] = {}
            next_states: List[Tuple[Tuple[int, ...], int]] = []
            layer_n: List[Tuple[int, ...]] = []
            for q_tup, carry in cur_states:
                om_out = 0
                nt: List[int] = [0] * S
                for sig in range(S):
                    tot = carry + base_sum[sig]
                    nq_list: List[int] = []
                    for pos, j in enumerate(stateful_idx):
                        pm = pmaps[j]
                        sub_sig = sig if pm is None else pm[sig]
                        qj = q_tup[pos]
                        if (atoms[j].outs[i][qj] >> sub_sig) & 1:
                            tot += signed_coeffs[j]
                        ln_j = atoms[j].nexts[i]
                        assert ln_j is not None
                        nq_list.append(ln_j[qj][sub_sig])
                    if tot & 1:
                        om_out |= 1 << sig
                    c_next = (tot >> 1) & next_carry_mask
                    st = (tuple(nq_list), c_next)
                    nid = next_map.get(st)
                    if nid is None:
                        nid = len(next_states)
                        if nid >= cfg.state_cap:
                            raise StateCapExceeded()
                        next_map[st] = nid
                        next_states.append(st)
                    nt[sig] = nid
                layer_o.append(om_out)
                layer_n.append(tuple(nt))
            raw_outs.append(layer_o)
            raw_nexts.append(layer_n)
            cur_states = next_states

    return _minimize_bit_machine(w, streams, raw_outs, raw_nexts, deadline)


def _truncate_bit_machine(b: BitMachine, new_w: int, deadline: float) -> BitMachine:
    """Truncate a BitMachine of width w >= new_w to its lowest new_w layers and minimize."""
    if new_w == b.w:
        return b
    raw_outs = [list(b.outs[i]) for i in range(new_w)]
    raw_nexts: List[Optional[List[Tuple[int, ...]]]] = [
        list(b.nexts[i]) if i < new_w - 1 else None for i in range(new_w)
    ]
    return _minimize_bit_machine(new_w, b.streams, raw_outs, raw_nexts, deadline)


def weighted_to_bit(
    W: WeightedExpr,
    cfg: ProverConfig,
    deadline: float,
) -> BitMachine:
    """Convert WEIGHTED form to minimized BIT form (with signed reps + common 2^s shift factoring)."""
    w = W.w
    mask = (1 << w) - 1
    K = W.K & mask

    # Pure constant
    if not W.terms:
        return _make_const_bit(K, w)

    # Trivial single atom: 1 * B (K == 0)
    if len(W.terms) == 1:
        (b_only, c_only) = next(iter(W.terms.items()))
        if K == 0 and c_only == 1:
            return b_only
        # Exact bitwise NOT: -1 - B == ~B (stateless-preserving!)
        if K == mask and c_only == mask:
            return bit_not(b_only)

    if not cfg.enable_carry_det:
        # Without carry determinization (A3/A4), no arithmetic sum can be lowered to BIT
        raise StateCapExceeded("carry_det_disabled")

    atoms = list(W.terms.keys())
    signed_coeffs = [_signed_rep(W.terms[b], w) for b in atoms]

    # Factor out common power of 2: s = min_j v_2(signed_coeffs[j])
    # So K + 2^s * sum(a_j * B_j) mod 2^w: determinize sum(a_j * B_j) on (w - s) bits first,
    # shift left by s, then add K if K != 0.
    common_tz = w
    for sc in signed_coeffs:
        tz = (sc & -sc).bit_length() - 1
        if tz < common_tz:
            common_tz = tz
            if common_tz == 0:
                break

    if common_tz >= w:
        return _make_const_bit(K, w)

    if common_tz > 0:
        eff_w = w - common_tz
        reduced_atoms = [_truncate_bit_machine(b, eff_w, deadline) for b in atoms]
        reduced_coeffs = [sc >> common_tz for sc in signed_coeffs]
        # Reduce coefficients to signed rep mod 2^eff_w
        reduced_coeffs = [_signed_rep(c, eff_w) for c in reduced_coeffs]
        inner_bit = _carry_determinize_core(eff_w, 0, reduced_atoms, reduced_coeffs, cfg, deadline)
        shifted = bit_shift_left_const(inner_bit, common_tz, w, cfg, deadline)
        if K == 0:
            return shifted
        # Adding constant K adds at most 2 carry states per layer
        return _carry_determinize_core(w, K, [shifted], [1], cfg, deadline)

    return _carry_determinize_core(w, K, atoms, signed_coeffs, cfg, deadline)


def check_weighted_zero(
    D: WeightedExpr,
    cfg: ProverConfig,
    deadline: float,
) -> Tuple[str, Optional[str], Optional[Tuple[Tuple[int, ...], List[int], List[int]]], int]:
    """Decide whether D == 0 (mod 2^w) using backward potential-function DP.

    Returns:
      (status, reason, cex_witness, product_max_states)
      where status in {"EQUAL", "CONFLICT", "UNKNOWN"}.
      When status == "CONFLICT", cex_witness is (streams, assignment_a, assignment_b)
      where at least one of assignment_a, assignment_b makes D != 0 mod 2^w.
    """
    w = D.w
    mask = (1 << w) - 1
    K = D.K & mask

    if not D.terms:
        if K == 0:
            return "EQUAL", None, None, 1
        return "CONFLICT", None, ((), [], []), 1

    atoms = list(D.terms.keys())
    coeffs = [D.terms[b] & mask for b in atoms]
    streams = tuple(sorted({s for b in atoms for s in b.streams}))
    if len(streams) > cfg.alphabet_cap:
        return "UNKNOWN", "alphabet_cap", None, 1

    t = len(streams)
    S = 1 << t
    pmaps = [None if b.streams == streams else _proj_map(b.streams, streams) for b in atoms]
    stateful_idx = [j for j, b in enumerate(atoms) if not b.is_stateless]
    stateless_idx = [j for j, b in enumerate(atoms) if b.is_stateless]

    # Fast path: all atoms stateless (|R_i| = 1 for all layers -> MSiMBA / Zhou specialization!)
    if not stateful_idx:
        U_next = 0
        for i in range(w - 1, -1, -1):
            if (i & 7) == 0 and time.perf_counter() > deadline:
                raise ProverTimeout()
            mod_mask = (1 << (w - i)) - 1
            # Compute g_i(sigma) for all sigma in 0..S-1
            g = [0] * S
            for j in stateless_idx:
                c = coeffs[j] & mod_mask
                om = atoms[j].outs[i][0]
                pm = pmaps[j]
                if pm is None:
                    for sig in range(S):
                        if (om >> sig) & 1:
                            g[sig] = (g[sig] + c) & mod_mask
                else:
                    for sig in range(S):
                        if (om >> pm[sig]) & 1:
                            g[sig] = (g[sig] + c) & mod_mask
            shift_u = (2 * U_next) & mod_mask
            v0 = (g[0] + shift_u) & mod_mask
            conflict_sig = -1
            for sig in range(1, S):
                vs = (g[sig] + shift_u) & mod_mask
                if vs != v0:
                    conflict_sig = sig
                    break
            if conflict_sig != -1:
                # Construct two concrete assignments differing at bit i (prefix 0, suffix 0)
                a_vals = [0] * t
                b_vals = [((conflict_sig >> k) & 1) << i for k in range(t)]
                return "CONFLICT", None, (streams, a_vals, b_vals), 1
            U_next = v0

        if ((K + U_next) & mask) == 0:
            return "EQUAL", None, None, 1
        return "CONFLICT", None, (streams, [0] * t, [0] * t), 1

    # General stateful path: forward reachability + witness prefixes, then backward potential DP.
    init_q = (0,) * len(stateful_idx)
    layers: List[List[Tuple[int, ...]]] = [[init_q]]
    # Store parent pointer (prev_state_idx, prev_sigma) for each reachable state to reconstruct prefix in O(w)
    parents: List[List[Tuple[int, int]]] = [[(-1, -1)]]
    trans: List[List[Tuple[int, ...]]] = []
    prod_max = 1

    for i in range(w - 1):
        if time.perf_counter() > deadline:
            raise ProverTimeout()
        cur_states = layers[i]
        next_map: Dict[Tuple[int, ...], int] = {}
        next_states: List[Tuple[int, ...]] = []
        next_parents: List[Tuple[int, int]] = []
        layer_t: List[Tuple[int, ...]] = []
        for q_idx, q_tup in enumerate(cur_states):
            nt = [0] * S
            for sig in range(S):
                nq_list: List[int] = []
                for pos, j in enumerate(stateful_idx):
                    pm = pmaps[j]
                    sub_sig = sig if pm is None else pm[sig]
                    ln_j = atoms[j].nexts[i]
                    assert ln_j is not None
                    nq_list.append(ln_j[q_tup[pos]][sub_sig])
                nq = tuple(nq_list)
                nid = next_map.get(nq)
                if nid is None:
                    nid = len(next_states)
                    if nid >= cfg.state_cap:
                        return "UNKNOWN", "state_cap", None, max(prod_max, nid)
                    next_map[nq] = nid
                    next_states.append(nq)
                    next_parents.append((q_idx, sig))
                nt[sig] = nid
            layer_t.append(tuple(nt))
        layers.append(next_states)
        parents.append(next_parents)
        trans.append(layer_t)
        if len(next_states) > prod_max:
            prod_max = len(next_states)

    # Backward DP: U_w = [0]
    U_next_vec: List[int] = [0]
    for i in range(w - 1, -1, -1):
        if time.perf_counter() > deadline:
            raise ProverTimeout()
        mod_mask = (1 << (w - i)) - 1
        # Precompute stateless contribution per sigma at layer i
        g_stateless = [0] * S
        for j in stateless_idx:
            c = coeffs[j] & mod_mask
            om = atoms[j].outs[i][0]
            pm = pmaps[j]
            if pm is None:
                for sig in range(S):
                    if (om >> sig) & 1:
                        g_stateless[sig] = (g_stateless[sig] + c) & mod_mask
            else:
                for sig in range(S):
                    if (om >> pm[sig]) & 1:
                        g_stateless[sig] = (g_stateless[sig] + c) & mod_mask

        cur_states = layers[i]
        U_cur: List[int] = [0] * len(cur_states)
        layer_t = trans[i] if i < w - 1 else None

        for q_idx, q_tup in enumerate(cur_states):
            v0 = -1
            for sig in range(S):
                g_val = g_stateless[sig]
                for pos, j in enumerate(stateful_idx):
                    pm = pmaps[j]
                    sub_sig = sig if pm is None else pm[sig]
                    if (atoms[j].outs[i][q_tup[pos]] >> sub_sig) & 1:
                        g_val = (g_val + coeffs[j]) & mod_mask
                u_succ = 0 if layer_t is None else U_next_vec[layer_t[q_idx][sig]]
                val = (g_val + (u_succ << 1)) & mod_mask
                if sig == 0:
                    v0 = val
                elif val != v0:
                    # Reconstruct prefix reaching (i, q_idx), append sig_a=0 vs sig_b=sig, suffix=0
                    prefix_sigs = [0] * i
                    cur_i, cur_q = i, q_idx
                    while cur_i > 0:
                        pq, psig = parents[cur_i][cur_q]
                        prefix_sigs[cur_i - 1] = psig
                        cur_q = pq
                        cur_i -= 1
                    a_vals = [0] * t
                    b_vals = [0] * t
                    for r, psig in enumerate(prefix_sigs):
                        for k in range(t):
                            if (psig >> k) & 1:
                                a_vals[k] |= 1 << r
                                b_vals[k] |= 1 << r
                    for k in range(t):
                        if (sig >> k) & 1:
                            b_vals[k] |= 1 << i
                    return "CONFLICT", None, (streams, a_vals, b_vals), prod_max
            U_cur[q_idx] = v0
        U_next_vec = U_cur

    if ((K + U_next_vec[0]) & mask) == 0:
        return "EQUAL", None, None, prod_max
    return "CONFLICT", None, (streams, [0] * t, [0] * t), prod_max


class _StreamRegistry:
    """Shared out-of-class abstraction & equivalence-dedup registry (identical for A4 and A6)."""

    def __init__(self, n_orig_vars: int, cfg: ProverConfig, deadline: float) -> None:
        self.n_orig_vars = n_orig_vars
        self.cfg = cfg
        self.deadline = deadline
        # Each entry: (stream_id, op_tag, args_tuple_of_WeightedExpr)
        self.entries: List[Tuple[int, str, Tuple[WeightedExpr, ...]]] = []
        self.used_abstraction: bool = False

    @property
    def n_abstract(self) -> int:
        return len(self.entries)

    def _equiv(self, a: WeightedExpr, b: WeightedExpr) -> bool:
        """Recursively prove a == b using the SAME arm's potential-DP prover."""
        diff = a.sub(b)
        st, _, _, _ = check_weighted_zero(diff, self.cfg, self.deadline)
        return st == "EQUAL"

    def intern(self, op_tag: str, args: Tuple[WeightedExpr, ...]) -> BitMachine:
        """Return shared BitMachine stream for an out-of-class term, deduplicating equivalent operands."""
        self.used_abstraction = True
        for sid, e_op, e_args in self.entries:
            if e_op != op_tag or len(e_args) != len(args):
                continue
            if op_tag == "MUL" and len(args) == 2:
                if (self._equiv(args[0], e_args[0]) and self._equiv(args[1], e_args[1])) or (
                    self._equiv(args[0], e_args[1]) and self._equiv(args[1], e_args[0])
                ):
                    return _make_var_bit(sid, self.cfg.w)
            else:
                if all(self._equiv(a, b) for a, b in zip(args, e_args)):
                    return _make_var_bit(sid, self.cfg.w)

        sid = self.n_orig_vars + len(self.entries)
        self.entries.append((sid, op_tag, args))
        return _make_var_bit(sid, self.cfg.w)


def _compile_dag_to_weighted(
    dag: ExprDAG,
    cfg: ProverConfig,
    reg: _StreamRegistry,
    deadline: float,
    stats: Dict[str, int],
) -> WeightedExpr:
    """Compile an ExprDAG bottom-up into WEIGHTED form (tracking max_node_states)."""
    w = cfg.w
    mask = (1 << w) - 1
    w_vals: Dict[int, WeightedExpr] = {}
    # Optional cache of pure-BIT representation for bitwise nodes (preserves A3/A4 purity!)
    bit_cache: Dict[int, BitMachine] = {}

    def get_bit(u: int) -> BitMachine:
        b = bit_cache.get(u)
        if b is not None:
            return b
        wu = w_vals[u]
        # Check A3 constant mask restriction: only 0 and all-1 allowed inside bitwise ops!
        if wu.is_pure_const():
            if not cfg.enable_masks and wu.K not in (0, mask):
                raise StateCapExceeded("mask_disabled_a3")
            b = _make_const_bit(wu.K, w)
            bit_cache[u] = b
            return b
        try:
            b = weighted_to_bit(wu, cfg, deadline)
        except StateCapExceeded:
            if not cfg.enable_abstraction:
                raise
            b = reg.intern("STATE_CAP_OR_ARITH", (wu,))
        stats["max_node_states"] = max(stats["max_node_states"], b.max_states)
        bit_cache[u] = b
        return b

    for u in dag.reachable_nodes():
        if time.perf_counter() > deadline:
            raise ProverTimeout()
        nd = dag.nodes[u]
        op = nd.op

        if op == "VAR":
            b = _make_var_bit(nd.lhs, w)
            bit_cache[u] = b
            w_vals[u] = WeightedExpr.from_bit(b)

        elif op == "CONST":
            c = nd.val & mask
            w_vals[u] = WeightedExpr.const(w, c)
            if cfg.enable_masks or c in (0, mask):
                bit_cache[u] = _make_const_bit(c, w)

        elif op == "NEG":
            w_vals[u] = w_vals[nd.lhs].neg()

        elif op == "NOT":
            wl = w_vals[nd.lhs]
            w_vals[u] = wl.bit_not_weighted()
            # Preserve pure BIT form if child already has a pure BIT form (crucial for A3/A4!)
            if nd.lhs in bit_cache:
                bit_cache[u] = bit_not(bit_cache[nd.lhs])

        elif op == "ADD":
            w_vals[u] = w_vals[nd.lhs].add(w_vals[nd.rhs])

        elif op == "SUB":
            w_vals[u] = w_vals[nd.lhs].sub(w_vals[nd.rhs])

        elif op == "SHL":
            wl = w_vals[nd.lhs]
            wr = w_vals[nd.rhs]
            if wr.is_pure_const():
                sh = wr.K
                if sh >= w:
                    w_vals[u] = WeightedExpr.const(w, 0)
                else:
                    w_vals[u] = wl.scale(1 << sh)
            else:
                if not cfg.enable_abstraction:
                    raise StateCapExceeded("shl_nonconst")
                b = reg.intern("SHL", (wl, wr))
                bit_cache[u] = b
                w_vals[u] = WeightedExpr.from_bit(b)

        elif op == "MUL":
            wl = w_vals[nd.lhs]
            wr = w_vals[nd.rhs]
            if wl.is_pure_const():
                w_vals[u] = wr.scale(wl.K)
            elif wr.is_pure_const():
                w_vals[u] = wl.scale(wr.K)
            else:
                if not cfg.enable_abstraction:
                    raise StateCapExceeded("mul_nonconst")
                # Pull out pure scalar factors c from single-term scaled operands: (c*A) * B = c * (A * B)
                scalar = 1
                fl = wl
                fr = wr
                if fl.K == 0 and len(fl.terms) == 1:
                    (b_only, c_only) = next(iter(fl.terms.items()))
                    scalar = (scalar * c_only) & mask
                    fl = WeightedExpr.from_bit(b_only)
                if fr.K == 0 and len(fr.terms) == 1:
                    (b_only, c_only) = next(iter(fr.terms.items()))
                    scalar = (scalar * c_only) & mask
                    fr = WeightedExpr.from_bit(b_only)
                if scalar == 0:
                    w_vals[u] = WeightedExpr.const(w, 0)
                else:
                    b = reg.intern("MUL", (fl, fr))
                    if scalar == 1:
                        bit_cache[u] = b
                    w_vals[u] = WeightedExpr.from_bit(b).scale(scalar)

        elif op in ("AND", "OR", "XOR"):
            b1 = get_bit(nd.lhs)
            b2 = get_bit(nd.rhs)
            b = bit_binary_op(op, b1, b2, cfg, deadline)
            stats["max_node_states"] = max(stats["max_node_states"], b.max_states)
            bit_cache[u] = b
            w_vals[u] = WeightedExpr.from_bit(b)

        elif op in ("LSHR", "ROTL", "ROTR", "UDIV", "UREM"):
            wl = w_vals[nd.lhs]
            wr = w_vals[nd.rhs]
            if wl.is_pure_const() and wr.is_pure_const():
                # Fold pure constant expression directly via exact reference semantics
                tmp = ExprDAG()
                c_l = tmp.const(wl.K)
                c_r = tmp.const(wr.K)
                tmp.root = tmp.binary(op, c_l, c_r)
                val = eval_dag_scalar(tmp, [], w)
                w_vals[u] = WeightedExpr.const(w, val)
            else:
                if not cfg.enable_abstraction:
                    raise StateCapExceeded(f"out_of_class:{op}")
                b = reg.intern(op, (wl, wr))
                bit_cache[u] = b
                w_vals[u] = WeightedExpr.from_bit(b)
        else:
            raise ValueError(f"Unsupported op {op}")

    return w_vals[dag.root]


def prove_equiv(
    d1: ExprDAG,
    d2: ExprDAG,
    cfg: Optional[ProverConfig] = None,
) -> ProverResult:
    """Prove or refute d1 == d2 (mod 2^w) using carry automata and backward potential DP."""
    t0 = time.perf_counter()
    if cfg is None:
        cfg = ProverConfig()
    deadline = t0 + cfg.timeout_s

    d1, d2, names = align_var_names(d1, d2)
    # Compact active variables only (DIRECTIVE_01 Section 4(2): expand alphabet ONLY on active vars!)
    active = sorted(set(d1.active_var_indices()) | set(d2.active_var_indices()))
    if len(active) > cfg.alphabet_cap:
        return ProverResult(
            verdict="UNKNOWN",
            reason="alphabet_cap",
            elapsed_ms=(time.perf_counter() - t0) * 1000.0,
            n_active_vars=len(active),
        )

    # Remap DAGs to compact active variable indices 0..len(active)-1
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

    reg = _StreamRegistry(len(act_names), cfg, deadline)
    stats = {"max_node_states": 1}

    try:
        w1 = _compile_dag_to_weighted(c1, cfg, reg, deadline, stats)
        w2 = _compile_dag_to_weighted(c2, cfg, reg, deadline, stats)
        diff = w1.sub(w2)
        status, reason, cex_wit, prod_max = check_weighted_zero(diff, cfg, deadline)
    except StateCapExceeded as exc:
        msg = str(exc)
        reason_code = "state_cap"
        if msg in ("carry_det_disabled", "mask_disabled_a3", "mul_nonconst", "shl_nonconst") or msg.startswith(
            "out_of_class:"
        ):
            # When abstraction is disabled (A3/A5) and an unsupported construct is encountered,
            # report exact reason: state_cap vs abstract_conflict (note: DIRECTIVE_01 defines 4 UNKNOWN codes;
            # keep out-of-class under no-abstraction cleanly distinguishable or mapped).
            reason_code = "abstract_conflict" if not cfg.enable_abstraction else "state_cap"
        return ProverResult(
            verdict="UNKNOWN",
            reason=reason_code,
            elapsed_ms=(time.perf_counter() - t0) * 1000.0,
            max_node_states=stats["max_node_states"],
            n_active_vars=len(act_names),
            n_abstract_streams=reg.n_abstract,
        )
    except AlphabetCapExceeded:
        return ProverResult(
            verdict="UNKNOWN",
            reason="alphabet_cap",
            elapsed_ms=(time.perf_counter() - t0) * 1000.0,
            max_node_states=stats["max_node_states"],
            n_active_vars=len(act_names),
            n_abstract_streams=reg.n_abstract,
        )
    except ProverTimeout:
        return ProverResult(
            verdict="UNKNOWN",
            reason="timeout",
            elapsed_ms=(time.perf_counter() - t0) * 1000.0,
            max_node_states=stats["max_node_states"],
            n_active_vars=len(act_names),
            n_abstract_streams=reg.n_abstract,
        )

    elapsed_ms = (time.perf_counter() - t0) * 1000.0

    if status == "EQUAL":
        return ProverResult(
            verdict="PROVED_EQUAL",
            reason=None,
            elapsed_ms=elapsed_ms,
            max_node_states=stats["max_node_states"],
            product_max_states=prod_max,
            n_active_vars=len(act_names),
            n_abstract_streams=reg.n_abstract,
            certificate_layers=cfg.w,
        )

    if status == "UNKNOWN":
        return ProverResult(
            verdict="UNKNOWN",
            reason=reason,
            elapsed_ms=elapsed_ms,
            max_node_states=stats["max_node_states"],
            product_max_states=prod_max,
            n_active_vars=len(act_names),
            n_abstract_streams=reg.n_abstract,
        )

    # status == "CONFLICT": project candidate witnesses onto original active variables and verify via eval_ref!
    assert cex_wit is not None
    wit_streams, vals_a, vals_b = cex_wit
    mask = (1 << cfg.w) - 1
    for cand_vals in (vals_a, vals_b):
        env_act = [0] * len(act_names)
        for sid, val in zip(wit_streams, cand_vals):
            if sid < len(act_names):
                env_act[sid] = val & mask
        if eval_dag_scalar(c1, env_act, cfg.w) != eval_dag_scalar(c2, env_act, cfg.w):
            # Map back to full variable dictionary
            cex_dict = {nm: 0 for nm in names}
            for nm, val in zip(act_names, env_act):
                cex_dict[nm] = val
            return ProverResult(
                verdict="REFUTED",
                reason=None,
                counterexample=cex_dict,
                elapsed_ms=elapsed_ms,
                max_node_states=stats["max_node_states"],
                product_max_states=prod_max,
                n_active_vars=len(act_names),
                n_abstract_streams=reg.n_abstract,
            )

    # If no concrete counterexample confirmed on original variables:
    # Under abstraction this is expected (spurious conflict on abstracted stream).
    if reg.used_abstraction:
        return ProverResult(
            verdict="UNKNOWN",
            reason="abstract_conflict",
            elapsed_ms=elapsed_ms,
            max_node_states=stats["max_node_states"],
            product_max_states=prod_max,
            n_active_vars=len(act_names),
            n_abstract_streams=reg.n_abstract,
        )
    raise AssertionError(
        f"Internal soundness error: unabstracted potential conflict yielded no valid counterexample on w={cfg.w}"
    )


def make_arm_config(arm: str, w: int = 64, state_cap: int = 4096, alphabet_cap: int = 12, timeout_s: float = 10.0) -> ProverConfig:
    """Factory for standard arms A3, A4, A5, A6."""
    if arm == "A3":
        return ProverConfig(
            w=w,
            state_cap=state_cap,
            alphabet_cap=alphabet_cap,
            enable_carry_det=False,
            enable_masks=False,
            enable_abstraction=False,
            timeout_s=timeout_s,
        )
    if arm == "A4":
        return ProverConfig(
            w=w,
            state_cap=state_cap,
            alphabet_cap=alphabet_cap,
            enable_carry_det=False,
            enable_masks=True,
            enable_abstraction=True,
            timeout_s=timeout_s,
        )
    if arm == "A5":
        return ProverConfig(
            w=w,
            state_cap=state_cap,
            alphabet_cap=alphabet_cap,
            enable_carry_det=True,
            enable_masks=True,
            enable_abstraction=False,
            timeout_s=timeout_s,
        )
    if arm == "A6":
        return ProverConfig(
            w=w,
            state_cap=state_cap,
            alphabet_cap=alphabet_cap,
            enable_carry_det=True,
            enable_masks=True,
            enable_abstraction=True,
            timeout_s=timeout_s,
        )
    raise ValueError(f"Unknown automaton arm: {arm}")
