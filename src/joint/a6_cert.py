"""Certifying A6 carry-automaton prover with full bisimulation + potential-function certificates.

Every automaton operation (VAR, CONST, NOT, BITWISE product, CARRY_DET, TRUNC, SHL_CONST)
records a dedicated derivation entry with an exact layered bisimulation homomorphism witness
`state_map` proving the operation yields `atoms[atom_id]` (even when distinct operations
minimize to the same canonical BitMachine!). The root potential DP emits the reachable product
state table and potential vector U[i][q] (mod 2^(w-i)).

Verified end-to-end by src/cert_verify/verify_a6.py with ZERO prover imports.
"""

from __future__ import annotations

import time
from dataclasses import dataclass
from typing import Any, Dict, List, Optional, Tuple

from src.automata import (
    AlphabetCapExceeded,
    BitMachine,
    ProverConfig,
    ProverTimeout,
    StateCapExceeded,
    WeightedExpr,
    _lift_mask,
    _make_const_bit,
    _make_var_bit,
    _proj_map,
    _signed_rep,
    bit_not,
)
from src.eval_ref import eval_dag_scalar
from src.ir import ExprDAG, align_var_names
from src.joint.common import eval_const_z, has_negative_const_shift


@dataclass
class A6CertResult:
    verdict: str  # "PROVED_EQUAL", "REFUTED", "UNKNOWN"
    reason: Optional[str]
    counterexample: Optional[Dict[str, int]] = None
    cert_obj: Optional[Dict[str, Any]] = None
    elapsed_ms: float = 0.0
    max_node_states: int = 1
    product_max_states: int = 1


def _minimize_with_map(
    w: int,
    streams: Tuple[int, ...],
    raw_outs: List[List[int]],
    raw_nexts: List[Optional[List[Tuple[int, ...]]]],
    deadline: float,
) -> Tuple[BitMachine, List[List[int]]]:
    """Minimize layered Mealy machine AND return raw_to_canon[i][raw_q] -> canon_q for every layer i."""
    t = len(streams)
    S = 1 << t
    if w == 0:
        return BitMachine(0, (), (), ()), []

    # Fast path: already 1 state per layer (stateless!) -> skip Myhill-Nerode & BFS completely!
    if all(len(lo) == 1 for lo in raw_outs):
        raw_to_canon = [[0] for _ in range(w)]
        if t == 0:
            canon_outs = tuple((lo[0],) for lo in raw_outs)
            z_nxt = ((0,),)
            canon_nexts: Tuple[Optional[Tuple[Tuple[int, ...], ...]], ...] = (z_nxt,) * (w - 1) + (None,)
            return BitMachine(w, (), canon_outs, canon_nexts), raw_to_canon
        # Check which input bits actually affect any layer output mask using fast bit-shifted XOR masks!
        used_bits: List[int] = []
        for bit in range(t):
            step = 1 << bit
            # Build alternating mask of blocks of `step` 1s and `step` 0s over S bits
            block_mask = 0
            for base in range(0, S, step << 1):
                block_mask |= ((1 << step) - 1) << base
            depends = False
            for lo in raw_outs:
                om = lo[0]
                if (om & block_mask) != ((om >> step) & block_mask):
                    depends = True
                    break
            if depends:
                used_bits.append(bit)
        if len(used_bits) == t:
            canon_outs = tuple((lo[0],) for lo in raw_outs)
            z_nxt = ((0,) * S,)
            canon_nexts = (z_nxt,) * (w - 1) + (None,)
            return BitMachine(w, streams, canon_outs, canon_nexts), raw_to_canon
        new_streams = tuple(streams[b] for b in used_bits)
        new_S = 1 << len(used_bits)
        rep_old: List[int] = []
        for ns in range(new_S):
            osig = 0
            for nb, ob in enumerate(used_bits):
                if (ns >> nb) & 1:
                    osig |= 1 << ob
            rep_old.append(osig)
        pruned_outs: List[Tuple[int, ...]] = []
        for lo in raw_outs:
            om = lo[0]
            nom = 0
            for ns, osig in enumerate(rep_old):
                if (om >> osig) & 1:
                    nom |= 1 << ns
            pruned_outs.append((nom,))
        z_nxt = ((0,) * new_S,)
        canon_nexts = (z_nxt,) * (w - 1) + (None,)
        return BitMachine(w, new_streams, tuple(pruned_outs), canon_nexts), raw_to_canon

    min_outs: List[List[int]] = [[] for _ in range(w)]
    min_nexts: List[Optional[List[Tuple[int, ...]]]] = [None] * w
    raw_to_min: List[List[int]] = [[] for _ in range(w)]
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
        raw_to_min[i] = cur_remap
        next_remap = cur_remap

    assert next_remap is not None
    cur_order: List[int] = [next_remap[0]]
    canon_outs: List[Tuple[int, ...]] = []
    canon_nexts: List[Optional[Tuple[Tuple[int, ...], ...]]] = []
    raw_to_canon: List[List[int]] = [[] for _ in range(w)]

    for i in range(w):
        min_to_canon = {old_q: c_id for c_id, old_q in enumerate(cur_order)}
        raw_to_canon[i] = [min_to_canon[mq] for mq in raw_to_min[i]]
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

    if t > 0:
        used_bits: List[int] = []
        for bit in range(t):
            step = 1 << bit
            depends = False
            for i in range(w):
                for om in canon_outs[i]:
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
            return BitMachine(w, new_streams, tuple(pruned_outs), tuple(pruned_nexts)), raw_to_canon

    return BitMachine(w, streams, tuple(canon_outs), tuple(canon_nexts)), raw_to_canon


class AtomProofBuilder:
    """Builds deduplicated BitMachines AND records a verifiable derivation for every distinct operation."""

    def __init__(self, w: int, cfg: ProverConfig, deadline: float) -> None:
        self.w = w
        self.cfg = cfg
        self.deadline = deadline
        self.atoms: List[BitMachine] = []
        self.atom_to_id: Dict[BitMachine, int] = {}
        self.derivations: List[Dict[str, Any]] = []
        self._deriv_dedup: Dict[tuple, int] = {}
        self.max_node_states: int = 1

    def _intern_atom(self, b: BitMachine) -> int:
        aid = self.atom_to_id.get(b)
        if aid is not None:
            return aid
        aid = len(self.atoms)
        self.atoms.append(b)
        self.atom_to_id[b] = aid
        self.max_node_states = max(self.max_node_states, b.max_states)
        return aid

    def _record_deriv(self, dedup_key: tuple, b: BitMachine, spec: Dict[str, Any]) -> Tuple[BitMachine, int]:
        aid = self._intern_atom(b)
        did = self._deriv_dedup.get(dedup_key)
        if did is not None:
            return self.atoms[aid], did
        did = len(self.derivations)
        rec = dict(spec)
        rec["deriv_id"] = did
        rec["atom_id"] = aid
        self.derivations.append(rec)
        self._deriv_dedup[dedup_key] = did
        return self.atoms[aid], did

    def make_var(self, stream_id: int) -> Tuple[BitMachine, int]:
        b = _make_var_bit(stream_id, self.w)
        return self._record_deriv(
            ("VAR", stream_id, self.w), b, {"kind": "VAR", "stream": stream_id, "width": self.w}
        )

    def make_const(self, val: int, w: Optional[int] = None) -> Tuple[BitMachine, int]:
        ww = self.w if w is None else w
        v = val & ((1 << ww) - 1)
        b = _make_const_bit(v, ww)
        return self._record_deriv(("CONST", v, ww), b, {"kind": "CONST", "val": v, "width": ww})

    def make_not(self, b: BitMachine) -> Tuple[BitMachine, int]:
        src_id = self.atom_to_id[b]
        key = ("NOT", src_id, b.w)
        if key in self._deriv_dedup:
            did = self._deriv_dedup[key]
            return self.atoms[self.derivations[did]["atom_id"]], did
        out = bit_not(b)
        return self._record_deriv(key, out, {"kind": "NOT", "src": src_id, "width": b.w})

    def make_bitwise(self, op: str, b1: BitMachine, b2: BitMachine) -> Tuple[BitMachine, int]:
        assert b1.w == b2.w
        w = b1.w
        id1 = self.atom_to_id[b1]
        id2 = self.atom_to_id[b2]
        key = ("BITWISE", op, id1, id2, w)
        if key in self._deriv_dedup:
            did = self._deriv_dedup[key]
            return self.atoms[self.derivations[did]["atom_id"]], did

        streams = tuple(sorted(set(b1.streams) | set(b2.streams)))
        if len(streams) > self.cfg.alphabet_cap:
            raise AlphabetCapExceeded()
        S = 1 << len(streams)
        pm1 = _proj_map(b1.streams, streams) if b1.streams != streams else None
        pm2 = _proj_map(b2.streams, streams) if b2.streams != streams else None

        def lift1(om: int) -> int:
            return om if pm1 is None else _lift_mask(om, pm1)

        def lift2(om: int) -> int:
            return om if pm2 is None else _lift_mask(om, pm2)

        # Fast path when both operands are stateless (1 state per layer): O(w) bitwise mask ops!
        if b1.is_stateless and b2.is_stateless:
            raw_outs: List[List[int]] = []
            raw_nexts: List[Optional[List[Tuple[int, ...]]]] = []
            zero_nxt = (0,) * S
            for i in range(w):
                if (i & 7) == 0 and time.perf_counter() > self.deadline:
                    raise ProverTimeout()
                m1 = lift1(b1.outs[i][0])
                m2 = lift2(b2.outs[i][0])
                m = (m1 & m2) if op == "AND" else ((m1 | m2) if op == "OR" else (m1 ^ m2))
                raw_outs.append([m])
                raw_nexts.append([zero_nxt] if i < w - 1 else None)
            out_b, r2c = _minimize_with_map(w, streams, raw_outs, raw_nexts, self.deadline)
            state_map = [[[0, 0, r2c[i][0]]] for i in range(w)]
            return self._record_deriv(
                key,
                out_b,
                {
                    "kind": "BITWISE",
                    "op": op,
                    "lhs": id1,
                    "rhs": id2,
                    "width": w,
                    "state_map": state_map,
                },
            )

        cur_states: List[Tuple[int, int]] = [(0, 0)]
        layer_states: List[List[Tuple[int, int]]] = []
        raw_outs: List[List[int]] = []
        raw_nexts: List[Optional[List[Tuple[int, ...]]]] = []

        for i in range(w):
            if time.perf_counter() > self.deadline:
                raise ProverTimeout()
            if len(cur_states) > self.cfg.state_cap:
                raise StateCapExceeded()
            layer_states.append(cur_states)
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
                            if nid >= self.cfg.state_cap:
                                raise StateCapExceeded()
                            next_id_map[pair] = nid
                            next_states.append(pair)
                        nt[sig] = nid
                    layer_n.append(tuple(nt))
                raw_outs.append(layer_o)
                raw_nexts.append(layer_n)
                cur_states = next_states

        out_b, r2c = _minimize_with_map(w, streams, raw_outs, raw_nexts, self.deadline)
        state_map = [
            [[q1, q2, r2c[i][raw_q]] for raw_q, (q1, q2) in enumerate(layer_states[i])]
            for i in range(w)
        ]
        return self._record_deriv(
            key,
            out_b,
            {
                "kind": "BITWISE",
                "op": op,
                "lhs": id1,
                "rhs": id2,
                "width": w,
                "state_map": state_map,
            },
        )

    def make_trunc(self, b: BitMachine, new_w: int) -> Tuple[BitMachine, int]:
        src_id = self.atom_to_id[b]
        key = ("TRUNC", src_id, new_w)
        if key in self._deriv_dedup:
            did = self._deriv_dedup[key]
            return self.atoms[self.derivations[did]["atom_id"]], did
        raw_outs = [list(b.outs[i]) for i in range(new_w)]
        raw_nexts: List[Optional[List[Tuple[int, ...]]]] = [
            list(b.nexts[i]) if i < new_w - 1 else None for i in range(new_w)
        ]
        out_b, r2c = _minimize_with_map(new_w, b.streams, raw_outs, raw_nexts, self.deadline)
        state_map = [
            [[q_src, r2c[i][q_src]] for q_src in range(len(b.outs[i]))]
            for i in range(new_w)
        ]
        return self._record_deriv(
            key,
            out_b,
            {"kind": "TRUNC", "src": src_id, "width": new_w, "state_map": state_map},
        )

    def make_shl_const(self, b: BitMachine, shift: int, target_w: int) -> Tuple[BitMachine, int]:
        assert 0 < shift < target_w
        src_id = self.atom_to_id[b]
        key = ("SHL_CONST", src_id, shift, target_w)
        if key in self._deriv_dedup:
            did = self._deriv_dedup[key]
            return self.atoms[self.derivations[did]["atom_id"]], did

        eff_w = target_w - shift
        streams = b.streams
        S = 1 << len(streams)
        all_ones = (1 << S) - 1

        cur_states: List[Tuple[int, int]] = [(0, 0)]
        layer_states: List[List[Tuple[int, int]]] = []
        raw_outs: List[List[int]] = []
        raw_nexts: List[Optional[List[Tuple[int, ...]]]] = []

        for i in range(target_w):
            if time.perf_counter() > self.deadline:
                raise ProverTimeout()
            if len(cur_states) > self.cfg.state_cap:
                raise StateCapExceeded()
            layer_states.append(cur_states)
            layer_o: List[int] = []
            if i == target_w - 1:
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
                                if nid >= self.cfg.state_cap:
                                    raise StateCapExceeded()
                                next_map[st] = nid
                                next_states.append(st)
                            nt[sig] = nid
                        layer_n.append(tuple(nt))
                    else:
                        st = (-1, popped_buf)
                        nid = next_map.get(st)
                        if nid is None:
                            nid = len(next_states)
                            if nid >= self.cfg.state_cap:
                                raise StateCapExceeded()
                            next_map[st] = nid
                            next_states.append(st)
                        layer_n.append((nid,) * S)
                raw_outs.append(layer_o)
                raw_nexts.append(layer_n)
                cur_states = next_states

        out_b, r2c = _minimize_with_map(target_w, streams, raw_outs, raw_nexts, self.deadline)
        state_map = [
            [[qb, buf, r2c[i][raw_q]] for raw_q, (qb, buf) in enumerate(layer_states[i])]
            for i in range(target_w)
        ]
        return self._record_deriv(
            key,
            out_b,
            {
                "kind": "SHL_CONST",
                "src": src_id,
                "shift": shift,
                "width": target_w,
                "state_map": state_map,
            },
        )

    def _carry_det_core(
        self, w: int, K: int, atoms: List[BitMachine], signed_coeffs: List[int]
    ) -> Tuple[BitMachine, int]:
        mask = (1 << w) - 1
        K &= mask
        # Canonicalize ordering by atom_id for deterministic dedup
        pairs = sorted(
            [(self.atom_to_id[b], signed_coeffs[j], b) for j, b in enumerate(atoms)],
            key=lambda x: x[0],
        )
        terms_key = tuple((aid, sc & mask) for aid, sc, _ in pairs)
        key = ("CARRY_DET", w, K, terms_key)
        if key in self._deriv_dedup:
            did = self._deriv_dedup[key]
            return self.atoms[self.derivations[did]["atom_id"]], did

        ord_atoms = [b for _, _, b in pairs]
        ord_sc = [sc for _, sc, _ in pairs]
        streams = tuple(sorted({s for b in ord_atoms for s in b.streams}))
        if len(streams) > self.cfg.alphabet_cap:
            raise AlphabetCapExceeded()
        S = 1 << len(streams)
        pmaps = [None if b.streams == streams else _proj_map(b.streams, streams) for b in ord_atoms]
        stateful_idx = [j for j, b in enumerate(ord_atoms) if not b.is_stateless]
        stateless_idx = [j for j, b in enumerate(ord_atoms) if b.is_stateless]

        init_q = (0,) * len(stateful_idx)
        cur_states: List[Tuple[Tuple[int, ...], int]] = [(init_q, 0)]
        layer_states: List[List[Tuple[Tuple[int, ...], int]]] = []
        raw_outs: List[List[int]] = []
        raw_nexts: List[Optional[List[Tuple[int, ...]]]] = []

        for i in range(w):
            if time.perf_counter() > self.deadline:
                raise ProverTimeout()
            if len(cur_states) > self.cfg.state_cap:
                raise StateCapExceeded()
            layer_states.append(cur_states)
            k_i = (K >> i) & 1
            base_sum = [k_i] * S
            for j in stateless_idx:
                c = ord_sc[j]
                om = ord_atoms[j].outs[i][0]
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
            layer_o: List[int] = []
            if i == w - 1:
                for q_tup, carry in cur_states:
                    om_out = 0
                    for sig in range(S):
                        tot = carry + base_sum[sig]
                        for pos, j in enumerate(stateful_idx):
                            pm = pmaps[j]
                            sub_sig = sig if pm is None else pm[sig]
                            if (ord_atoms[j].outs[i][q_tup[pos]] >> sub_sig) & 1:
                                tot += ord_sc[j]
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
                            if (ord_atoms[j].outs[i][qj] >> sub_sig) & 1:
                                tot += ord_sc[j]
                            ln_j = ord_atoms[j].nexts[i]
                            assert ln_j is not None
                            nq_list.append(ln_j[qj][sub_sig])
                        if tot & 1:
                            om_out |= 1 << sig
                        c_next = (tot >> 1) & next_carry_mask
                        st = (tuple(nq_list), c_next)
                        nid = next_map.get(st)
                        if nid is None:
                            nid = len(next_states)
                            if nid >= self.cfg.state_cap:
                                raise StateCapExceeded()
                            next_map[st] = nid
                            next_states.append(st)
                        nt[sig] = nid
                    layer_o.append(om_out)
                    layer_n.append(tuple(nt))
                raw_outs.append(layer_o)
                raw_nexts.append(layer_n)
                cur_states = next_states

        out_b, r2c = _minimize_with_map(w, streams, raw_outs, raw_nexts, self.deadline)
        state_map = [
            [[list(q_tup), carry, r2c[i][raw_q]] for raw_q, (q_tup, carry) in enumerate(layer_states[i])]
            for i in range(w)
        ]
        terms_spec = [[aid, sc & mask] for aid, sc, _ in pairs]
        return self._record_deriv(
            key,
            out_b,
            {
                "kind": "CARRY_DET",
                "width": w,
                "K": K,
                "terms": terms_spec,
                "stateful_pos": stateful_idx,
                "state_map": state_map,
            },
        )

    def weighted_to_bit(self, W: WeightedExpr) -> Tuple[BitMachine, Dict[str, Any]]:
        """Lower WeightedExpr to BitMachine, returning (machine, lowering_proof_spec)."""
        w = W.w
        mask = (1 << w) - 1
        K = W.K & mask
        if not W.terms:
            b, did = self.make_const(K, w)
            return b, {"lowering": "CONST", "deriv_id": did, "atom_id": self.atom_to_id[b]}
        if len(W.terms) == 1:
            (b_only, c_only) = next(iter(W.terms.items()))
            if K == 0 and c_only == 1:
                return b_only, {"lowering": "IDENTITY", "atom_id": self.atom_to_id[b_only]}
            if K == mask and c_only == mask:
                nb, did = self.make_not(b_only)
                return nb, {"lowering": "NOT", "deriv_id": did, "atom_id": self.atom_to_id[nb]}

        atoms = list(W.terms.keys())
        signed_coeffs = [_signed_rep(W.terms[b], w) for b in atoms]
        common_tz = w
        for sc in signed_coeffs:
            tz = (sc & -sc).bit_length() - 1
            if tz < common_tz:
                common_tz = tz
                if common_tz == 0:
                    break
        if common_tz >= w:
            b, did = self.make_const(K, w)
            return b, {"lowering": "CONST", "deriv_id": did, "atom_id": self.atom_to_id[b]}

        if common_tz > 0:
            eff_w = w - common_tz
            eff_mask = (1 << eff_w) - 1
            trunc_res = [self.make_trunc(b, eff_w) for b in atoms]
            trunc_dids = [x[1] for x in trunc_res]
            agg_red: Dict[BitMachine, int] = {}
            for (tb, _), sc in zip(trunc_res, signed_coeffs):
                c_red = (sc >> common_tz) & eff_mask
                nv = (agg_red.get(tb, 0) + c_red) & eff_mask
                if nv == 0:
                    agg_red.pop(tb, None)
                else:
                    agg_red[tb] = nv
            if not agg_red:
                final_b, cdid = self.make_const(K, w)
                return final_b, {
                    "lowering": "FACTOR2_ZERO",
                    "shift": common_tz,
                    "trunc_derivs": trunc_dids,
                    "const_deriv": cdid,
                    "atom_id": self.atom_to_id[final_b],
                }
            reduced_atoms = list(agg_red.keys())
            reduced_coeffs = [_signed_rep(agg_red[tb], eff_w) for tb in reduced_atoms]
            inner_b, inner_did = self._carry_det_core(eff_w, 0, reduced_atoms, reduced_coeffs)
            shifted, shl_did = self.make_shl_const(inner_b, common_tz, w)
            if K == 0:
                return shifted, {
                    "lowering": "FACTOR2_SHL",
                    "shift": common_tz,
                    "trunc_derivs": trunc_dids,
                    "inner_deriv": inner_did,
                    "shl_deriv": shl_did,
                    "atom_id": self.atom_to_id[shifted],
                }
            final_b, addk_did = self._carry_det_core(w, K, [shifted], [1])
            return final_b, {
                "lowering": "FACTOR2_SHL_ADDK",
                "shift": common_tz,
                "trunc_derivs": trunc_dids,
                "inner_deriv": inner_did,
                "shl_deriv": shl_did,
                "addk_deriv": addk_did,
                "atom_id": self.atom_to_id[final_b],
            }

        out_b, cd_did = self._carry_det_core(w, K, atoms, signed_coeffs)
        return out_b, {"lowering": "CARRY_DET", "deriv_id": cd_did, "atom_id": self.atom_to_id[out_b]}

    def export_atoms(self) -> List[Dict[str, Any]]:
        out: List[Dict[str, Any]] = []
        for aid, b in enumerate(self.atoms):
            out.append(
                {
                    "id": aid,
                    "width": b.w,
                    "streams": list(b.streams),
                    "outs": [list(layer) for layer in b.outs],
                    "nexts": [[list(nt) for nt in layer] for layer in b.nexts[:-1]] if b.w > 1 else [],
                }
            )
        return out


def _weighted_to_cert(W: WeightedExpr, atom_to_id: Dict[BitMachine, int]) -> Dict[str, Any]:
    terms = sorted([[atom_to_id[b], c] for b, c in W.terms.items()], key=lambda x: x[0])
    return {"K": W.K, "terms": terms}


def _export_dag_nodes(dag: ExprDAG) -> Dict[str, Any]:
    reach = dag.reachable_nodes()
    nodes = []
    for u in reach:
        nd = dag.nodes[u]
        nodes.append({"id": u, "op": nd.op, "lhs": nd.lhs, "rhs": nd.rhs, "val": nd.val})
    return {"root": dag.root, "nodes": nodes}


def _check_weighted_zero_with_potential(
    D: WeightedExpr,
    builder: AtomProofBuilder,
    cfg: ProverConfig,
    deadline: float,
) -> Tuple[str, Optional[str], Optional[Tuple[Tuple[int, ...], List[int], List[int]]], Optional[Dict[str, Any]], int]:
    """Run backward potential DP and return full potential-table certificate payload on EQUAL."""
    w = D.w
    mask = (1 << w) - 1
    K = D.K & mask

    if not D.terms:
        if K == 0:
            pot = {
                "K": 0,
                "terms": [],
                "streams": [],
                "stateful_pos": [],
                "layers": [[[]] for _ in range(w)],
                "U": [[0] for _ in range(w)],
            }
            return "EQUAL", None, None, pot, 1
        return "CONFLICT", None, ((), [], []), None, 1

    ordered = sorted([(builder.atom_to_id[b], D.terms[b] & mask, b) for b in D.terms], key=lambda x: x[0])
    atoms = [x[2] for x in ordered]
    coeffs = [x[1] for x in ordered]
    terms_spec = [[x[0], x[1]] for x in ordered]
    streams = tuple(sorted({s for b in atoms for s in b.streams}))
    if len(streams) > cfg.alphabet_cap:
        return "UNKNOWN", "alphabet_cap", None, None, 1

    t = len(streams)
    S = 1 << t
    pmaps = [None if b.streams == streams else _proj_map(b.streams, streams) for b in atoms]
    stateful_idx = [j for j, b in enumerate(atoms) if not b.is_stateless]
    stateless_idx = [j for j, b in enumerate(atoms) if b.is_stateless]

    if not stateful_idx:
        U_layers: List[List[int]] = [[0] for _ in range(w)]
        U_next = 0
        for i in range(w - 1, -1, -1):
            if (i & 7) == 0 and time.perf_counter() > deadline:
                raise ProverTimeout()
            mod_mask = (1 << (w - i)) - 1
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
                if ((g[sig] + shift_u) & mod_mask) != v0:
                    conflict_sig = sig
                    break
            if conflict_sig != -1:
                a_vals = [0] * t
                b_vals = [((conflict_sig >> k) & 1) << i for k in range(t)]
                return "CONFLICT", None, (streams, a_vals, b_vals), None, 1
            U_layers[i] = [v0]
            U_next = v0

        if ((K + U_next) & mask) == 0:
            pot = {
                "K": K,
                "terms": terms_spec,
                "streams": list(streams),
                "stateful_pos": [],
                "layers": [[[]] for _ in range(w)],
                "U": U_layers,
            }
            return "EQUAL", None, None, pot, 1
        return "CONFLICT", None, (streams, [0] * t, [0] * t), None, 1

    init_q = (0,) * len(stateful_idx)
    layers: List[List[Tuple[int, ...]]] = [[init_q]]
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
                        return "UNKNOWN", "state_cap", None, None, max(prod_max, nid)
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

    U_layers = [[] for _ in range(w)]
    U_next_vec: List[int] = [0]
    for i in range(w - 1, -1, -1):
        if time.perf_counter() > deadline:
            raise ProverTimeout()
        mod_mask = (1 << (w - i)) - 1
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
                    return "CONFLICT", None, (streams, a_vals, b_vals), None, prod_max
            U_cur[q_idx] = v0
        U_layers[i] = U_cur
        U_next_vec = U_cur

    if ((K + U_next_vec[0]) & mask) == 0:
        pot = {
            "K": K,
            "terms": terms_spec,
            "streams": list(streams),
            "stateful_pos": stateful_idx,
            "layers": [[list(qt) for qt in layer] for layer in layers],
            "U": U_layers,
        }
        return "EQUAL", None, None, pot, prod_max
    return "CONFLICT", None, (streams, [0] * t, [0] * t), None, prod_max


def compile_dag_with_proof(
    dag: ExprDAG,
    builder: AtomProofBuilder,
    w: int,
    deadline: float,
    target_node: Optional[int] = None,
) -> Tuple[WeightedExpr, Optional[BitMachine], Dict[int, Dict[str, Any]]]:
    """Compile an IN-class DAG (or subtree rooted at target_node) bottom-up with proof annotations."""
    mask = (1 << w) - 1
    w_vals: Dict[int, WeightedExpr] = {}
    bit_cache: Dict[int, BitMachine] = {}
    low_cache: Dict[int, Tuple[BitMachine, Dict[str, Any]]] = {}
    node_proofs: Dict[int, Dict[str, Any]] = {}

    if target_node is None:
        nodes_to_visit = dag.reachable_nodes()
        root_id = dag.root
    else:
        # Reachable nodes from target_node
        vis = [False] * len(dag.nodes)
        stk = [target_node]
        vis[target_node] = True
        while stk:
            cur = stk.pop()
            nd = dag.nodes[cur]
            if nd.op in ("NEG", "NOT"):
                if not vis[nd.lhs]:
                    vis[nd.lhs] = True
                    stk.append(nd.lhs)
            elif nd.op not in ("VAR", "CONST"):
                if not vis[nd.lhs]:
                    vis[nd.lhs] = True
                    stk.append(nd.lhs)
                if not vis[nd.rhs]:
                    vis[nd.rhs] = True
                    stk.append(nd.rhs)
        nodes_to_visit = [u for u, v in enumerate(vis) if v]
        root_id = target_node

    def get_bit_with_proof(u: int) -> Tuple[BitMachine, Dict[str, Any]]:
        b = bit_cache.get(u)
        if b is not None:
            return b, {"lowering": "CACHE", "atom_id": builder.atom_to_id[b]}
        cached_low = low_cache.get(u)
        if cached_low is not None:
            return cached_low
        wu = w_vals[u]
        b, low_spec = builder.weighted_to_bit(wu)
        low_cache[u] = (b, low_spec)
        return b, low_spec

    for u in nodes_to_visit:
        if time.perf_counter() > deadline:
            raise ProverTimeout()
        nd = dag.nodes[u]
        op = nd.op

        if op == "VAR":
            b, did = builder.make_var(nd.lhs)
            bit_cache[u] = b
            w_vals[u] = WeightedExpr.from_bit(b)
            node_proofs[u] = {
                "weighted": _weighted_to_cert(w_vals[u], builder.atom_to_id),
                "bit_atom": builder.atom_to_id[b],
                "deriv_id": did,
            }
        elif op == "CONST":
            c = nd.val & mask
            b, did = builder.make_const(c, w)
            bit_cache[u] = b
            w_vals[u] = WeightedExpr.const(w, c)
            node_proofs[u] = {
                "weighted": _weighted_to_cert(w_vals[u], builder.atom_to_id),
                "bit_atom": builder.atom_to_id[b],
                "deriv_id": did,
            }
        elif op == "NEG":
            w_vals[u] = w_vals[nd.lhs].neg()
            node_proofs[u] = {"weighted": _weighted_to_cert(w_vals[u], builder.atom_to_id)}
        elif op == "NOT":
            wl = w_vals[nd.lhs]
            w_vals[u] = wl.bit_not_weighted()
            rec: Dict[str, Any] = {"weighted": _weighted_to_cert(w_vals[u], builder.atom_to_id)}
            if nd.lhs in bit_cache:
                nb, did = builder.make_not(bit_cache[nd.lhs])
                bit_cache[u] = nb
                rec["bit_atom"] = builder.atom_to_id[nb]
                rec["deriv_id"] = did
            node_proofs[u] = rec
        elif op == "ADD":
            w_vals[u] = w_vals[nd.lhs].add(w_vals[nd.rhs])
            node_proofs[u] = {"weighted": _weighted_to_cert(w_vals[u], builder.atom_to_id)}
        elif op == "SUB":
            w_vals[u] = w_vals[nd.lhs].sub(w_vals[nd.rhs])
            node_proofs[u] = {"weighted": _weighted_to_cert(w_vals[u], builder.atom_to_id)}
        elif op == "SHL":
            wl = w_vals[nd.lhs]
            wr = w_vals[nd.rhs]
            if not wr.is_pure_const():
                raise StateCapExceeded("shl_nonconst")
            sv_z = eval_const_z(dag, nd.rhs)
            if sv_z is None or sv_z < 0:
                raise StateCapExceeded("negative_shift")
            if sv_z >= w:
                w_vals[u] = WeightedExpr.const(w, 0)
            else:
                w_vals[u] = wl.scale(1 << sv_z)
            node_proofs[u] = {
                "weighted": _weighted_to_cert(w_vals[u], builder.atom_to_id),
                "shift_z": sv_z,
            }
        elif op == "MUL":
            wl = w_vals[nd.lhs]
            wr = w_vals[nd.rhs]
            if wl.is_pure_const():
                w_vals[u] = wr.scale(wl.K)
            elif wr.is_pure_const():
                w_vals[u] = wl.scale(wr.K)
            else:
                raise StateCapExceeded("mul_nonconst")
            node_proofs[u] = {"weighted": _weighted_to_cert(w_vals[u], builder.atom_to_id)}
        elif op in ("AND", "OR", "XOR"):
            b1, low1 = get_bit_with_proof(nd.lhs)
            b2, low2 = get_bit_with_proof(nd.rhs)
            b, did = builder.make_bitwise(op, b1, b2)
            bit_cache[u] = b
            w_vals[u] = WeightedExpr.from_bit(b)
            node_proofs[u] = {
                "weighted": _weighted_to_cert(w_vals[u], builder.atom_to_id),
                "bit_atom": builder.atom_to_id[b],
                "deriv_id": did,
                "lhs_bit": low1,
                "rhs_bit": low2,
            }
        else:
            raise StateCapExceeded(f"out_of_class:{op}")

    return w_vals[root_id], bit_cache.get(root_id), node_proofs


def prove_a6_certified(
    d1: ExprDAG,
    d2: ExprDAG,
    w: int = 64,
    state_cap: int = 4096,
    alphabet_cap: int = 12,
    timeout_s: float = 10.0,
    emit_cert: bool = True,
) -> A6CertResult:
    """Prove or refute IN-class pair (d1, d2) mod 2^w with full independent certificate emission."""
    t0 = time.perf_counter()
    deadline = t0 + timeout_s
    d1, d2, names = align_var_names(d1, d2)

    if has_negative_const_shift(d1) or has_negative_const_shift(d2):
        return A6CertResult("UNKNOWN", "negative_shift", elapsed_ms=(time.perf_counter() - t0) * 1000.0)

    active = sorted(set(d1.active_var_indices()) | set(d2.active_var_indices()))
    if len(active) > alphabet_cap:
        return A6CertResult("UNKNOWN", "alphabet_cap", elapsed_ms=(time.perf_counter() - t0) * 1000.0)

    cfg = ProverConfig(
        w=w,
        state_cap=state_cap,
        alphabet_cap=alphabet_cap,
        enable_carry_det=True,
        enable_masks=True,
        enable_abstraction=False,
        timeout_s=timeout_s,
    )
    builder = AtomProofBuilder(w, cfg, deadline)

    try:
        w1, _, np1 = compile_dag_with_proof(d1, builder, w, deadline)
        w2, _, np2 = compile_dag_with_proof(d2, builder, w, deadline)
        diff = w1.sub(w2)
        status, reason, cex_wit, pot, prod_max = _check_weighted_zero_with_potential(diff, builder, cfg, deadline)
    except StateCapExceeded as exc:
        msg = str(exc)
        rc = "negative_shift" if msg == "negative_shift" else (
            "out_of_class" if (msg in ("mul_nonconst", "shl_nonconst") or msg.startswith("out_of_class:")) else "state_cap"
        )
        return A6CertResult(
            "UNKNOWN", rc, elapsed_ms=(time.perf_counter() - t0) * 1000.0, max_node_states=builder.max_node_states
        )
    except AlphabetCapExceeded:
        return A6CertResult(
            "UNKNOWN", "alphabet_cap", elapsed_ms=(time.perf_counter() - t0) * 1000.0, max_node_states=builder.max_node_states
        )
    except ProverTimeout:
        return A6CertResult(
            "UNKNOWN", "timeout", elapsed_ms=(time.perf_counter() - t0) * 1000.0, max_node_states=builder.max_node_states
        )

    elapsed_ms = (time.perf_counter() - t0) * 1000.0
    if status == "EQUAL":
        cert_obj: Optional[Dict[str, Any]] = None
        if emit_cert:
            cert_obj = {
                "cert_type": "A6_CARRY_AUTOMATON_POTENTIAL",
                "version": 1,
                "width": w,
                "var_names": list(names),
                "dag1": _export_dag_nodes(d1),
                "dag2": _export_dag_nodes(d2),
                "atoms": builder.export_atoms(),
                "derivations": builder.derivations,
                "node_proofs_1": {str(k): v for k, v in np1.items()},
                "node_proofs_2": {str(k): v for k, v in np2.items()},
                "diff_weighted": _weighted_to_cert(diff, builder.atom_to_id),
                "potential": pot,
            }
        return A6CertResult(
            verdict="PROVED_EQUAL",
            reason=None,
            cert_obj=cert_obj,
            elapsed_ms=elapsed_ms,
            max_node_states=builder.max_node_states,
            product_max_states=prod_max,
        )

    if status == "UNKNOWN":
        return A6CertResult(
            verdict="UNKNOWN",
            reason=reason,
            elapsed_ms=elapsed_ms,
            max_node_states=builder.max_node_states,
            product_max_states=prod_max,
        )

    assert cex_wit is not None
    wit_streams, vals_a, vals_b = cex_wit
    mask = (1 << w) - 1
    for cand_vals in (vals_a, vals_b):
        env = [0] * len(names)
        for sid, val in zip(wit_streams, cand_vals):
            if sid < len(names):
                env[sid] = val & mask
        if eval_dag_scalar(d1, env, w) != eval_dag_scalar(d2, env, w):
            cex_dict = {nm: env[i] for i, nm in enumerate(names)}
            return A6CertResult(
                verdict="REFUTED",
                reason=None,
                counterexample=cex_dict,
                elapsed_ms=elapsed_ms,
                max_node_states=builder.max_node_states,
                product_max_states=prod_max,
            )
    raise AssertionError(f"A6Cert internal error: unabstracted conflict without valid counterexample at w={w}")
