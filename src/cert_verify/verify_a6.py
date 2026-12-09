"""Standalone independent verifier for A6 carry-automaton + potential-function certificates.

ZERO prover imports (stdlib + src.cert_verify.common_parse ONLY).
Verifies the ENTIRE derivation chain from raw expression strings (obf, out):
  1. Independent parse of obf and out -> exact structural match against cert dag1 and dag2.
  2. Structural well-formedness of every layered Mealy machine in `atoms`.
  3. Exact local verification of every derivation in `derivations` (VAR, CONST, NOT,
     BITWISE product bisimulation, TRUNC bisimulation, SHL_CONST shift-register bisimulation,
     CARRY_DET carry-transition bisimulation). ZERO trusted minimization!
  4. Bottom-up verification of every DAG node's WeightedForm & bit lowering proof in dag1 and dag2.
  5. Verification of root difference D = W(root1) - W(root2) mod 2^w.
  6. Verification of product-state reachability closure and exact backward potential recurrence
     U[i][q] == g_i(q, sig) + 2 * U[i+1][delta(q, sig)] (mod 2^(w-i)) for all layers, states, inputs.
  7. Final identity check: (D.K + U[0][0]) % 2^w == 0.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any, Dict, List, Optional, Sequence, Tuple

from src.cert_verify.common_parse import (
    StandaloneParseError,
    VerifyResult,
    eval_cert_dag_const_z,
    parse_cert_dag_and_match,
    parse_standalone,
)


@dataclass(frozen=True)
class VerifiedAtom:
    aid: int
    width: int
    streams: Tuple[int, ...]
    outs: Tuple[Tuple[int, ...], ...]
    nexts: Tuple[Tuple[Tuple[int, ...], ...], ...]  # length width - 1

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


def _is_int(x: Any) -> bool:
    return isinstance(x, int) and not isinstance(x, bool)


def _proj_table(sub: Tuple[int, ...], sup: Tuple[int, ...]) -> List[int]:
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
        if a.get("id") != idx:
            return None, None, f"atom[{idx}] id mismatch: {a.get('id')}"
        aw = a.get("width")
        if not _is_int(aw) or not (1 <= aw <= max_w):
            return None, None, f"atom[{idx}] invalid width {aw}"
        st = a.get("streams")
        if not isinstance(st, list) or not all(_is_int(s) and 0 <= s < n_vars for s in st):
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
        zero_list = [0] * S
        zero_tuple = (0,) * S
        for i, layer_n in enumerate(nexts_raw):
            n_cur = len(outs_clean[i])
            n_nxt = len(outs_clean[i + 1])
            if not isinstance(layer_n, list) or len(layer_n) != n_cur:
                return None, None, f"atom[{idx}] nexts layer {i} state count mismatch"
            if n_cur == 1 and n_nxt == 1 and layer_n[0] == zero_list:
                # Fast path for stateless transition [0, ..., 0] (strictly rejects booleans via type check if needed!)
                if not any(isinstance(x, bool) for x in layer_n[0]):
                    nexts_clean.append((zero_tuple,))
                    continue
            ln_c: List[Tuple[int, ...]] = []
            for q, nt in enumerate(layer_n):
                if not isinstance(nt, list) or len(nt) != S:
                    return None, None, f"atom[{idx}] nexts[{i}][{q}] length != {S}"
                for tgt in nt:
                    if not _is_int(tgt) or not (0 <= tgt < n_nxt):
                        return None, None, f"atom[{idx}] invalid target state {tgt} at layer {i}"
                ln_c.append(tuple(nt))
            nexts_clean.append(tuple(ln_c))

        atoms.append(VerifiedAtom(idx, aw, streams_t, tuple(outs_clean), tuple(nexts_clean)))

    verified_derivs: List[Dict[str, Any]] = []
    # Track which atoms have been constructively verified at least once
    verified_atom_ids: set[int] = set()

    for did, d in enumerate(raw_derivs):
        if not isinstance(d, dict) or d.get("deriv_id") != did:
            return None, None, f"derivation[{did}] invalid deriv_id"
        aid = d.get("atom_id")
        if not _is_int(aid) or not (0 <= aid < len(atoms)):
            return None, None, f"derivation[{did}] invalid atom_id {aid}"
        out_a = atoms[aid]
        kind = d.get("kind")

        if kind == "VAR":
            stream = d.get("stream")
            dw = d.get("width")
            if not _is_int(stream) or not (0 <= stream < n_vars) or dw != out_a.width:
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
            if not _is_int(src_id) or src_id not in verified_atom_ids:
                return None, None, f"deriv[{did}] NOT references unverified atom {src_id}"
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
            if op not in ("AND", "OR", "XOR"):
                return None, None, f"deriv[{did}] invalid BITWISE op {op}"
            if not (_is_int(lhs_id) and lhs_id in verified_atom_ids and _is_int(rhs_id) and rhs_id in verified_atom_ids):
                return None, None, f"deriv[{did}] BITWISE unverified operands"
            a1, a2 = atoms[lhs_id], atoms[rhs_id]
            if dw != out_a.width or a1.width != dw or a2.width != dw:
                return None, None, f"deriv[{did}] BITWISE width mismatch"
            if not isinstance(smap, list) or len(smap) != dw:
                return None, None, f"deriv[{did}] BITWISE state_map length mismatch"
            # Verify bisimulation map R_i: (q1, q2) -> q_out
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

            # Fast exact bitmask path when all 3 machines are stateless (1 state per layer)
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
                return None, None, f"deriv[{did}] TRUNC unverified src {src_id}"
            sa = atoms[src_id]
            if not _is_int(dw) or dw != out_a.width or not (1 <= dw <= sa.width):
                return None, None, f"deriv[{did}] TRUNC invalid width"
            if not isinstance(smap, list) or len(smap) != dw:
                return None, None, f"deriv[{did}] TRUNC state_map length mismatch"
            R_tr: List[Dict[int, int]] = []
            for i, layer_entries in enumerate(smap):
                if not isinstance(layer_entries, list) or not layer_entries:
                    return None, None, f"deriv[{did}] empty TRUNC layer {i}"
                mp: Dict[int, int] = {}
                for ent in layer_entries:
                    if not isinstance(ent, list) or len(ent) != 2 or not all(_is_int(x) for x in ent):
                        return None, None, f"deriv[{did}] malformed TRUNC entry"
                    qs, qo = ent
                    if not (0 <= qs < len(sa.outs[i]) and 0 <= qo < len(out_a.outs[i])):
                        return None, None, f"deriv[{did}] TRUNC state index out of bounds"
                    if qs in mp and mp[qs] != qo:
                        return None, None, f"deriv[{did}] conflicting TRUNC bisimulation"
                    mp[qs] = qo
                R_tr.append(mp)
            if R_tr[0].get(0) != 0:
                return None, None, f"deriv[{did}] TRUNC initial state 0->0 missing"
            U = tuple(sorted(set(sa.streams) | set(out_a.streams)))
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
                return None, None, f"deriv[{did}] SHL_CONST unverified src {src_id}"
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
                mp: Dict[Tuple[int, int], int] = {}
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
                    if (qb, buf) in mp and mp[(qb, buf)] != qo:
                        return None, None, f"deriv[{did}] conflicting SHL_CONST bisimulation"
                    mp[(qb, buf)] = qo
                R_sh.append(mp)
            if R_sh[0].get((0, 0)) != 0:
                return None, None, f"deriv[{did}] SHL_CONST initial state (0,0)->0 missing"

            U = tuple(sorted(set(sa.streams) | set(out_a.streams)))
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
            if sf_pos != expected_sf:
                return None, None, f"deriv[{did}] CARRY_DET stateful_pos mismatch"
            sl_pos = [j for j, at in enumerate(in_atoms) if at.is_stateless]

            if not isinstance(smap, list) or len(smap) != dw:
                return None, None, f"deriv[{did}] CARRY_DET state_map length mismatch"

            R_cd: List[Dict[Tuple[Tuple[int, ...], int], int]] = []
            for i, layer_entries in enumerate(smap):
                if not isinstance(layer_entries, list) or not layer_entries:
                    return None, None, f"deriv[{did}] empty CARRY_DET layer {i}"
                c_limit = 1 << (dw - i)
                mp: Dict[Tuple[Tuple[int, ...], int], int] = {}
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
                    if key_st in mp and mp[key_st] != qo:
                        return None, None, f"deriv[{did}] conflicting CARRY_DET bisimulation"
                    mp[key_st] = qo
                R_cd.append(mp)

            init_key = ((0,) * len(sf_pos), 0)
            if R_cd[0].get(init_key) != 0:
                return None, None, f"deriv[{did}] CARRY_DET initial state missing"

            U_set = set(out_a.streams)
            for at in in_atoms:
                U_set.update(at.streams)
            U = tuple(sorted(U_set))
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
            return None, None, f"deriv[{did}] unknown derivation kind {kind!r}"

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
        return None, f"lowering invalid atom_id {aid}"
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

    return None, f"Unknown lowering kind {kind!r}"


def verify_dag_node_proofs(
    node_map: Dict[int, Dict[str, Any]],
    topo: List[int],
    node_proofs: Any,
    w: int,
    atoms: List[VerifiedAtom],
    derivs: List[Dict[str, Any]],
) -> Tuple[Optional[Tuple[int, Dict[int, int]]], Optional[int], Optional[str]]:
    """Verify per-node WeightedForm & bit-lowering proofs across a validated acyclic DAG.

    Returns (root_weighted, root_bit_atom, error_msg).
    """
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
                return None, None, f"MUL node {u} has two non-constant operands (out of IN class)"
            if wu != exp:
                return None, None, f"MUL node {u} weighted mismatch"

        elif op == "SHL":
            wl, wr = w_map[nd["lhs"]], w_map[nd["rhs"]]
            if wr[1]:
                return None, None, f"SHL node {u} has non-constant shift"
            sv_z = eval_cert_dag_const_z(node_map, nd["rhs"])
            if sv_z is None or sv_z < 0 or np_u.get("shift_z") != sv_z:
                return None, None, f"SHL node {u} invalid or negative shift_z"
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
        return VerifyResult(False, f"Unexpected cert_type: {cert.get('cert_type')}")
    if cert.get("width") != width or not _is_int(width) or width < 1:
        return VerifyResult(False, f"Width mismatch: cert={cert.get('width')} expected={width}")

    var_names = cert.get("var_names")
    if not isinstance(var_names, list) or not all(isinstance(v, str) for v in var_names) or var_names != sorted(set(var_names)):
        return VerifyResult(False, "Invalid var_names")

    try:
        g1 = parse_standalone(obf)
        g2 = parse_standalone(out_expr)
    except StandaloneParseError as exc:
        return VerifyResult(False, f"Expression parse error: {exc}")

    expected_vars = sorted(g1.var_set | g2.var_set)
    if var_names != expected_vars:
        return VerifyResult(False, f"var_names {var_names} != parsed vars {expected_vars}")

    # 1. Verify DAGs match raw expression strings structurally
    nm1, topo1, err = parse_cert_dag_and_match(cert.get("dag1"), var_names, g1)
    if err or nm1 is None or topo1 is None:
        return VerifyResult(False, f"dag1 check failed: {err}")
    nm2, topo2, err = parse_cert_dag_and_match(cert.get("dag2"), var_names, g2)
    if err or nm2 is None or topo2 is None:
        return VerifyResult(False, f"dag2 check failed: {err}")

    # 2. Verify all atoms and every local automaton derivation
    atoms, derivs, err = verify_atoms_and_derivations(cert.get("atoms"), cert.get("derivations"), len(var_names), width)
    if err or atoms is None or derivs is None:
        return VerifyResult(False, f"Atom/derivation check failed: {err}")

    # 3. Verify every node of dag1 and dag2
    w1, _, err = verify_dag_node_proofs(nm1, topo1, cert.get("node_proofs_1"), width, atoms, derivs)
    if err or w1 is None:
        return VerifyResult(False, f"node_proofs_1 failed: {err}")
    w2, _, err = verify_dag_node_proofs(nm2, topo2, cert.get("node_proofs_2"), width, atoms, derivs)
    if err or w2 is None:
        return VerifyResult(False, f"node_proofs_2 failed: {err}")

    # 4. Verify diff_weighted == w1 - w2 mod 2^w
    mask = (1 << width) - 1
    diff_w, err = _parse_weighted(cert.get("diff_weighted"), len(atoms), mask)
    if err or diff_w is None:
        return VerifyResult(False, f"diff_weighted invalid: {err}")
    exp_diff = _w_add(w1, w2, mask, -1)
    if diff_w != exp_diff:
        return VerifyResult(False, "diff_weighted != W(obf) - W(out) mod 2^w")

    # 5. Verify backward potential table recurrence!
    pot = cert.get("potential")
    if not isinstance(pot, dict):
        return VerifyResult(False, "potential must be a dict")
    if pot.get("K") != diff_w[0]:
        return VerifyResult(False, "potential.K mismatch")
    exp_terms = sorted([[a, c] for a, c in diff_w[1].items()], key=lambda x: x[0])
    if pot.get("terms") != exp_terms:
        return VerifyResult(False, "potential.terms mismatch")

    term_atoms = [atoms[a] for a, _ in exp_terms]
    term_coeffs = [c for _, c in exp_terms]
    exp_streams = sorted({s for at in term_atoms for s in at.streams})
    if pot.get("streams") != exp_streams:
        return VerifyResult(False, "potential.streams mismatch")
    exp_sf = [j for j, at in enumerate(term_atoms) if not at.is_stateless]
    if pot.get("stateful_pos") != exp_sf:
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
        return VerifyResult(False, f"Final potential identity failed: (K + U[0][0]) mod 2^w != 0")

    return VerifyResult(True, None)
