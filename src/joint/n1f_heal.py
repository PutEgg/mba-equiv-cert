"""Production single-pass `N1d + N1f` certified block & top-level zone healer and proof-tree emitter.

Implements DIRECTIVE_08A §§2–3:
  - Zero imports from `explore/`.
  - Unifies Stage 5 (`N1d`) and `N1f` into a single pass (`prove_n1d_and_n1f_single_pass`):
      * Runs `simplify_dag_n1d_certified` once per side inside `--timeout-s` (reserving `A4X_RESERVE_S`
        for Stage 7 `A4X` when `w == 64`).
      * If `N1d` alone clears all `MUL` under bitwise operators and `_prove_certified_pair` proves the
        simplified pair directly, emits `EQUATIONAL_PROOF_TREE` with stage `N1D_REFL` / `N1D_A6` /
        `N1D_RULE2_FF` / `N1D_RULE1_SYNTACTIC` / `N1D_RULE1_ATOM_SIMP` / `N1D_N1`.
      * Otherwise continues directly from the already-certified `N1d` state into multi-round block +
        top-level zone (`顶层区`) healing, polynomial zone normalization, monomial equivalence merging &
        abstraction, and final certified stage proof (`N1F_CERT` or `N1F_N1`), all in one pass.
  - Implements all four §2 top-level zone pitfall mitigations:
      1. `NOT` (`~`) stays inside polynomial zones (`~(split - 1)` exposes `split` as inner Object (2)).
      2. Keeps `"整式对整式"` (`whole_expr_vs_whole_expr`) candidates and separately tracks trials,
         proved count, cumulative `ms`, and `LEMMA_PER_CUT_CAP_S` hits.
      3. Enforces `MAX_ZONE_POLY_TERMS = 128` inside `_expand_zone_poly_ptb`; hitting the cap skips
         Object (3) for that zone, records `zone_poly_terms_128` in `sub_budget_hits`, and continues
         Objects (1) and (2).
      4. Strips 2-adic zero-kernel coefficient noise (`_denoise_coeff_2adic_on_probes`) on Howell
         nominations (both front and back columns in Object (3) and back columns in `nom4_howell_linrel`)
         while requiring every nominated replacement to be proved with an explicit leaf certificate.
  - Strict §3.2 & §3.5 invariants:
      * `REFUTED` is reported ONLY on the original `(d1, d2)` pair with a confirmed counterexample.
      * `PROVED_EQUAL` is reported ONLY when the complete `EQUATIONAL_PROOF_TREE` is constructed within
        all specification size limits; hitting `ProofTreeEmitLimitError` returns `UNKNOWN` with
        `reason = "tree_size_limit:<limit>"` so `dispatcher.py` falls through to `A4X`.
"""

from __future__ import annotations

from dataclasses import dataclass, field
import time
from typing import Any, Callable, Dict, List, Optional, Sequence, Set, Tuple

import numpy as np

from src.automata import AlphabetCapExceeded, ProverTimeout, StateCapExceeded
from src.eval_ref import eval_dag_batch_w
from src.ir import BINARY_OPS, UNARY_OPS, ExprDAG, align_var_names
from src.joint import n1d_local as nl
from src.joint.certified_stages import (
    CERT_PAIR_RULE1_AS_CAP_S,
    CERT_PAIR_RULE1_SYN_CAP_S,
    CERT_PAIR_RULE2_CAP_S,
    _prove_certified_pair,
)
from src.joint.comm_canon import (
    COMM_CANON_MAX_FRAC,
    COMM_CANON_MAX_S,
    MAX_COMM_CANON_STEPS,
    CommCanonContext,
    CommCanonLimitError,
    canonicalize_ptb_roots,
    ptb_nid_to_expr_dag,
)
from src.joint.common import (
    analyze_mul_structure,
    confirm_counterexample,
    eval_const_z,
    find_counterexample_probes,
    has_negative_const_shift,
)
from src.joint.howell import HowellSubmodule, _inv_odd_mod_2w, _v2_and_odd
from src.joint.n1_cert import parsed_graph_to_expr_dag
from src.joint.n1d_cert import _emit_rule2_leaf_between_nids, simplify_dag_n1d_certified
from src.joint.proof_tree import ProofTreeBuilder, ProofTreeEmitLimitError
from src.joint.rule2 import prove_rule2_certified
from tools.verify_cert_standalone import (
    ALLOWED_TREE_BINARY_OPS,
    ALLOWED_TREE_UNARY_OPS,
    MAX_LEAF_EXPR_CHARS,
    StandaloneParseError,
    VerifierLimitError,
    parse_standalone,
)

np.seterr(over="ignore", under="ignore")

# ---------------------------------------------------------------------------
# Named Sub-Budgets & Structural Resource Constants (DIRECTIVE_08A §§2, 3.5, 3.7)
# ---------------------------------------------------------------------------
N1F_SEED = 20261212
N1F_PROBES_W_GE_16 = 128
N1F_PROBES_SMALL_W = 160

A4X_RESERVE_S = 1.2          # Calibrated on 83 baseline A4X dev rows (p50=87.6ms, p95=188.6ms, max=697.5ms)
A4X_RESERVE_MAX_FRAC = 0.25  # Cap reserve to <= 25% of total timeout_s for short custom timeouts

N1D_SIDE_MAX_S = 3.5
N1D_SIDE_FRAC = 0.35
LEMMA_PER_CUT_CAP_S = 2.5
MON_MERGE_PAIR_CAP_S = 1.5

MAX_ZONE_POLY_TERMS = 128    # Calibrated on 20,926 dev rows (572 OMI max=10; all dev p99=72, >128=1/34,894)
MAX_N1E_POLY_TERMS = 4096
MAX_N1E_POLY_DEG = 32
MAX_N1E_CAND_MONOMIALS = 64

MAX_HOWELL_COLS = 80
MAX_HOWELL_BACK_TERMS = 4
MAX_OPS_PER_OBJECT = 48
MAX_NOMINATIONS_PER_OBJECT = 16384
MAX_PROVER_CANDS_PER_OBJECT = 32
MAX_TOP_HEAL_ROUNDS = 8
MAX_HEAL_REPLACEMENTS_PER_ROW = 96

NAMED_LIMITS_AND_SUBBUDGETS: Dict[str, Any] = {
    "A4X_RESERVE_S": A4X_RESERVE_S,
    "A4X_RESERVE_MAX_FRAC": A4X_RESERVE_MAX_FRAC,
    "N1D_SIDE_MAX_S": N1D_SIDE_MAX_S,
    "N1D_SIDE_FRAC": N1D_SIDE_FRAC,
    "LEMMA_PER_CUT_CAP_S": LEMMA_PER_CUT_CAP_S,
    "MON_MERGE_PAIR_CAP_S": MON_MERGE_PAIR_CAP_S,
    "CERT_PAIR_RULE2_CAP_S": CERT_PAIR_RULE2_CAP_S,
    "CERT_PAIR_RULE1_SYN_CAP_S": CERT_PAIR_RULE1_SYN_CAP_S,
    "CERT_PAIR_RULE1_AS_CAP_S": CERT_PAIR_RULE1_AS_CAP_S,
    "MAX_ZONE_POLY_TERMS": MAX_ZONE_POLY_TERMS,
    "MAX_N1E_POLY_TERMS": MAX_N1E_POLY_TERMS,
    "MAX_N1E_POLY_DEG": MAX_N1E_POLY_DEG,
    "MAX_N1E_CAND_MONOMIALS": MAX_N1E_CAND_MONOMIALS,
    "MAX_HOWELL_COLS": MAX_HOWELL_COLS,
    "MAX_HOWELL_BACK_TERMS": MAX_HOWELL_BACK_TERMS,
    "MAX_OPS_PER_OBJECT": MAX_OPS_PER_OBJECT,
    "MAX_NOMINATIONS_PER_OBJECT": MAX_NOMINATIONS_PER_OBJECT,
    "MAX_PROVER_CANDS_PER_OBJECT": MAX_PROVER_CANDS_PER_OBJECT,
    "MAX_TOP_HEAL_ROUNDS": MAX_TOP_HEAL_ROUNDS,
    "MAX_HEAL_REPLACEMENTS_PER_ROW": MAX_HEAL_REPLACEMENTS_PER_ROW,
}

BLOCK_OBJECT_KINDS: Tuple[str, ...] = (
    "1_block_root",
    "2_inner_mul_subnode",
    "3_poly_subsum",
    "4_linear_factor",
    "5_outer_linear_shell",
)

TOP_OBJECT_KINDS: Tuple[str, ...] = (
    "top_1_root",
    "top_2_inner_mul_subnode",
    "top_3_poly_subsum",
)

ALL_OBJECT_KINDS: Tuple[str, ...] = BLOCK_OBJECT_KINDS + TOP_OBJECT_KINDS

NOM_SOURCES: Tuple[str, ...] = (
    "nom1_const",
    "nom2_existing_subexpr",
    "nom3_leaf_op_combo",
    "nom4_howell_linrel",
    "nom5_n1d_linearize",
    "forced_wrong_repl",
)

RESOURCE_PROVE_REASONS = frozenset(
    {
        "timeout",
        "state_cap",
        "alphabet_cap",
        "dim_cap",
        "poly_term_cap",
        "layer_basis_cap",
        "layer_dim_cap",
        "trans_terms_cap",
    }
)

ZonePoly = Dict[Tuple[int, ...], int]


class _N1fResourceError(Exception):
    def __init__(self, reason: str, budget_key: Optional[str] = None) -> None:
        super().__init__(reason)
        self.reason = reason
        self.budget_key = budget_key


class _ZonePolyTermCapExceeded(Exception):
    """Raised when `_expand_zone_poly_ptb` exceeds `MAX_ZONE_POLY_TERMS` during Object (3)."""


def _new_obj_stat_map(kinds: Sequence[str]) -> Dict[str, Dict[str, int]]:
    return {k: {"objects_inspected": 0, "nominated": 0, "tested": 0, "proved": 0} for k in kinds}


@dataclass
class N1fPipelineResult:
    verdict: str  # "PROVED_EQUAL" | "REFUTED" | "UNKNOWN"
    stage: str    # "PROBES" | "N1D_*" | "N1F_CERT" | "N1F_N1" | "NONE"
    outcome: str  # Diagnostic bucket outcome
    reason: Optional[str]
    tree_obj: Optional[Dict[str, Any]]
    counterexample: Optional[Dict[str, int]] = None
    proved_stage: Optional[str] = None      # Non-None ONLY when verdict == "PROVED_EQUAL" (§4 item 7)
    last_tried_stage: Optional[str] = None  # Populated even when unproved
    hit_tree_size_limit: bool = False
    tree_size_limit_reason: Optional[str] = None
    elapsed_ms: float = 0.0
    n1d_replacements: int = 0
    n_blocks_initial: int = 0
    n_blocks_after_heal: int = 0
    n_top_zones_initial: int = 0
    n_top_zones_after_heal: int = 0
    n_abstracted_monomials: int = 0
    n_merged_monomials: int = 0
    has_shared_monomial: bool = False
    zone_poly_term_cap_hits: int = 0
    sub_budget_hits: Dict[str, int] = field(default_factory=dict)
    whole_expr_stats: Dict[str, Any] = field(
        default_factory=lambda: {"trials": 0, "proved": 0, "total_ms": 0.0, "per_cut_cap_hits": 0}
    )
    block_object_stats: Dict[str, Dict[str, int]] = field(default_factory=lambda: _new_obj_stat_map(BLOCK_OBJECT_KINDS))
    top_zone_object_stats: Dict[str, Dict[str, int]] = field(default_factory=lambda: _new_obj_stat_map(TOP_OBJECT_KINDS))
    nomination_stats: Dict[str, Dict[str, Any]] = field(
        default_factory=lambda: {
            s: {"nominated": 0, "tested": 0, "proved": 0, "proved_by_stage": {}} for s in NOM_SOURCES
        }
    )
    lemma_records: List[Dict[str, Any]] = field(default_factory=list)
    healed_obf_str: Optional[str] = None
    healed_out_str: Optional[str] = None
    abs_obf_str: Optional[str] = None
    abs_out_str: Optional[str] = None
    comm_canon_used: bool = False
    comm_canon_swaps: int = 0
    comm_canon_steps_added: int = 0
    comm_canon_fallback_reason: Optional[str] = None

    def bump_budget(self, key: str, delta: int = 1) -> None:
        self.sub_budget_hits[key] = self.sub_budget_hits.get(key, 0) + delta


# ---------------------------------------------------------------------------
# Polynomial Zone Helpers (for Object (3) and Step 6 Normalization)
# ---------------------------------------------------------------------------
def _zpoly_add(p1: ZonePoly, p2: ZonePoly, mask: int, sign: int = 1, term_cap: int = MAX_N1E_POLY_TERMS) -> ZonePoly:
    out = dict(p1)
    for m, c in p2.items():
        nv = (out.get(m, 0) + sign * c) & mask
        if nv == 0:
            out.pop(m, None)
        else:
            out[m] = nv
    if len(out) > term_cap:
        if term_cap == MAX_ZONE_POLY_TERMS:
            raise _ZonePolyTermCapExceeded()
        raise _N1fResourceError("poly_expand_term_cap", "norm_poly_terms_4096")
    return out


def _zpoly_scale(p: ZonePoly, fac: int, mask: int) -> ZonePoly:
    f = fac & mask
    if f == 0:
        return {}
    return {m: (c * f) & mask for m, c in p.items() if (c * f) & mask}


def _zpoly_mul(
    p1: ZonePoly,
    p2: ZonePoly,
    mask: int,
    term_cap: int = MAX_N1E_POLY_TERMS,
    deg_cap: int = MAX_N1E_POLY_DEG,
) -> ZonePoly:
    if not p1 or not p2:
        return {}
    out: ZonePoly = {}
    for m1, c1 in p1.items():
        for m2, c2 in p2.items():
            if len(m1) + len(m2) > deg_cap:
                if term_cap == MAX_ZONE_POLY_TERMS:
                    raise _ZonePolyTermCapExceeded()
                raise _N1fResourceError("poly_expand_deg_cap", "norm_poly_deg_32")
            mon = tuple(sorted(m1 + m2))
            nv = (out.get(mon, 0) + c1 * c2) & mask
            if nv == 0:
                out.pop(mon, None)
            else:
                out[mon] = nv
                if len(out) > term_cap:
                    if term_cap == MAX_ZONE_POLY_TERMS:
                        raise _ZonePolyTermCapExceeded()
                    raise _N1fResourceError("poly_expand_term_cap", "norm_poly_terms_4096")
    return out


# ---------------------------------------------------------------------------
# Fast Memoized `ProofTreeBuilder` Node Analyzer & Probe Fingerprinter
# ---------------------------------------------------------------------------
class _PtbAnalyzer:
    """Incremental structural & `R`-sample fingerprint index over `ProofTreeBuilder` nodes."""

    def __init__(self, ptb: ProofTreeBuilder, var_names: Sequence[str], w: int, seed: int = N1F_SEED) -> None:
        self.ptb = ptb
        self.w = w
        self.w_fp = min(w, 64)
        self.mask = (1 << w) - 1
        self.mask_fp = (1 << self.w_fp) - 1
        self.mask_u64 = np.uint64(self.mask_fp)
        self.n_probes = N1F_PROBES_W_GE_16 if w >= 16 else N1F_PROBES_SMALL_W
        rng = np.random.default_rng(seed)
        self.var_vecs: Dict[str, np.ndarray] = {}
        for nm in var_names:
            if self.w_fp == 64:
                vec = rng.integers(0, 1 << 64, size=self.n_probes, dtype=np.uint64)
            else:
                vec = rng.integers(0, 1 << self.w_fp, size=self.n_probes, dtype=np.uint64)
            self.var_vecs[nm] = vec
        self._rng = rng
        self._fp_cache: Dict[int, np.ndarray] = {}
        self._fp_bytes_cache: Dict[int, bytes] = {}
        self._reach_cache: Dict[int, Tuple[int, ...]] = {}
        # `(is_const, pure_poly_const_sv, has_zone_mul, has_nc_mul, has_arith_op, has_bw_op)`
        self._prop_cache: Dict[int, Tuple[bool, Optional[int], bool, bool, bool, bool]] = {}
        self._comp_cache: Dict[int, Tuple[int, int, int, int]] = {}

    def fp(self, nid: int) -> np.ndarray:
        vec = self._fp_cache.get(nid)
        if vec is not None:
            return vec
        ptb = self.ptb
        mask_u64 = self.mask_u64
        w = self.w
        stk: List[Tuple[int, bool]] = [(nid, False)]
        while stk:
            cur, done = stk.pop()
            if cur in self._fp_cache:
                continue
            tup = ptb._node_tuples[cur]
            op = tup[0]
            if op == "CONST":
                v_mod = np.uint64(tup[1] & self.mask_fp)
                self._fp_cache[cur] = np.full(self.n_probes, v_mod, dtype=np.uint64)
            elif op == "VAR":
                nm = tup[1]
                vv = self.var_vecs.get(nm)
                if vv is None:
                    if self.w_fp == 64:
                        vv = self._rng.integers(0, 1 << 64, size=self.n_probes, dtype=np.uint64)
                    else:
                        vv = self._rng.integers(0, 1 << self.w_fp, size=self.n_probes, dtype=np.uint64)
                    self.var_vecs[nm] = vv
                self._fp_cache[cur] = vv
            elif op in ALLOWED_TREE_UNARY_OPS:
                ch = tup[1]
                if not done:
                    stk.append((cur, True))
                    stk.append((ch, False))
                else:
                    cv = self._fp_cache[ch]
                    res = (-cv) if op == "NEG" else (~cv)
                    if w < 64:
                        res = res & mask_u64
                    self._fp_cache[cur] = res
            else:
                lc, rc = tup[1], tup[2]
                if not done:
                    stk.append((cur, True))
                    stk.append((rc, False))
                    stk.append((lc, False))
                else:
                    lv = self._fp_cache[lc]
                    if op == "SHL":
                        cz_r = ptb._const_z[rc]
                        if cz_r is None or cz_r >= self.w_fp:
                            res = np.zeros(self.n_probes, dtype=np.uint64)
                        else:
                            res = lv << np.uint64(cz_r)
                    else:
                        rv = self._fp_cache[rc]
                        if op == "ADD":
                            res = lv + rv
                        elif op == "SUB":
                            res = lv - rv
                        elif op == "MUL":
                            res = lv * rv
                        elif op == "AND":
                            res = lv & rv
                        elif op == "OR":
                            res = lv | rv
                        elif op == "XOR":
                            res = lv ^ rv
                        else:
                            raise RuntimeError(f"Unexpected op {op}")
                    if w < 64:
                        res = res & mask_u64
                    self._fp_cache[cur] = res
        return self._fp_cache[nid]

    def fp_bytes(self, nid: int) -> bytes:
        b = self._fp_bytes_cache.get(nid)
        if b is None:
            b = self.fp(nid).tobytes()
            self._fp_bytes_cache[nid] = b
        return b

    def reachable_postorder(self, root_nid: int) -> Tuple[int, ...]:
        cached = self._reach_cache.get(root_nid)
        if cached is not None:
            return cached
        ptb = self.ptb
        order: List[int] = []
        vis: Set[int] = set()
        stk: List[Tuple[int, bool]] = [(root_nid, False)]
        while stk:
            cur, done = stk.pop()
            if cur in vis and not done:
                continue
            tup = ptb._node_tuples[cur]
            op = tup[0]
            if op in ("VAR", "CONST"):
                if cur not in vis:
                    vis.add(cur)
                    order.append(cur)
            elif op in ALLOWED_TREE_UNARY_OPS:
                if not done:
                    vis.add(cur)
                    stk.append((cur, True))
                    if tup[1] not in vis:
                        stk.append((tup[1], False))
                else:
                    order.append(cur)
            else:
                if not done:
                    vis.add(cur)
                    stk.append((cur, True))
                    if tup[2] not in vis:
                        stk.append((tup[2], False))
                    if tup[1] not in vis:
                        stk.append((tup[1], False))
                else:
                    order.append(cur)
        res = tuple(order)
        self._reach_cache[root_nid] = res
        return res

    def props(self, nid: int) -> Tuple[bool, Optional[int], bool, bool, bool, bool]:
        """Return `(is_const, pure_poly_const_sv, has_zone_mul, has_nc_mul, has_arith_op, has_bw_op)`."""
        p = self._prop_cache.get(nid)
        if p is not None:
            return p
        ptb = self.ptb
        mask = self.mask
        for cur in self.reachable_postorder(nid):
            if cur in self._prop_cache:
                continue
            tup = ptb._node_tuples[cur]
            op = tup[0]
            cz = ptb._const_z[cur]
            is_c = cz is not None
            if op == "CONST":
                sv = cz if (cz is not None and 0 <= cz <= mask) else None
                self._prop_cache[cur] = (True, sv, False, False, False, False)
            elif op == "VAR":
                self._prop_cache[cur] = (False, None, False, False, False, False)
            elif op in ALLOWED_TREE_UNARY_OPS:
                ch = tup[1]
                _c_ic, c_sv, c_zm, c_ncm, c_ar, c_bw = self._prop_cache[ch]
                sv = cz if (is_c and c_sv is not None and 0 <= cz <= mask) else None
                zm = False if is_c else c_zm
                ar = c_ar or (op == "NEG")
                bw = c_bw or (op == "NOT")
                self._prop_cache[cur] = (is_c, sv, zm, False if is_c else c_ncm, ar, bw)
            else:
                lc, rc = tup[1], tup[2]
                l_ic, l_sv, l_zm, l_ncm, l_ar, l_bw = self._prop_cache[lc]
                r_ic, r_sv, r_zm, r_ncm, r_ar, r_bw = self._prop_cache[rc]
                if op == "MUL":
                    is_nc = (not l_ic) and (not r_ic)
                    sv = cz if (is_c and l_sv is not None and r_sv is not None and 0 <= cz <= mask) else None
                    zm = False if is_c else (is_nc or l_zm or r_zm)
                    ncm = False if is_c else (is_nc or l_ncm or r_ncm)
                    self._prop_cache[cur] = (is_c, sv, zm, ncm, True, l_bw or r_bw)
                elif op in ("ADD", "SUB"):
                    sv = cz if (is_c and l_sv is not None and r_sv is not None and 0 <= cz <= mask) else None
                    zm = False if is_c else (l_zm or r_zm)
                    ncm = False if is_c else (l_ncm or r_ncm)
                    self._prop_cache[cur] = (is_c, sv, zm, ncm, True, l_bw or r_bw)
                elif op == "SHL":
                    sv = cz if (is_c and l_sv is not None and r_sv is not None and 0 <= cz <= mask) else None
                    zm = False if is_c else (l_zm if r_sv is not None else False)
                    ncm = False if is_c else l_ncm
                    self._prop_cache[cur] = (is_c, sv, zm, ncm, True, l_bw or r_bw)
                else:
                    self._prop_cache[cur] = (is_c, None, False, False if is_c else (l_ncm or r_ncm), l_ar or r_ar, True)
        return self._prop_cache[nid]

    def is_poly_zone_operator(self, nid: int) -> bool:
        """True iff `nid` is non-constant and its root operator is in `{ADD, SUB, NEG, MUL, NOT, SHL(const)}`."""
        if self.props(nid)[0]:
            return False
        tup = self.ptb._node_tuples[nid]
        op = tup[0]
        if op in ("ADD", "SUB", "NEG", "MUL", "NOT"):
            return True
        if op == "SHL":
            return self.props(tup[2])[1] is not None
        return False

    def is_poly_zone_node(self, nid: int) -> bool:
        """True iff `nid` is a block-eligible polynomial zone node containing a zone-level non-const `MUL`."""
        return self.props(nid)[2] and self.is_poly_zone_operator(nid)

    def is_top_zone_root(self, nid: int) -> bool:
        """True iff expression root `nid` forms a §2 top-level polynomial zone (`顶层区`) with non-const `MUL`."""
        # §2 L40-42: root is in {ADD, SUB, MUL, NEG, NOT, SHL(const)} (not AND/OR/XOR/VAR/CONST)
        # and has at least one non-constant MUL anywhere in its subgraph (including inside bitwise leaves).
        return self.props(nid)[3] and self.is_poly_zone_operator(nid)

    def comp_key(self, nid: int) -> Tuple[int, int, int, int]:
        """Strict well-founded complexity tuple `(has_nc_mul, n_in_bw_nc_mul, n_nc_mul, dag_size)`."""
        ck = self._comp_cache.get(nid)
        if ck is not None:
            return ck
        ptb = self.ptb
        reach = self.reachable_postorder(nid)
        dag_sz = len(reach)
        nc_muls: Set[int] = set()
        for u in reach:
            tup = ptb._node_tuples[u]
            if tup[0] == "MUL" and (not self.props(tup[1])[0]) and (not self.props(tup[2])[0]):
                nc_muls.add(u)
        if not nc_muls:
            res = (0, 0, 0, dag_sz)
            self._comp_cache[nid] = res
            return res
        in_bw_muls: Set[int] = set()
        vis: Set[Tuple[int, bool]] = set()
        stk: List[Tuple[int, bool]] = [(nid, False)]
        while stk:
            cur, ubw = stk.pop()
            if (cur, ubw) in vis:
                continue
            vis.add((cur, ubw))
            if ubw and cur in nc_muls:
                in_bw_muls.add(cur)
            tup = ptb._node_tuples[cur]
            op = tup[0]
            if op in ALLOWED_TREE_UNARY_OPS:
                stk.append((tup[1], ubw))
            elif op in ALLOWED_TREE_BINARY_OPS:
                nxt = True if op in ("AND", "OR", "XOR") else ubw
                stk.append((tup[1], nxt))
                if op != "SHL":
                    stk.append((tup[2], nxt))
        res = (1, len(in_bw_muls), len(nc_muls), dag_sz)
        self._comp_cache[nid] = res
        return res

    def has_mul_in_bw(self, nid: int) -> bool:
        return self.comp_key(nid)[1] > 0

    def dag_size(self, nid: int) -> int:
        return len(self.reachable_postorder(nid))


# ---------------------------------------------------------------------------
# Block & Top-Level Zone Extraction
# ---------------------------------------------------------------------------
def _find_blocks_in_roots(ana: _PtbAnalyzer, roots: Sequence[int]) -> List[int]:
    ptb = ana.ptb
    seen_reach: Set[int] = set()
    topo_all: List[int] = []
    for r in roots:
        for u in ana.reachable_postorder(r):
            if u not in seen_reach:
                seen_reach.add(u)
                topo_all.append(u)
    block_set: Set[int] = set()
    for u in topo_all:
        tup = ptb._node_tuples[u]
        if tup[0] in ("AND", "OR", "XOR"):
            for side in (tup[1], tup[2]):
                if ana.is_poly_zone_node(side):
                    block_set.add(side)
    return [u for u in topo_all if u in block_set]


def _find_top_zones_in_roots(ana: _PtbAnalyzer, roots: Sequence[int]) -> List[int]:
    out: List[int] = []
    seen: Set[int] = set()
    for r in roots:
        if r not in seen and ana.is_top_zone_root(r):
            seen.add(r)
            out.append(r)
    return out


def _extract_poly_zone(ana: _PtbAnalyzer, zone_root: int) -> Tuple[List[int], List[int]]:
    """Decompose `zone_root`'s polynomial zone into `(zone_internal_postorder, zone_leaves)`.

    Zone operators: `{ADD, SUB, NEG, MUL, NOT, SHL(pure-poly-const)}`.
    Zone leaves: `VAR` and `AND/OR/XOR` (non-constant). `CONST` subtrees stay constants.
    """
    ptb = ana.ptb
    zone_vis: Set[int] = set()
    leaves_set: Set[int] = set()
    stk = [zone_root]
    while stk:
        cu = stk.pop()
        if cu in zone_vis or cu in leaves_set:
            continue
        if ana.props(cu)[0]:
            zone_vis.add(cu)
            continue
        tup = ptb._node_tuples[cu]
        op = tup[0]
        if op in ("ADD", "SUB", "MUL"):
            zone_vis.add(cu)
            stk.append(tup[1])
            stk.append(tup[2])
        elif op in ("NEG", "NOT"):
            zone_vis.add(cu)
            stk.append(tup[1])
        elif op == "SHL":
            if ana.props(tup[2])[1] is not None:
                zone_vis.add(cu)
                stk.append(tup[1])
            else:
                leaves_set.add(cu)
        else:
            leaves_set.add(cu)
    post = [u for u in ana.reachable_postorder(zone_root) if u in zone_vis and not ana.props(u)[0]]
    leaves = [u for u in ana.reachable_postorder(zone_root) if u in leaves_set]
    return post, leaves


def _flatten_same_bw_op(ptb: ProofTreeBuilder, nid: int, target_op: str) -> List[int]:
    out: List[int] = []
    stk = [nid]
    while stk:
        cur = stk.pop()
        tup = ptb._node_tuples[cur]
        if tup[0] == target_op:
            stk.append(tup[2])
            stk.append(tup[1])
        else:
            out.append(cur)
    return out


def _unpack_leaves_one_level(ana: _PtbAnalyzer, leaves: Sequence[int]) -> List[int]:
    ptb = ana.ptb
    pool: List[int] = []
    seen: Set[int] = set()

    def add_op(u: int) -> None:
        if ana.props(u)[0]:
            return
        if u not in seen and len(pool) < MAX_OPS_PER_OBJECT:
            seen.add(u)
            pool.append(u)
        cur = u
        for _ in range(2):
            tup = ptb._node_tuples[cur]
            if tup[0] in ("NOT", "NEG") and not ana.props(tup[1])[0]:
                ch = tup[1]
                if ch not in seen and len(pool) < MAX_OPS_PER_OBJECT:
                    seen.add(ch)
                    pool.append(ch)
                cur = ch
            else:
                break

    for lf in leaves:
        add_op(lf)
        tup = ptb._node_tuples[lf]
        op = tup[0]
        if op in ("AND", "OR"):
            flat = _flatten_same_bw_op(ptb, lf, op)
            non_consts = [x for x in flat if not ana.props(x)[0]]
            has_const_in_chain = any(ana.props(x)[0] for x in flat)
            for x in non_consts:
                add_op(x)
            if has_const_in_chain and 2 <= len(non_consts) <= 4:
                comb = non_consts[0]
                for x in non_consts[1:]:
                    comb = ptb.binary(op, comb, x)
                add_op(comb)
        elif op == "XOR":
            add_op(tup[1])
            add_op(tup[2])

    pool.sort(key=lambda u: (ana.dag_size(u), u))
    return pool[:MAX_OPS_PER_OBJECT]


# ---------------------------------------------------------------------------
# Step 4: Certified Local-Lemma Prover (`prove_step4_local_lemma`)
# ---------------------------------------------------------------------------
def _collect_nonshift_nodes_and_mul_barriers(
    ana: _PtbAnalyzer, root_nid: int
) -> Tuple[Set[int], Set[int], Dict[int, Set[int]]]:
    ptb = ana.ptb
    nonconst_nodes: Set[int] = set()
    mul_barriers: Set[int] = set()
    parents_of: Dict[int, Set[int]] = {root_nid: {-1}}
    vis: Set[int] = set()
    stk = [root_nid]
    while stk:
        cur = stk.pop()
        if cur in vis:
            continue
        vis.add(cur)
        if not ana.props(cur)[0]:
            nonconst_nodes.add(cur)
        tup = ptb._node_tuples[cur]
        op = tup[0]
        if op in ALLOWED_TREE_UNARY_OPS:
            ch = tup[1]
            parents_of.setdefault(ch, set()).add(cur)
            stk.append(ch)
        elif op in ALLOWED_TREE_BINARY_OPS:
            lc, rc = tup[1], tup[2]
            parents_of.setdefault(lc, set()).add(cur)
            stk.append(lc)
            if op != "SHL":
                parents_of.setdefault(rc, set()).add(cur)
                stk.append(rc)
            if op in ("AND", "OR", "XOR"):
                for side in (lc, rc):
                    if ana.is_poly_zone_node(side):
                        core = side
                        while ptb._node_tuples[core][0] in ("NOT", "NEG"):
                            core = ptb._node_tuples[core][1]
                        if not ana.props(core)[0]:
                            mul_barriers.add(core)
    return nonconst_nodes, mul_barriers, parents_of


def _build_cut_abstraction(
    ana: _PtbAnalyzer,
    lhs_nid: int,
    rhs_nid: int,
    cut_candidates: Set[int],
) -> Tuple[int, int, Dict[str, int]]:
    ptb = ana.ptb
    nid_to_var: Dict[int, str] = {}

    def get_lv(u: int) -> int:
        vnm = nid_to_var.get(u)
        if vnm is None:
            vnm = ptb.fresh_var("__j3b_lv")
            nid_to_var[u] = vnm
        return ptb.var(vnm)

    memo: Dict[int, int] = {}

    def rewrite(root: int) -> int:
        stk: List[Tuple[int, bool]] = [(root, False)]
        while stk:
            cur, done = stk.pop()
            if cur in memo:
                continue
            if cur in cut_candidates and cur != lhs_nid and cur != rhs_nid:
                memo[cur] = get_lv(cur)
                continue
            if ana.props(cur)[0]:
                memo[cur] = cur
                continue
            tup = ptb._node_tuples[cur]
            op = tup[0]
            if op in ("VAR", "CONST"):
                memo[cur] = cur
            elif op in ALLOWED_TREE_UNARY_OPS:
                ch = tup[1]
                if not done:
                    stk.append((cur, True))
                    stk.append((ch, False))
                else:
                    nch = memo[ch]
                    memo[cur] = cur if nch == ch else ptb.unary(op, nch)
            else:
                lc, rc = tup[1], tup[2]
                if op == "SHL":
                    if not done:
                        stk.append((cur, True))
                        stk.append((lc, False))
                    else:
                        nlc = memo[lc]
                        memo[cur] = cur if nlc == lc else ptb.binary("SHL", nlc, rc)
                else:
                    if not done:
                        stk.append((cur, True))
                        stk.append((rc, False))
                        stk.append((lc, False))
                    else:
                        nlc, nrc = memo[lc], memo[rc]
                        memo[cur] = cur if (nlc == lc and nrc == rc) else ptb.binary(op, nlc, nrc)
        return memo[root]

    abs_l = rewrite(lhs_nid)
    abs_r = rewrite(rhs_nid)
    sigma = {vnm: u for u, vnm in nid_to_var.items()}
    return abs_l, abs_r, sigma


def prove_step4_local_lemma(
    ana: _PtbAnalyzer,
    lhs_nid: int,
    rhs_nid: int,
    w: int,
    deadline: float,
    emit_cert: bool = True,
    cert_cache: Optional[Dict[Tuple[str, str], Tuple[str, Dict[str, Any]]]] = None,
    res_stats: Optional[N1fPipelineResult] = None,
) -> Tuple[
    str,
    Optional[str],
    Optional[str],
    Optional[Dict[str, Any]],
    Optional[Tuple[int, int, Dict[str, int], str, str]],
    List[Tuple[str, str, Optional[str]]],
    int,
]:
    """Prove `lhs_nid == rhs_nid` via local-variable abstraction over certified stages (NO `A4X`).

    Returns `(verdict, proved_stage, reason, cert_obj, cut_bundle_or_None, all_stages_tried, per_cut_cap_hits)`.
    """
    ptb = ana.ptb
    if lhs_nid == rhs_nid:
        return "PROVED_EQUAL", "REFL", None, None, None, [("REFL", "PROVED_EQUAL", None)], 0

    sl, mb_l, par_l = _collect_nonshift_nodes_and_mul_barriers(ana, lhs_nid)
    sr, mb_r, par_r = _collect_nonshift_nodes_and_mul_barriers(ana, rhs_nid)
    shared = (sl & sr) - {lhs_nid, rhs_nid}
    mul_barriers = (mb_l | mb_r) - {lhs_nid, rhs_nid}

    shared_unpacked = set(shared)
    changed = True
    while changed:
        changed = False
        for u in list(shared_unpacked):
            if u in mul_barriers or ana.props(u)[3]:
                continue
            tup = ptb._node_tuples[u]
            op = tup[0]
            if op in ("AND", "OR"):
                chain_internal: Set[int] = {u}
                child_ops: List[int] = []
                stk = [u]
                while stk:
                    cur = stk.pop()
                    ct = ptb._node_tuples[cur]
                    if ct[0] == op:
                        chain_internal.add(cur)
                        stk.append(ct[1])
                        stk.append(ct[2])
                    elif not ana.props(cur)[0]:
                        child_ops.append(cur)
            elif op in ("XOR", "ADD", "SUB"):
                chain_internal = {u}
                child_ops = [x for x in (tup[1], tup[2]) if not ana.props(x)[0]]
            elif op in ("NOT", "NEG"):
                chain_internal = {u}
                child_ops = [tup[1]] if not ana.props(tup[1])[0] else []
            else:
                continue
            leaked = False
            for ch in child_ops:
                p_all = par_l.get(ch, set()) | par_r.get(ch, set())
                if any(p not in chain_internal for p in p_all):
                    leaked = True
                    break
            if leaked:
                shared_unpacked.discard(u)
                changed = True

    cut_sets: List[Set[int]] = [
        shared | mul_barriers,
        shared_unpacked | mul_barriers,
        set(mul_barriers),
    ]

    seen_abs_pairs: Set[Tuple[str, str]] = set()
    all_stages_tried: List[Tuple[str, str, Optional[str]]] = []
    last_reason: Optional[str] = None
    per_cut_hits = 0

    for cset in cut_sets:
        if time.perf_counter() > deadline:
            return "UNKNOWN", None, "timeout", None, None, all_stages_tried, per_cut_hits
        abs_l, abs_r, sigma = _build_cut_abstraction(ana, lhs_nid, rhs_nid, cset)
        le_s = ptb.to_infix_node(abs_l)
        re_s = ptb.to_infix_node(abs_r)
        if len(le_s) > MAX_LEAF_EXPR_CHARS or len(re_s) > MAX_LEAF_EXPR_CHARS:
            last_reason = "leaf_expr_len_limit"
            continue
        gl = parse_standalone(le_s, w)
        gr = parse_standalone(re_s, w)
        vnames = sorted(gl.var_set | gr.var_set)
        pair_sig = (le_s, re_s)
        if pair_sig in seen_abs_pairs:
            continue
        seen_abs_pairs.add(pair_sig)

        if cert_cache is not None and emit_cert and pair_sig in cert_cache:
            st_cached, cert_cached = cert_cache[pair_sig]
            all_stages_tried.append((st_cached, "PROVED_EQUAL", None))
            return (
                "PROVED_EQUAL",
                st_cached,
                None,
                cert_cached,
                (abs_l, abs_r, sigma, le_s, re_s),
                all_stages_tried,
                per_cut_hits,
            )

        dl = parsed_graph_to_expr_dag(gl, vnames)
        dr = parsed_graph_to_expr_dag(gr, vnames)
        now_t = time.perf_counter()
        cut_capped = (now_t + LEMMA_PER_CUT_CAP_S) < deadline
        per_cut_dl = min(deadline, now_t + LEMMA_PER_CUT_CAP_S)
        cpr = _prove_certified_pair(dl, dr, w, per_cut_dl, emit_cert=emit_cert, allow_refute=False)
        all_stages_tried.extend(cpr.stages_tried)
        if cpr.reason == "timeout" and cut_capped and time.perf_counter() < deadline:
            per_cut_hits += 1
            if res_stats is not None:
                res_stats.bump_budget("lemma_per_cut_2.5s")
        for st_nm, st_v, st_r in cpr.stages_tried:
            if res_stats is not None and st_v == "UNKNOWN" and st_r == "timeout" and time.perf_counter() < per_cut_dl:
                if st_nm == "RULE2_FF":
                    res_stats.bump_budget("cert_pair_rule2_4.0s")
                elif st_nm == "RULE1_SYNTACTIC":
                    res_stats.bump_budget("cert_pair_rule1_syn_3.0s")
                elif st_nm == "RULE1_ATOM_SIMP":
                    res_stats.bump_budget("cert_pair_rule1_as_4.0s")
        last_reason = cpr.reason
        if cpr.verdict == "PROVED_EQUAL" and (cpr.cert_obj is not None or not emit_cert) and cpr.proved_stage is not None:
            if cert_cache is not None and cpr.cert_obj is not None:
                cert_cache[pair_sig] = (cpr.proved_stage, cpr.cert_obj)
            return (
                "PROVED_EQUAL",
                cpr.proved_stage,
                None,
                cpr.cert_obj,
                (abs_l, abs_r, sigma, le_s, re_s),
                all_stages_tried,
                per_cut_hits,
            )

    return "UNKNOWN", None, last_reason, None, None, all_stages_tried, per_cut_hits


def _emit_step4_proof_step(
    ptb: ProofTreeBuilder,
    lhs_nid: int,
    rhs_nid: int,
    cert_obj: Dict[str, Any],
    cut_bundle: Tuple[int, int, Dict[str, int], str, str],
) -> int:
    abs_l, abs_r, sigma, le_s, re_s = cut_bundle
    s_leaf = ptb.add_leaf(abs_l, abs_r, cert_obj, lhs_expr=le_s, rhs_expr=re_s)
    s_inst = ptb.add_subst(s_leaf, sigma)
    il, ir = ptb.step_pairs[s_inst]
    if il != lhs_nid or ir != rhs_nid:
        raise RuntimeError(f"Step 4 SUBST conclusion ({il}, {ir}) != expected ({lhs_nid}, {rhs_nid})")
    return s_inst


def _replace_node_globally(
    ana: _PtbAnalyzer,
    root_nid: int,
    cur_step: Optional[int],
    target_nid: int,
    repl_nid: int,
    target_step: int,
) -> Tuple[int, Optional[int]]:
    if target_nid == repl_nid:
        return root_nid, cur_step
    if target_nid not in ana.reachable_postorder(root_nid):
        return root_nid, cur_step
    ptb = ana.ptb
    hole = ptb.hole_var
    hole_nid = ptb.var(hole)
    memo: Dict[int, int] = {}
    stk: List[Tuple[int, bool]] = [(root_nid, False)]
    while stk:
        cur, done = stk.pop()
        if cur in memo:
            continue
        if cur == target_nid:
            memo[cur] = hole_nid
            continue
        if ana.props(cur)[0]:
            memo[cur] = cur
            continue
        tup = ptb._node_tuples[cur]
        op = tup[0]
        if op in ("VAR", "CONST"):
            memo[cur] = cur
        elif op in ALLOWED_TREE_UNARY_OPS:
            ch = tup[1]
            if not done:
                stk.append((cur, True))
                stk.append((ch, False))
            else:
                nch = memo[ch]
                memo[cur] = cur if nch == ch else ptb.unary(op, nch)
        else:
            lc, rc = tup[1], tup[2]
            if op == "SHL":
                if not done:
                    stk.append((cur, True))
                    stk.append((lc, False))
                else:
                    nlc = memo[lc]
                    memo[cur] = cur if nlc == lc else ptb.binary("SHL", nlc, rc)
            else:
                if not done:
                    stk.append((cur, True))
                    stk.append((rc, False))
                    stk.append((lc, False))
                else:
                    nlc, nrc = memo[lc], memo[rc]
                    memo[cur] = cur if (nlc == lc and nrc == rc) else ptb.binary(op, nlc, nrc)
    ctx_nid = memo[root_nid]
    if ctx_nid == root_nid:
        return root_nid, cur_step
    s_cong = ptb.add_cong(target_step, ctx_nid, hole)
    cl, cr = ptb.step_pairs[s_cong]
    if cl != root_nid:
        raise RuntimeError(f"Global CONG lhs mismatch: {cl} != {root_nid}")
    return cr, ptb.add_trans(cur_step, s_cong)


# ---------------------------------------------------------------------------
# 2-adic Coefficient Noise Stripper & Candidate Nomination (`nom1` .. `nom5`)
# ---------------------------------------------------------------------------
def _denoise_coeff_2adic_on_probes(c_mod: int, col_fp: np.ndarray, w: int) -> int:
    """Return smallest-`|c|` probe-equivalent representative of `c_mod` modulo `2^w` (§2 Pitfall 4).

    Checks `c_mod mod 2^k` (`k = w - 1 .. 1`, both positive and negative symmetric representatives)
    and `0`, retaining the smallest `(abs(c_signed), c_signed < 0)` satisfying
    `(c_cand * col_fp) == (c_mod * col_fp) mod 2^w` across all `R` probes.
    """
    mask_full = (1 << w) - 1
    w_fp = min(w, 64)
    mask = (1 << w_fp) - 1
    c_mod &= mask
    if c_mod == 0:
        return 0
    mask_u64 = np.uint64(mask)
    target = col_fp * np.uint64(c_mod)
    if w_fp < 64:
        target = target & mask_u64
    if bool(np.all(target == 0)):
        return 0

    best_s = nl._signed_w(c_mod, w_fp)
    best_key = (abs(best_s), 0 if best_s >= 0 else 1)

    for k in range(w_fp - 1, 0, -1):
        mod_k = 1 << k
        rem_k = c_mod & (mod_k - 1)
        half_k = 1 << (k - 1)
        sym_k = rem_k if rem_k <= half_k else (rem_k - mod_k)
        for cand_s in (sym_k, rem_k, rem_k - mod_k):
            key_c = (abs(cand_s), 0 if cand_s >= 0 else 1)
            if key_c < best_key:
                prod = col_fp * np.uint64(cand_s & mask)
                if w_fp < 64:
                    prod = prod & mask_u64
                if np.array_equal(prod, target):
                    best_s = cand_s
                    best_key = key_c
    return best_s & mask_full


def _solve_const_multiple_on_probes(target_fp: np.ndarray, x_fp: np.ndarray, w: int) -> Optional[int]:
    w_fp = min(w, 64)
    mask = (1 << w_fp) - 1
    mask_u64 = np.uint64(mask)
    nz = np.flatnonzero(x_fp)
    if nz.size == 0:
        return None
    best_idx = -1
    best_e = w_fp + 1
    best_odd = 1
    for idx in nz[:24]:
        val = int(x_fp[int(idx)])
        e, odd = _v2_and_odd(val)
        if e < best_e:
            best_e = e
            best_odd = odd
            best_idx = int(idx)
            if e == 0:
                break
    t_val = int(target_fp[best_idx])
    if t_val != 0:
        te, _ = _v2_and_odd(t_val)
        if te < best_e:
            return None
    mod_rem = (1 << (w_fp - best_e)) - 1
    inv = _inv_odd_mod_2w(best_odd, w_fp)
    c_mod = ((t_val >> best_e) * inv) & mod_rem
    half_rem = 1 << (w_fp - best_e - 1)
    c_signed_sub = c_mod - (1 << (w_fp - best_e)) if c_mod >= half_rem else c_mod
    c_u64 = np.uint64(c_signed_sub & mask)
    prod = x_fp * c_u64
    if w_fp < 64:
        prod = prod & mask_u64
    if not np.array_equal(prod, target_fp):
        return None
    c_final = nl._signed_w(int(c_u64), w_fp)
    return None if c_final == 0 else c_final


def _build_linear_combo_nid(
    ptb: ProofTreeBuilder, terms: Sequence[Tuple[int, int]], const_term_mod: int, w: int
) -> int:
    pieces: List[int] = []
    if const_term_mod != 0:
        pieces.append(ptb.const(nl._signed_w(const_term_mod, w)))
    for col_nid, coeff_mod in terms:
        sc = nl._signed_w(coeff_mod, w)
        if sc == 0:
            continue
        if sc == 1:
            pieces.append(col_nid)
        elif sc == -1:
            pieces.append(ptb.unary("NEG", col_nid))
        else:
            pieces.append(ptb.binary("MUL", ptb.const(sc), col_nid))
    if not pieces:
        return ptb.const(0)
    acc = pieces[0]
    for p in pieces[1:]:
        acc = ptb.binary("ADD", acc, p)
    return acc


def _howell_relations_for_columns(
    ana: _PtbAnalyzer, col_nids: Sequence[int], center_mod_kernel: bool = False
) -> np.ndarray:
    K = len(col_nids)
    if K == 0 or K > MAX_HOWELL_COLS:
        return np.zeros((0, 0), dtype=np.uint64)
    R = ana.n_probes
    if R < K + 32 or not (1 <= ana.w <= 64):
        return np.zeros((0, 0), dtype=np.uint64)
    sub = HowellSubmodule(R + K, ana.w)
    for k, cnid in enumerate(col_nids):
        row = np.zeros(R + K, dtype=np.uint64)
        row[:R] = ana.fp(cnid)
        row[R + k] = np.uint64(1)
        sub.insert(row)
    H = sub.canonical_matrix()
    if H.shape[0] == 0:
        return np.zeros((0, K), dtype=np.uint64)
    zero_eval_mask = ~np.any(H[:, :R] != 0, axis=1)
    rels = H[zero_eval_mask, R:].copy()
    if center_mod_kernel and rels.shape[0] > 1:
        n_rows = rels.shape[0]
        pivs: List[Tuple[int, int]] = []
        for r_i in range(n_rows):
            nz = np.flatnonzero(rels[r_i])
            if nz.size == 0:
                pivs.append((-1, 0))
                continue
            pc = int(nz[0])
            pv = int(rels[r_i, pc])
            pe = (pv & -pv).bit_length() - 1
            pivs.append((pc, pe))
        mask_u64 = np.uint64(ana.mask)
        for idx in range(n_rows - 1, -1, -1):
            pc, pe = pivs[idx]
            if pc <= 0 or pe < 1:
                continue
            half = 1 << (pe - 1)
            step = 1 << pe
            for r_up in range(idx):
                v = int(rels[r_up, pc])
                if half < v < step:
                    rels[r_up] = rels[r_up] + rels[idx]
                    if ana.w < 64:
                        rels[r_up] &= mask_u64
    return rels


def _nominate_for_single_object(
    ana: _PtbAnalyzer,
    obj_nid: int,
    obj_kind: str,
    fp_index_existing: Dict[bytes, List[int]],
    linear_back_pool: Sequence[int],
    other_side_mons: Sequence[int],
    deadline: float,
    res_stats: N1fPipelineResult,
    enable_2adic_cano: bool = True,
    forced_wrong_repl_fn: Optional[Callable[[_PtbAnalyzer, int, str], Optional[List[int]]]] = None,
) -> Tuple[List[Tuple[int, str]], int]:
    """Generate fingerprint-matched, strictly simpler candidate `(cand_nid, nom_source)` pairs."""
    if forced_wrong_repl_fn is not None:
        forced = forced_wrong_repl_fn(ana, obj_nid, obj_kind)
        if forced:
            res_stats.nomination_stats["forced_wrong_repl"]["nominated"] += len(forced)
            return [(fnid, "forced_wrong_repl") for fnid in forced[:MAX_PROVER_CANDS_PER_OBJECT]], len(forced)

    ptb = ana.ptb
    w = ana.w
    mask = ana.mask
    obj_fp = ana.fp(obj_nid)
    obj_fp_b = ana.fp_bytes(obj_nid)
    obj_ck = ana.comp_key(obj_nid)
    nom_stats = res_stats.nomination_stats

    matched: Dict[int, Tuple[str, int]] = {}
    seq_counter = 0
    total_nominated = 0

    def consider(cand_nid: int, src: str, already_fp_checked: bool = False) -> None:
        nonlocal seq_counter, total_nominated
        total_nominated += 1
        nom_stats[src]["nominated"] += 1
        if total_nominated > MAX_NOMINATIONS_PER_OBJECT:
            raise _N1fResourceError("nomination_cap_exceeded", "nominations_16384")
        if cand_nid == obj_nid:
            return
        if not already_fp_checked and ana.fp_bytes(cand_nid) != obj_fp_b:
            return
        if not (ana.comp_key(cand_nid) < obj_ck):
            return
        if cand_nid not in matched:
            matched[cand_nid] = (src, seq_counter)
            seq_counter += 1

    # Source 1: Constant
    first_v = obj_fp[0]
    if bool(np.all(obj_fp == first_v)):
        c_nid = ptb.const(nl._signed_w(int(first_v), w))
        consider(c_nid, "nom1_const", already_fp_checked=True)

    # Source 2: Existing sub-expressions (including other side's root -> "整式对整式" kept per §2 Pitfall 2!)
    for ex_nid in fp_index_existing.get(obj_fp_b, ()):
        consider(ex_nid, "nom2_existing_subexpr", already_fp_checked=True)
    neg_fp = (-obj_fp) & ana.mask_u64 if w < 64 else (-obj_fp)
    for ex_nid in fp_index_existing.get(neg_fp.tobytes(), ()):
        consider(ptb.unary("NEG", ex_nid), "nom2_existing_subexpr", already_fp_checked=True)
    not_fp = (~obj_fp) & ana.mask_u64 if w < 64 else (~obj_fp)
    for ex_nid in fp_index_existing.get(not_fp.tobytes(), ()):
        consider(ptb.unary("NOT", ex_nid), "nom2_existing_subexpr", already_fp_checked=True)

    _z_post, z_leaves = _extract_poly_zone(ana, obj_nid)
    ops_pool = _unpack_leaves_one_level(ana, z_leaves)

    # Source 3: Unpacked leaf operand combinations
    prod_pool: List[int] = []
    for x_nid in ops_pool:
        if time.perf_counter() > deadline:
            raise ProverTimeout()
        consider(x_nid, "nom3_leaf_op_combo")
        consider(ptb.unary("NEG", x_nid), "nom3_leaf_op_combo")
        consider(ptb.unary("NOT", x_nid), "nom3_leaf_op_combo")
        c_mult = _solve_const_multiple_on_probes(obj_fp, ana.fp(x_nid), w)
        if c_mult is not None and c_mult not in (0, 1, -1):
            consider(ptb.binary("MUL", ptb.const(c_mult), x_nid), "nom3_leaf_op_combo", already_fp_checked=True)

    if obj_kind in (
        "1_block_root",
        "2_inner_mul_subnode",
        "5_outer_linear_shell",
        "top_1_root",
        "top_2_inner_mul_subnode",
    ):
        allow_xy_mul = ana.props(obj_nid)[3]
        cap_pairs = min(len(ops_pool), 28)
        for i in range(cap_pairs):
            xi = ops_pool[i]
            for j in range(i, cap_pairs):
                yj = ops_pool[j]
                if allow_xy_mul:
                    xy = ptb.binary("MUL", xi, yj)
                    prod_pool.append(xy)
                    consider(xy, "nom3_leaf_op_combo")
                    consider(ptb.unary("NEG", xy), "nom3_leaf_op_combo")
                    consider(ptb.unary("NOT", xy), "nom3_leaf_op_combo")
                if i != j:
                    s_add = ptb.binary("ADD", xi, yj)
                    s_sub1 = ptb.binary("SUB", xi, yj)
                    s_sub2 = ptb.binary("SUB", yj, xi)
                    for sn in (s_add, s_sub1, s_sub2):
                        consider(sn, "nom3_leaf_op_combo")
                        consider(ptb.unary("NEG", sn), "nom3_leaf_op_combo")
                        consider(ptb.unary("NOT", sn), "nom3_leaf_op_combo")

    # Source 4: Howell mod-2^w linear relation (with optional 2-adic coefficient denoising)
    back_cols: List[int] = []
    seen_cols: Set[int] = {obj_nid}

    def push_back_col(cn: int) -> None:
        if cn not in seen_cols and not ana.props(cn)[0] and len(back_cols) < MAX_HOWELL_COLS - 2:
            if ana.comp_key(cn) < obj_ck:
                seen_cols.add(cn)
                back_cols.append(cn)

    if ana.props(obj_nid)[3]:
        for p_nid in prod_pool:
            push_back_col(p_nid)
        for om in other_side_mons:
            push_back_col(om)
    for op_u in ops_pool:
        push_back_col(op_u)
    if obj_kind in ("4_linear_factor", "5_outer_linear_shell"):
        for lb in linear_back_pool:
            push_back_col(lb)

    back_cols.sort(key=lambda u: (-ana.comp_key(u)[0], -ana.comp_key(u)[2], -ana.dag_size(u), u))
    one_nid = ptb.const(1)
    all_cols = [obj_nid] + back_cols + [one_nid]
    rels = _howell_relations_for_columns(ana, all_cols, center_mod_kernel=enable_2adic_cano)
    for r_idx in range(rels.shape[0]):
        rel = rels[r_idx]
        c0_piv = int(rel[0])
        if c0_piv == 0 or (c0_piv & 1) == 0:
            continue
        inv_piv = _inv_odd_mod_2w(c0_piv, w)
        neg_inv = (-inv_piv) & mask
        nz_back: List[Tuple[int, int]] = []
        for k in range(1, len(all_cols) - 1):
            rk = int(rel[k])
            if rk != 0:
                nz_back.append((all_cols[k], (rk * neg_inv) & mask))
        const_c = (int(rel[-1]) * neg_inv) & mask

        if enable_2adic_cano and nz_back:
            clean_back: List[Tuple[int, int]] = []
            for cn, cm in nz_back:
                cc = _denoise_coeff_2adic_on_probes(cm, ana.fp(cn), w)
                if cc != 0:
                    clean_back.append((cn, cc))
            if len(clean_back) <= MAX_HOWELL_BACK_TERMS:
                cand_clean = _build_linear_combo_nid(ptb, clean_back, const_c, w)
                consider(cand_clean, "nom4_howell_linrel")

        if len(nz_back) <= MAX_HOWELL_BACK_TERMS:
            cand_h = _build_linear_combo_nid(ptb, nz_back, const_c, w)
            consider(cand_h, "nom4_howell_linrel", already_fp_checked=True)

    # Source 5: N1d Rule-1 linearizer for Kinds (4) & (5)
    if obj_kind in ("4_linear_factor", "5_outer_linear_shell"):
        if obj_kind == "4_linear_factor" and not ana.props(obj_nid)[3]:
            obj_s = ptb.to_infix_node(obj_nid)
            if len(obj_s) <= MAX_LEAF_EXPR_CHARS:
                g_sub = parse_standalone(obj_s, w)
                sub_vn = sorted(g_sub.var_set)
                if 1 <= len(sub_vn) <= 8:
                    sub_dag = parsed_graph_to_expr_dag(g_sub, sub_vn)
                    lin_dag = nl._expand_subdag_rule1_linear(sub_dag, w=w, deadline=deadline)
                    if lin_dag is not None:
                        consider(ptb.import_expr_dag(lin_dag), "nom5_n1d_linearize", already_fp_checked=True)
        elif obj_kind == "5_outer_linear_shell":
            if 1 <= len(ops_pool) <= 8:
                tmp_vnames = [f"__j3b_sh{i}__" for i in range(len(ops_pool))]
                op_to_tv = {ops_pool[i]: ptb.var(tmp_vnames[i]) for i in range(len(ops_pool))}
                memo_sh: Dict[int, int] = {}
                for cur in ana.reachable_postorder(obj_nid):
                    if cur in op_to_tv and cur != obj_nid:
                        memo_sh[cur] = op_to_tv[cur]
                        continue
                    tup = ptb._node_tuples[cur]
                    cop = tup[0]
                    if cop in ("VAR", "CONST"):
                        memo_sh[cur] = cur
                    elif cop in ALLOWED_TREE_UNARY_OPS:
                        memo_sh[cur] = ptb.unary(cop, memo_sh[tup[1]])
                    elif cop == "SHL":
                        memo_sh[cur] = ptb.binary("SHL", memo_sh[tup[1]], tup[2])
                    else:
                        memo_sh[cur] = ptb.binary(cop, memo_sh[tup[1]], memo_sh[tup[2]])
                sh_abs_nid = memo_sh[obj_nid]
                sh_s = ptb.to_infix_node(sh_abs_nid)
                if len(sh_s) <= MAX_LEAF_EXPR_CHARS:
                    g_sh = parse_standalone(sh_s, w)
                    sh_vn = sorted(g_sh.var_set)
                    if 1 <= len(sh_vn) <= 8 and not ana.props(sh_abs_nid)[3]:
                        sh_dag = parsed_graph_to_expr_dag(g_sh, sh_vn)
                        lin_sh = nl._expand_subdag_rule1_linear(sh_dag, w=w, deadline=deadline)
                        if lin_sh is not None:
                            lin_sh_nid = ptb.import_expr_dag(lin_sh)
                            back_sigma = {tmp_vnames[i]: ops_pool[i] for i in range(len(ops_pool))}
                            inst_nid = ptb.subst_node(lin_sh_nid, back_sigma)
                            consider(inst_nid, "nom5_n1d_linearize", already_fp_checked=True)

    if len(matched) > MAX_PROVER_CANDS_PER_OBJECT:
        res_stats.bump_budget("prover_cands_32")
    ordered = sorted(matched.items(), key=lambda kv: (ana.dag_size(kv[0]), kv[1][1]))[:MAX_PROVER_CANDS_PER_OBJECT]
    return [(cnid, src_seq[0]) for cnid, src_seq in ordered], total_nominated


# ---------------------------------------------------------------------------
# Kind (3) Polynomial Sub-Sum Healing (with `MAX_ZONE_POLY_TERMS` & 2-adic Denoising!)
# ---------------------------------------------------------------------------
def _expand_zone_poly_ptb(
    ana: _PtbAnalyzer, zone_nid: int, deadline: float
) -> Tuple[ZonePoly, List[int], List[Tuple[Tuple[int, ...], int, int]]]:
    """Expand `zone_nid`'s polynomial zone over canonical unique leaves enforcing `MAX_ZONE_POLY_TERMS`."""
    ptb = ana.ptb
    w = ana.w
    mask = ana.mask
    _z_post, z_leaves = _extract_poly_zone(ana, zone_nid)
    unique_leaves = sorted(set(z_leaves), key=lambda nid: ptb.to_infix_node(nid))
    leaf_to_idx = {nid: idx for idx, nid in enumerate(unique_leaves)}

    pmemo: Dict[int, ZonePoly] = {}
    for lu in unique_leaves:
        pmemo[lu] = {(leaf_to_idx[lu],): 1}

    for cu in ana.reachable_postorder(zone_nid):
        if time.perf_counter() > deadline:
            raise ProverTimeout()
        if cu in pmemo:
            continue
        cz = ptb._const_z[cu]
        if cz is not None:
            vm = cz & mask
            pmemo[cu] = {} if vm == 0 else {(): vm}
            continue
        tup = ptb._node_tuples[cu]
        op = tup[0]
        if op not in ("ADD", "SUB", "MUL", "NEG", "NOT", "SHL"):
            continue
        if op == "SHL" and ana.props(tup[2])[1] is None:
            continue
        if tup[1] not in pmemo or (op in ("ADD", "SUB", "MUL") and tup[2] not in pmemo):
            continue
        if op == "NEG":
            pmemo[cu] = _zpoly_scale(pmemo[tup[1]], -1, mask)
        elif op == "NOT":
            pmemo[cu] = _zpoly_add(
                _zpoly_scale(pmemo[tup[1]], -1, mask), {(): mask}, mask, 1, term_cap=MAX_ZONE_POLY_TERMS
            )
        elif op == "ADD":
            pmemo[cu] = _zpoly_add(pmemo[tup[1]], pmemo[tup[2]], mask, 1, term_cap=MAX_ZONE_POLY_TERMS)
        elif op == "SUB":
            pmemo[cu] = _zpoly_add(pmemo[tup[1]], pmemo[tup[2]], mask, -1, term_cap=MAX_ZONE_POLY_TERMS)
        elif op == "MUL":
            pmemo[cu] = _zpoly_mul(
                pmemo[tup[1]], pmemo[tup[2]], mask, term_cap=MAX_ZONE_POLY_TERMS, deg_cap=MAX_N1E_POLY_DEG
            )
        elif op == "SHL":
            sv = ptb._const_z[tup[2]]
            if sv is None or sv < 0:
                continue
            pmemo[cu] = {} if sv >= w else _zpoly_scale(pmemo[tup[1]], 1 << sv, mask)

    zpoly = pmemo[zone_nid]
    term_list: List[Tuple[Tuple[int, ...], int, int]] = []
    for mon, coeff in sorted(zpoly.items(), key=lambda kv: (len(kv[0]), kv[0])):
        if not mon:
            continue
        prod = unique_leaves[mon[0]]
        for l_i in mon[1:]:
            prod = ptb.binary("MUL", prod, unique_leaves[l_i])
        sc = nl._signed_w(coeff, w)
        if sc == 1:
            tnid = prod
        elif sc == -1:
            tnid = ptb.unary("NEG", prod)
        else:
            tnid = ptb.binary("MUL", ptb.const(sc), prod)
        term_list.append((mon, coeff, tnid))
    return zpoly, unique_leaves, term_list


def _certify_zone_to_sum_of_terms(
    ana: _PtbAnalyzer,
    zone_nid: int,
    zpoly: ZonePoly,
    unique_leaves: Sequence[int],
    all_term_nids: Sequence[int],
    deadline: float,
) -> Tuple[int, Optional[int]]:
    ptb = ana.ptb
    w = ana.w
    if not all_term_nids:
        norm_nid = ptb.const(0)
    else:
        norm_nid = all_term_nids[0]
        for tn in all_term_nids[1:]:
            norm_nid = ptb.binary("ADD", norm_nid, tn)
    if norm_nid == zone_nid:
        return norm_nid, None

    n_lf = len(unique_leaves)
    loc_names = [ptb.fresh_var("__j3b_pl") for _ in range(n_lf)]
    leaf_to_loc = {unique_leaves[i]: ptb.var(loc_names[i]) for i in range(n_lf)}

    memo_l: Dict[int, int] = {}
    for cu in ana.reachable_postorder(zone_nid):
        if cu in leaf_to_loc:
            memo_l[cu] = leaf_to_loc[cu]
        elif ana.props(cu)[0]:
            memo_l[cu] = cu
        else:
            tup = ptb._node_tuples[cu]
            op = tup[0]
            if op in ALLOWED_TREE_UNARY_OPS and tup[1] in memo_l:
                memo_l[cu] = ptb.unary(op, memo_l[tup[1]])
            elif op == "SHL" and tup[1] in memo_l:
                memo_l[cu] = ptb.binary("SHL", memo_l[tup[1]], tup[2])
            elif op in ("ADD", "SUB", "MUL") and tup[1] in memo_l and tup[2] in memo_l:
                memo_l[cu] = ptb.binary(op, memo_l[tup[1]], memo_l[tup[2]])
    abs_l = memo_l[zone_nid]

    abs_terms: List[int] = []
    c0 = zpoly.get((), 0)
    if c0 != 0:
        abs_terms.append(ptb.const(nl._signed_w(c0, w)))
    for mon, coeff in sorted(zpoly.items(), key=lambda kv: (len(kv[0]), kv[0])):
        if not mon:
            continue
        prod = ptb.var(loc_names[mon[0]])
        for l_i in mon[1:]:
            prod = ptb.binary("MUL", prod, ptb.var(loc_names[l_i]))
        sc = nl._signed_w(coeff, w)
        if sc == 1:
            abs_terms.append(prod)
        elif sc == -1:
            abs_terms.append(ptb.unary("NEG", prod))
        else:
            abs_terms.append(ptb.binary("MUL", ptb.const(sc), prod))
    if not abs_terms:
        abs_r = ptb.const(0)
    else:
        abs_r = abs_terms[0]
        for at in abs_terms[1:]:
            abs_r = ptb.binary("ADD", abs_r, at)

    s_r2 = _emit_rule2_leaf_between_nids(ptb, abs_l, abs_r, w, deadline)
    sigma = {loc_names[i]: unique_leaves[i] for i in range(n_lf)}
    s_inst = None if s_r2 is None else ptb.add_subst(s_r2, sigma)
    if s_inst is not None:
        il, ir = ptb.step_pairs[s_inst]
        if il != zone_nid or ir != norm_nid:
            raise RuntimeError(f"Zone poly SUBST mismatch: ({il}, {ir}) != ({zone_nid}, {norm_nid})")
    return norm_nid, s_inst


def _try_heal_zone_poly_subsum(
    ana: _PtbAnalyzer,
    zone_nid: int,
    obj_kind: str,  # "3_poly_subsum" or "top_3_poly_subsum"
    other_side_mons: Sequence[int],
    deadline: float,
    cert_cache: Dict[Tuple[str, str], Tuple[str, Dict[str, Any]]],
    res_stats: N1fPipelineResult,
    enable_2adic_cano: bool = True,
) -> Optional[Tuple[int, int]]:
    """Object `(三)` on either an inner block (`3_poly_subsum`) or a top-level zone (`top_3_poly_subsum`)."""
    ptb = ana.ptb
    w = ana.w
    mask = ana.mask
    stat_map = res_stats.top_zone_object_stats if obj_kind.startswith("top_") else res_stats.block_object_stats

    try:
        zpoly, unique_leaves, nc_terms = _expand_zone_poly_ptb(ana, zone_nid, deadline)
    except _ZonePolyTermCapExceeded:
        res_stats.zone_poly_term_cap_hits += 1
        res_stats.bump_budget("zone_poly_terms_128")
        return None

    c0 = zpoly.get((), 0)
    all_term_nids: List[int] = []
    if c0 != 0:
        all_term_nids.append(ptb.const(nl._signed_w(c0, w)))
    c0_offset = len(all_term_nids)
    for _m, _c, tnid in nc_terms:
        all_term_nids.append(tnid)

    m_nc = len(nc_terms)
    if len(all_term_nids) < 2 or m_nc == 0 or m_nc > MAX_HOWELL_COLS - 4:
        return None

    ops_pool = _unpack_leaves_one_level(ana, unique_leaves)
    prod_pool: List[int] = []
    cap_p = min(len(ops_pool), 24)
    for i in range(cap_p):
        for j in range(i, cap_p):
            prod_pool.append(ptb.binary("MUL", ops_pool[i], ops_pool[j]))

    front_cols = [t[2] for t in nc_terms]
    front_set = set(front_cols)
    back_cols: List[int] = []
    seen_back = set(front_set)
    max_room = MAX_HOWELL_COLS - len(front_cols) - 1
    for cand_pool in (ops_pool, other_side_mons, prod_pool):
        for cn in cand_pool:
            if cn not in seen_back and not ana.props(cn)[0] and len(back_cols) < max_room:
                seen_back.add(cn)
                back_cols.append(cn)
    back_cols.sort(key=lambda u: (-ana.comp_key(u)[0], -ana.comp_key(u)[2], -ana.dag_size(u), u))
    one_nid = ptb.const(1)
    all_cols = front_cols + back_cols + [one_nid]
    rels = _howell_relations_for_columns(ana, all_cols, center_mod_kernel=enable_2adic_cano)
    if rels.shape[0] == 0:
        return None

    proposals: List[Tuple[Tuple[int, ...], int, int]] = []
    seen_proposals: Set[Tuple[Tuple[int, ...], int]] = set()

    def _add_proposal_from_norm_row(front_coeffs: List[Tuple[int, int]], back_coeffs: List[Tuple[int, int]], const_c: int) -> None:
        if not front_coeffs:
            return
        coeffs_set = {c for _, c in front_coeffs}
        if len(coeffs_set) != 1:
            return
        alpha = next(iter(coeffs_set))
        if (alpha & 1) != 1:
            return
        full_idxs = tuple(c0_offset + j for j, _ in front_coeffs)
        if len(full_idxs) >= len(all_term_nids):
            return
        inv_a = _inv_odd_mod_2w(alpha, w)
        neg_inv = (-inv_a) & mask
        rhs_back = [(cn, (cm * neg_inv) & mask) for cn, cm in back_coeffs if ((cm * neg_inv) & mask) != 0]
        if len(rhs_back) > MAX_HOWELL_BACK_TERMS:
            return
        rhs_const = (const_c * neg_inv) & mask
        repl_nid = _build_linear_combo_nid(ptb, rhs_back, rhs_const, w)
        sub_nid = all_term_nids[full_idxs[0]]
        for fi in full_idxs[1:]:
            sub_nid = ptb.binary("ADD", sub_nid, all_term_nids[fi])
        if ana.fp_bytes(repl_nid) != ana.fp_bytes(sub_nid):
            return
        if not (ana.comp_key(repl_nid) < ana.comp_key(sub_nid)):
            return
        pkey = (full_idxs, repl_nid)
        if pkey not in seen_proposals:
            seen_proposals.add(pkey)
            proposals.append((full_idxs, sub_nid, repl_nid))

    denoised_rows: List[Tuple[List[Tuple[int, int]], List[Tuple[int, int]], int]] = []
    zero_front_idxs: List[int] = []
    for r_idx in range(rels.shape[0]):
        rel = rels[r_idx]
        nz_front_raw = [(j, int(rel[j])) for j in range(m_nc) if int(rel[j]) != 0]
        if not nz_front_raw:
            continue
        raw_back = [(all_cols[k], int(rel[k])) for k in range(m_nc, len(all_cols) - 1) if int(rel[k]) != 0]
        raw_const = int(rel[-1])

        if enable_2adic_cano:
            # Normalize by the first odd front coefficient (if any), then strip 2-adic zero-kernel noise
            odd_fronts = [c for _, c in nz_front_raw if (c & 1) == 1]
            if odd_fronts:
                inv0 = _inv_odd_mod_2w(odd_fronts[0], w)
                clean_front: List[Tuple[int, int]] = []
                for j, cj in nz_front_raw:
                    cn_j = (cj * inv0) & mask
                    cc_j = _denoise_coeff_2adic_on_probes(cn_j, ana.fp(front_cols[j]), w)
                    if cc_j != 0:
                        clean_front.append((j, cc_j))
                clean_back: List[Tuple[int, int]] = []
                for b_nid, cb in raw_back:
                    cn_b = (cb * inv0) & mask
                    cc_b = _denoise_coeff_2adic_on_probes(cn_b, ana.fp(b_nid), w)
                    if cc_b != 0:
                        clean_back.append((b_nid, cc_b))
                clean_const = (raw_const * inv0) & mask
                _add_proposal_from_norm_row(clean_front, clean_back, clean_const)
                if (
                    (not clean_front and len(nz_front_raw) == 1 and not clean_back and clean_const == 0)
                    or (len(clean_front) == 1 and clean_front[0][1] == 1 and not clean_back and clean_const == 0)
                ):
                    zero_front_idxs.append(nz_front_raw[0][0])
                elif clean_front and all(c == 1 for _, c in clean_front):
                    denoised_rows.append((clean_front, clean_back, clean_const))

        _add_proposal_from_norm_row(nz_front_raw, raw_back, raw_const)

    if enable_2adic_cano and zero_front_idxs and denoised_rows:
        zf_sorted = sorted(set(zero_front_idxs))
        for cf, cb, cc in denoised_rows:
            cf_idxs = {j for j, _ in cf}
            extra_z = [zj for zj in zf_sorted if zj not in cf_idxs]
            for zj in extra_z[:4]:
                _add_proposal_from_norm_row(sorted(cf + [(zj, 1)]), cb, cc)
            if 2 <= len(extra_z) <= 4:
                _add_proposal_from_norm_row(sorted(cf + [(zj, 1) for zj in extra_z]), cb, cc)

    for full_idxs, sub_nid, repl_nid in proposals:
        stat_map[obj_kind]["objects_inspected"] += 1
        stat_map[obj_kind]["nominated"] += 1
        stat_map[obj_kind]["tested"] += 1
        res_stats.nomination_stats["nom4_howell_linrel"]["nominated"] += 1
        res_stats.nomination_stats["nom4_howell_linrel"]["tested"] += 1

        v, st, _rsn, cert_obj, cut_bundle, _tr, _pch = prove_step4_local_lemma(
            ana, sub_nid, repl_nid, w, deadline, emit_cert=True, cert_cache=cert_cache, res_stats=res_stats
        )
        if v == "PROVED_EQUAL" and cert_obj is not None and cut_bundle is not None and st is not None:
            s_full_nid, step_norm = _certify_zone_to_sum_of_terms(
                ana, zone_nid, zpoly, unique_leaves, all_term_nids, deadline
            )
            n_tot = len(all_term_nids)
            rest_idxs = [idx for idx in range(n_tot) if idx not in set(full_idxs)]
            p_rest_nid = all_term_nids[rest_idxs[0]]
            for ri in rest_idxs[1:]:
                p_rest_nid = ptb.binary("ADD", p_rest_nid, all_term_nids[ri])
            grouped_nid = ptb.binary("ADD", sub_nid, p_rest_nid)

            if s_full_nid == grouped_nid:
                step_rearr: Optional[int] = None
            else:
                v_rearr = [ptb.fresh_var("__j3b_ra") for _ in range(n_tot)]
                abs_full = ptb.var(v_rearr[0])
                for k in range(1, n_tot):
                    abs_full = ptb.binary("ADD", abs_full, ptb.var(v_rearr[k]))
                abs_pi = ptb.var(v_rearr[full_idxs[0]])
                for fi in full_idxs[1:]:
                    abs_pi = ptb.binary("ADD", abs_pi, ptb.var(v_rearr[fi]))
                abs_pr = ptb.var(v_rearr[rest_idxs[0]])
                for ri in rest_idxs[1:]:
                    abs_pr = ptb.binary("ADD", abs_pr, ptb.var(v_rearr[ri]))
                abs_grp = ptb.binary("ADD", abs_pi, abs_pr)
                s_ra_leaf = _emit_rule2_leaf_between_nids(ptb, abs_full, abs_grp, w, deadline)
                if s_ra_leaf is None:
                    raise ProofTreeEmitLimitError("rearrangement_leaf_missing")
                sigma_ra = {v_rearr[k]: all_term_nids[k] for k in range(n_tot)}
                step_rearr = ptb.add_subst(s_ra_leaf, sigma_ra)

            step_sub = _emit_step4_proof_step(ptb, sub_nid, repl_nid, cert_obj, cut_bundle)
            ctx_add = ptb.binary("ADD", ptb.var(ptb.hole_var), p_rest_nid)
            step_cong = ptb.add_cong(step_sub, ctx_add, ptb.hole_var)
            new_zone_nid = ptb.binary("ADD", repl_nid, p_rest_nid)
            step_total = ptb.add_trans(ptb.add_trans(step_norm, step_rearr), step_cong)

            if ptb._const_z[repl_nid] == 0:
                zv = ptb.fresh_var("__j3b_z")
                zv_nid = ptb.var(zv)
                s_zleaf = _emit_rule2_leaf_between_nids(
                    ptb, ptb.binary("ADD", ptb.const(0), zv_nid), zv_nid, w, deadline
                )
                if s_zleaf is not None:
                    s_zinst = ptb.add_subst(s_zleaf, {zv: p_rest_nid})
                    step_total = ptb.add_trans(step_total, s_zinst)
                    new_zone_nid = p_rest_nid

            if step_total is None:
                continue

            stat_map[obj_kind]["proved"] += 1
            res_stats.nomination_stats["nom4_howell_linrel"]["proved"] += 1
            pbs = res_stats.nomination_stats["nom4_howell_linrel"]["proved_by_stage"]
            pbs[st] = pbs.get(st, 0) + 1
            res_stats.lemma_records.append(
                {
                    "object_kind": obj_kind,
                    "obj_expr": ptb.to_infix_node(sub_nid),
                    "repl_expr": ptb.to_infix_node(repl_nid),
                    "nom_source": "nom4_howell_linrel",
                    "stage": st,
                }
            )
            return new_zone_nid, step_total

    return None


# ---------------------------------------------------------------------------
# Kind (5) Outer Linear Shells & Multi-Round Block + Top-Zone Healing
# ---------------------------------------------------------------------------
def _find_outer_linear_shells(ana: _PtbAnalyzer, roots: Sequence[int], block_set: Set[int]) -> List[int]:
    ptb = ana.ptb
    seen: Set[int] = set()
    topo: List[int] = []
    for r in roots:
        for u in ana.reachable_postorder(r):
            if u not in seen:
                seen.add(u)
                topo.append(u)

    def is_const_lin_arith(u: int) -> bool:
        if ana.props(u)[0] or ana.is_poly_zone_node(u):
            return False
        tup = ptb._node_tuples[u]
        op = tup[0]
        if op in ("ADD", "SUB", "NEG"):
            return True
        if op == "NOT":
            ct = ptb._node_tuples[tup[1]]
            return ct[0] in ("ADD", "SUB", "NEG", "MUL", "SHL")
        if op == "SHL":
            return ana.props(tup[2])[1] is not None
        if op == "MUL":
            return ana.props(tup[1])[0] or ana.props(tup[2])[0]
        return False

    lin_flag = {u: is_const_lin_arith(u) for u in topo}
    has_lin_parent: Set[int] = set()
    for u in topo:
        if not lin_flag[u]:
            continue
        tup = ptb._node_tuples[u]
        op = tup[0]
        if op in ALLOWED_TREE_UNARY_OPS:
            if lin_flag.get(tup[1], False):
                has_lin_parent.add(tup[1])
        elif op in ALLOWED_TREE_BINARY_OPS:
            if lin_flag.get(tup[1], False):
                has_lin_parent.add(tup[1])
            if op != "SHL" and lin_flag.get(tup[2], False):
                has_lin_parent.add(tup[2])

    shells: List[int] = []
    for u in topo:
        if not lin_flag[u] or u in has_lin_parent:
            continue
        vis_z: Set[int] = set()
        bw_leaves: List[int] = []
        stk = [u]
        while stk:
            cu = stk.pop()
            if cu in vis_z or ana.props(cu)[0]:
                continue
            vis_z.add(cu)
            if lin_flag.get(cu, False):
                ct = ptb._node_tuples[cu]
                stk.append(ct[1])
                if ct[0] in ("ADD", "SUB", "MUL"):
                    stk.append(ct[2])
            else:
                if ptb._node_tuples[cu][0] in ("AND", "OR", "XOR"):
                    bw_leaves.append(cu)
        if not bw_leaves:
            continue
        unpacked = _unpack_leaves_one_level(ana, bw_leaves)
        if any(op_u in block_set for op_u in unpacked):
            shells.append(u)
    return shells


def _heal_blocks_and_top_zones(
    ana: _PtbAnalyzer,
    nid1: int,
    step1: Optional[int],
    nid2: int,
    step2: Optional[int],
    var_names: Sequence[str],
    deadline: float,
    cert_cache: Dict[Tuple[str, str], Tuple[str, Dict[str, Any]]],
    res_stats: N1fPipelineResult,
    enable_2adic_cano: bool = True,
    forced_wrong_repl_fn: Optional[Callable[[_PtbAnalyzer, int, str], Optional[List[int]]]] = None,
    comm_ctx: Optional[CommCanonContext] = None,
) -> Tuple[int, Optional[int], int, Optional[int]]:
    """Multi-round certified healing: inner blocks + outer linear shells first, then top-level zones (§2)."""
    ptb = ana.ptb
    w = ana.w
    cur1, st1 = nid1, step1
    cur2, st2 = nid2, step2

    def _apply_repl(target_u: int, repl_u: int, p_st: int) -> None:
        nonlocal cur1, st1, cur2, st2
        cur1, st1 = _replace_node_globally(ana, cur1, st1, target_u, repl_u, p_st)
        cur2, st2 = _replace_node_globally(ana, cur2, st2, target_u, repl_u, p_st)
        if comm_ctx is not None:
            rem_c = deadline - time.perf_counter()
            if rem_c > 0.05:
                c_dl = time.perf_counter() + min(COMM_CANON_MAX_S, rem_c * COMM_CANON_MAX_FRAC + 0.05, rem_c)
                c_roots, c_steps, n_sw = canonicalize_ptb_roots(comm_ctx, [cur1, cur2], c_dl)
                if n_sw > 0:
                    cur1, cur2 = c_roots[0], c_roots[1]
                    if c_steps[0] is not None:
                        st1 = ptb.add_trans(st1, c_steps[0])
                    if c_steps[1] is not None:
                        st2 = ptb.add_trans(st2, c_steps[1])
                    res_stats.comm_canon_swaps = comm_ctx.total_swaps
                    res_stats.comm_canon_steps_added = comm_ctx.total_steps_added

    init_blocks = _find_blocks_in_roots(ana, (cur1, cur2))
    init_tops = _find_top_zones_in_roots(ana, (cur1, cur2))
    res_stats.n_blocks_initial = len(init_blocks)
    res_stats.n_top_zones_initial = len(init_tops)
    if not init_blocks and not init_tops:
        res_stats.n_blocks_after_heal = 0
        res_stats.n_top_zones_after_heal = 0
        return cur1, st1, cur2, st2

    unchanged_tried: Set[Tuple[int, str]] = set()
    n_replacements_done = 0

    def build_context_pools() -> Tuple[Dict[bytes, List[int]], List[int], List[int]]:
        fp_idx: Dict[bytes, List[int]] = {}
        lin_pool: List[int] = []
        mul_pool: List[int] = []
        seen_u: Set[int] = set()
        for r in (cur1, cur2):
            for u in ana.reachable_postorder(r):
                if u in seen_u:
                    continue
                seen_u.add(u)
                ic, _sv, _zm, ncm, _ar, _bw = ana.props(u)
                if ic:
                    continue
                fp_idx.setdefault(ana.fp_bytes(u), []).append(u)
                if not ncm:
                    lin_pool.append(u)
                elif ptb._node_tuples[u][0] == "MUL":
                    mul_pool.append(u)
        return fp_idx, lin_pool, mul_pool

    def try_object(
        obj_nid: int,
        obj_kind: str,
        fp_idx: Dict[bytes, List[int]],
        lin_pool: Sequence[int],
        mul_pool: Sequence[int],
    ) -> Optional[Tuple[int, int]]:
        if (obj_nid, obj_kind) in unchanged_tried:
            return None
        if time.perf_counter() > deadline:
            raise ProverTimeout()

        stat_map = res_stats.top_zone_object_stats if obj_kind.startswith("top_") else res_stats.block_object_stats
        stat_map[obj_kind]["objects_inspected"] += 1

        cands, n_nom = _nominate_for_single_object(
            ana,
            obj_nid,
            obj_kind,
            fp_idx,
            lin_pool,
            mul_pool,
            deadline,
            res_stats,
            enable_2adic_cano=enable_2adic_cano,
            forced_wrong_repl_fn=forced_wrong_repl_fn,
        )
        stat_map[obj_kind]["nominated"] += n_nom

        for cand_nid, nom_src in cands:
            if time.perf_counter() > deadline:
                raise ProverTimeout()
            stat_map[obj_kind]["tested"] += 1
            res_stats.nomination_stats[nom_src]["tested"] += 1

            is_whole_vs_whole = (obj_nid == cur1 and cand_nid == cur2) or (obj_nid == cur2 and cand_nid == cur1)
            t_lem0 = time.perf_counter()
            v, st, _rsn, cert_obj, cut_bundle, _tr, pch = prove_step4_local_lemma(
                ana, obj_nid, cand_nid, w, deadline, emit_cert=True, cert_cache=cert_cache, res_stats=res_stats
            )
            lem_ms = (time.perf_counter() - t_lem0) * 1000.0
            if is_whole_vs_whole:
                res_stats.whole_expr_stats["trials"] += 1
                res_stats.whole_expr_stats["total_ms"] = round(res_stats.whole_expr_stats["total_ms"] + lem_ms, 3)
                res_stats.whole_expr_stats["per_cut_cap_hits"] += pch

            if v == "PROVED_EQUAL" and cert_obj is not None and cut_bundle is not None and st is not None:
                if is_whole_vs_whole:
                    res_stats.whole_expr_stats["proved"] += 1
                p_step = _emit_step4_proof_step(ptb, obj_nid, cand_nid, cert_obj, cut_bundle)
                stat_map[obj_kind]["proved"] += 1
                res_stats.nomination_stats[nom_src]["proved"] += 1
                pbs = res_stats.nomination_stats[nom_src]["proved_by_stage"]
                pbs[st] = pbs.get(st, 0) + 1
                res_stats.lemma_records.append(
                    {
                        "object_kind": obj_kind,
                        "obj_expr": ptb.to_infix_node(obj_nid),
                        "repl_expr": ptb.to_infix_node(cand_nid),
                        "nom_source": nom_src,
                        "stage": st,
                        "is_whole_vs_whole": is_whole_vs_whole,
                        "ms": round(lem_ms, 3),
                    }
                )
                return cand_nid, p_step

        unchanged_tried.add((obj_nid, obj_kind))
        return None

    for outer_round in range(MAX_TOP_HEAL_ROUNDS):
        if time.perf_counter() > deadline:
            raise ProverTimeout()
        if n_replacements_done >= MAX_HEAL_REPLACEMENTS_PER_ROW:
            res_stats.bump_budget("heal_replacements_96")
            break

        # Phase 1 of round: Exhaustively heal inner blocks bottom-up + Kind (5) shells ("先换完里面的块")
        while n_replacements_done < MAX_HEAL_REPLACEMENTS_PER_ROW:
            if time.perf_counter() > deadline:
                raise ProverTimeout()
            blocks = _find_blocks_in_roots(ana, (cur1, cur2))
            if not blocks:
                break
            fp_idx, lin_pool, mul_pool = build_context_pools()
            made_block_change = False

            for b_nid in blocks:
                z_post, _z_leaves = _extract_poly_zone(ana, b_nid)

                # Kind (4): Maximal mul-free linear bitwise-arithmetic factors inside `z_post \ {b_nid}`
                lin_cand_set = {
                    u
                    for u in z_post
                    if u != b_nid and (not ana.props(u)[3]) and ana.props(u)[4] and ana.props(u)[5]
                }
                has_lin_zparent: Set[int] = set()
                for u in z_post:
                    if u in lin_cand_set:
                        tup = ptb._node_tuples[u]
                        if tup[0] in ALLOWED_TREE_UNARY_OPS and tup[1] in lin_cand_set:
                            has_lin_zparent.add(tup[1])
                        elif tup[0] in ALLOWED_TREE_BINARY_OPS:
                            if tup[1] in lin_cand_set:
                                has_lin_zparent.add(tup[1])
                            if tup[0] != "SHL" and tup[2] in lin_cand_set:
                                has_lin_zparent.add(tup[2])
                lin_factors = [u for u in z_post if u in lin_cand_set and u not in has_lin_zparent]

                for lf_u in lin_factors:
                    got = try_object(lf_u, "4_linear_factor", fp_idx, lin_pool, mul_pool)
                    if got is not None:
                        repl_u, p_st = got
                        cur1, st1 = _replace_node_globally(ana, cur1, st1, lf_u, repl_u, p_st)
                        cur2, st2 = _replace_node_globally(ana, cur2, st2, lf_u, repl_u, p_st)
                        n_replacements_done += 1
                        made_block_change = True
                        break
                if made_block_change:
                    break

                # Kind (2): Inner arithmetic subnodes of `z_post \ {b_nid}` containing non-const MUL
                for in_u in z_post:
                    if in_u == b_nid or not ana.props(in_u)[2]:
                        continue
                    got = try_object(in_u, "2_inner_mul_subnode", fp_idx, lin_pool, mul_pool)
                    if got is not None:
                        repl_u, p_st = got
                        _apply_repl(in_u, repl_u, p_st)
                        n_replacements_done += 1
                        made_block_change = True
                        break
                if made_block_change:
                    break

                # Kind (1): Block root `b_nid`
                got_root = try_object(b_nid, "1_block_root", fp_idx, lin_pool, mul_pool)
                if got_root is not None:
                    repl_b, p_st = got_root
                    _apply_repl(b_nid, repl_b, p_st)
                    n_replacements_done += 1
                    made_block_change = True
                    break

                # Kind (3): Polynomial sub-sum of `b_nid`
                if (b_nid, "3_poly_subsum") not in unchanged_tried:
                    got_sub = _try_heal_zone_poly_subsum(
                        ana,
                        b_nid,
                        "3_poly_subsum",
                        mul_pool,
                        deadline,
                        cert_cache,
                        res_stats,
                        enable_2adic_cano=enable_2adic_cano,
                    )
                    if got_sub is not None:
                        repl_b, p_st = got_sub
                        _apply_repl(b_nid, repl_b, p_st)
                        n_replacements_done += 1
                        made_block_change = True
                        break
                    unchanged_tried.add((b_nid, "3_poly_subsum"))

            if made_block_change:
                continue

            # Pass B: Kind (5) outer linear shells wrapping remaining blocks
            shells = _find_outer_linear_shells(ana, (cur1, cur2), set(blocks))
            for sh_u in shells:
                got_sh = try_object(sh_u, "5_outer_linear_shell", fp_idx, lin_pool, mul_pool)
                if got_sh is not None:
                    repl_sh, p_st = got_sh
                    _apply_repl(sh_u, repl_sh, p_st)
                    n_replacements_done += 1
                    made_block_change = True
                    break

            if not made_block_change:
                break

        if n_replacements_done >= MAX_HEAL_REPLACEMENTS_PER_ROW:
            res_stats.bump_budget("heal_replacements_96")
            break

        # If all MUL-inside-bitwise have already been eliminated and <= 8 vars, go straight to final stage!
        if not (ana.has_mul_in_bw(cur1) or ana.has_mul_in_bw(cur2)) and len(var_names) <= 8:
            break

        # Phase 2 of round: Top-level polynomial zones ("再处理顶层区；顶层区里先小后大")
        top_roots = _find_top_zones_in_roots(ana, (cur1, cur2))
        if not top_roots:
            break

        fp_idx, lin_pool, mul_pool = build_context_pools()
        made_top_change = False

        for tr_nid in top_roots:
            z_post, _z_leaves = _extract_poly_zone(ana, tr_nid)
            # Object (二) in top-level zone: every internal arithmetic subnode whose subgraph
            # (including inside bitwise leaves!) still contains non-constant MUL (`ana.props(u)[3]`),
            # ordered smallest-to-largest (`dag_size`, post-order index).
            inner_subs = [
                (ana.dag_size(u), idx, u)
                for idx, u in enumerate(z_post)
                if u != tr_nid and ana.is_poly_zone_operator(u) and ana.props(u)[3]
            ]
            inner_subs.sort()

            for _sz, _idx, in_u in inner_subs:
                got_in = try_object(in_u, "top_2_inner_mul_subnode", fp_idx, lin_pool, mul_pool)
                if got_in is not None:
                    repl_u, p_st = got_in
                    _apply_repl(in_u, repl_u, p_st)
                    n_replacements_done += 1
                    made_top_change = True
                    break
            if made_top_change:
                break

            # Object (一): Top-level zone root `tr_nid`
            got_tr = try_object(tr_nid, "top_1_root", fp_idx, lin_pool, mul_pool)
            if got_tr is not None:
                repl_tr, p_st = got_tr
                _apply_repl(tr_nid, repl_tr, p_st)
                n_replacements_done += 1
                made_top_change = True
                break

            # Object (三): Polynomial partial sum of top-level zone `tr_nid`
            if (tr_nid, "top_3_poly_subsum") not in unchanged_tried:
                got_tsub = _try_heal_zone_poly_subsum(
                    ana,
                    tr_nid,
                    "top_3_poly_subsum",
                    mul_pool,
                    deadline,
                    cert_cache,
                    res_stats,
                    enable_2adic_cano=enable_2adic_cano,
                )
                if got_tsub is not None:
                    repl_tr, p_st = got_tsub
                    _apply_repl(tr_nid, repl_tr, p_st)
                    n_replacements_done += 1
                    made_top_change = True
                    break
                unchanged_tried.add((tr_nid, "top_3_poly_subsum"))

        if not made_top_change:
            break
    else:
        res_stats.bump_budget("top_heal_rounds_8")

    res_stats.n_blocks_after_heal = len(_find_blocks_in_roots(ana, (cur1, cur2)))
    res_stats.n_top_zones_after_heal = len(_find_top_zones_in_roots(ana, (cur1, cur2)))
    return cur1, st1, cur2, st2


# ---------------------------------------------------------------------------
# Step 6 Helpers: Certified Polynomial Normalization & Monomial Abstraction
# ---------------------------------------------------------------------------
def _is_pure_poly_const_sub(dag: ExprDAG, u: int, mask_w: int) -> Optional[int]:
    c_flags = dag.is_const_flags()
    if not c_flags[u]:
        return None
    stk = [u]
    vis: Set[int] = set()
    while stk:
        cu = stk.pop()
        if cu in vis:
            continue
        vis.add(cu)
        cnd = dag.nodes[cu]
        if cnd.op == "CONST":
            continue
        if cnd.op in ("NEG", "NOT"):
            stk.append(cnd.lhs)
        elif cnd.op in ("ADD", "SUB", "MUL"):
            stk.append(cnd.lhs)
            stk.append(cnd.rhs)
        elif cnd.op == "SHL":
            r_sv = eval_const_z(dag, cnd.rhs)
            if r_sv is None or not (0 <= r_sv <= mask_w):
                return None
            stk.append(cnd.lhs)
            stk.append(cnd.rhs)
        else:
            return None
    sv = eval_const_z(dag, u)
    if sv is None or not (0 <= sv <= mask_w):
        return None
    return sv


def _compute_zone_mul_flags(dag: ExprDAG, mask_w: int) -> List[bool]:
    c_flags = dag.is_const_flags()
    flags = [False] * len(dag.nodes)
    for u in dag.reachable_nodes():
        if c_flags[u]:
            flags[u] = False
            continue
        nd = dag.nodes[u]
        op = nd.op
        if op == "MUL":
            is_nc = (not c_flags[nd.lhs]) and (not c_flags[nd.rhs])
            flags[u] = is_nc or flags[nd.lhs] or flags[nd.rhs]
        elif op in ("ADD", "SUB"):
            flags[u] = flags[nd.lhs] or flags[nd.rhs]
        elif op in ("NEG", "NOT"):
            flags[u] = flags[nd.lhs]
        elif op == "SHL":
            sv = _is_pure_poly_const_sub(dag, nd.rhs, mask_w)
            flags[u] = flags[nd.lhs] if sv is not None else False
        else:
            flags[u] = False
    return flags


def _is_poly_zone_op(dag: ExprDAG, u: int, has_mul_in_zone: List[bool], mask_w: int) -> bool:
    if not has_mul_in_zone[u]:
        return False
    nd = dag.nodes[u]
    op = nd.op
    if op in ("ADD", "SUB", "NEG", "MUL", "NOT"):
        return True
    if op == "SHL":
        return _is_pure_poly_const_sub(dag, nd.rhs, mask_w) is not None
    return False


def _normalize_dag_polynomials_certified(
    ptb: ProofTreeBuilder,
    dag: ExprDAG,
    w: int,
    deadline: float,
) -> Tuple[ExprDAG, int, int, Optional[int]]:
    """Single-pass certified bottom-up polynomial normalization of maximal `MUL`-containing zones."""
    mask = (1 << w) - 1
    reach = dag.reachable_nodes()
    z_mul = _compute_zone_mul_flags(dag, mask)
    is_zone = {u: _is_poly_zone_op(dag, u, z_mul, mask) for u in reach}
    zone_roots: Set[int] = set()
    if is_zone.get(dag.root, False):
        zone_roots.add(dag.root)
    for u in reach:
        nd = dag.nodes[u]
        if not is_zone[u]:
            if nd.op in UNARY_OPS and is_zone.get(nd.lhs, False):
                zone_roots.add(nd.lhs)
            elif nd.op in BINARY_OPS:
                if is_zone.get(nd.lhs, False):
                    zone_roots.add(nd.lhs)
                if nd.op != "SHL" and is_zone.get(nd.rhs, False):
                    zone_roots.add(nd.rhs)

    dst = ExprDAG(dag.var_names)
    orig_nid_map: Dict[int, int] = {}
    cur_dst_u: Dict[int, int] = {}
    cur_nid_map: Dict[int, int] = {}
    step_map: Dict[int, Optional[int]] = {}

    def normalize_zone_at(rebuilt_u: int, rebuilt_nid: int, child_lifted_step: Optional[int]) -> Tuple[int, int, Optional[int]]:
        if time.perf_counter() > deadline:
            raise ProverTimeout()
        zone_vis: Set[int] = set()
        leaves_set: Set[int] = set()
        stk = [rebuilt_u]
        while stk:
            cu = stk.pop()
            if cu in zone_vis or cu in leaves_set:
                continue
            cnd = dst.nodes[cu]
            cop = cnd.op
            if cop == "CONST":
                zone_vis.add(cu)
                continue
            if cop in ("ADD", "SUB", "MUL"):
                zone_vis.add(cu)
                stk.append(cnd.lhs)
                stk.append(cnd.rhs)
            elif cop in ("NEG", "NOT"):
                zone_vis.add(cu)
                stk.append(cnd.lhs)
            elif cop == "SHL":
                sv = _is_pure_poly_const_sub(dst, cnd.rhs, mask)
                if sv is not None:
                    zone_vis.add(cu)
                    stk.append(cnd.lhs)
                else:
                    leaves_set.add(cu)
            else:
                leaves_set.add(cu)

        leaf_nids = {lu: ptb.import_expr_dag(dst, root_u=lu) for lu in leaves_set}
        unique_leaf_nids = sorted(set(leaf_nids.values()), key=lambda nid: ptb.to_infix_node(nid))
        nid_to_lidx = {nid: idx for idx, nid in enumerate(unique_leaf_nids)}
        lidx_to_dst_u: Dict[int, int] = {}
        for lu, lnid in leaf_nids.items():
            lidx = nid_to_lidx[lnid]
            if lidx not in lidx_to_dst_u:
                lidx_to_dst_u[lidx] = lu

        pmemo: Dict[int, ZonePoly] = {}
        topo_zone = sorted(zone_vis | leaves_set)
        for cu in topo_zone:
            if time.perf_counter() > deadline:
                raise ProverTimeout()
            if cu in leaves_set:
                pmemo[cu] = {(nid_to_lidx[leaf_nids[cu]],): 1}
                continue
            cnd = dst.nodes[cu]
            cop = cnd.op
            if cop == "CONST":
                vm = cnd.val & mask
                pmemo[cu] = {} if vm == 0 else {(): vm}
            elif cop == "NEG":
                pmemo[cu] = _zpoly_scale(pmemo[cnd.lhs], -1, mask)
            elif cop == "NOT":
                pmemo[cu] = _zpoly_add(_zpoly_scale(pmemo[cnd.lhs], -1, mask), {(): mask}, mask, 1)
            elif cop == "ADD":
                pmemo[cu] = _zpoly_add(pmemo[cnd.lhs], pmemo[cnd.rhs], mask, 1)
            elif cop == "SUB":
                pmemo[cu] = _zpoly_add(pmemo[cnd.lhs], pmemo[cnd.rhs], mask, -1)
            elif cop == "MUL":
                pmemo[cu] = _zpoly_mul(pmemo[cnd.lhs], pmemo[cnd.rhs], mask)
            elif cop == "SHL":
                sv = eval_const_z(dst, cnd.rhs)
                if sv is None or sv < 0:
                    raise _N1fResourceError("invalid_shl_in_norm")
                pmemo[cu] = {} if sv >= w else _zpoly_scale(pmemo[cnd.lhs], 1 << sv, mask)
            else:
                raise RuntimeError(f"Unexpected zone op {cop}")

        zpoly = pmemo[rebuilt_u]

        def build_poly_in_dag(target_dag: ExprDAG, leaf_nodes_seq: Sequence[int]) -> int:
            terms_u: List[int] = []
            c0 = zpoly.get((), 0)
            if c0 != 0:
                terms_u.append(target_dag.const(nl._signed_w(c0, w)))
            for mon, coeff in sorted(zpoly.items(), key=lambda kv: (len(kv[0]), kv[0])):
                if not mon:
                    continue
                prod = leaf_nodes_seq[mon[0]]
                for l_i in mon[1:]:
                    prod = target_dag.binary("MUL", prod, leaf_nodes_seq[l_i])
                sc = nl._signed_w(coeff, w)
                if sc == 1:
                    terms_u.append(prod)
                elif sc == -1:
                    terms_u.append(target_dag.unary("NEG", prod))
                else:
                    terms_u.append(target_dag.binary("MUL", target_dag.const(sc), prod))
            if not terms_u:
                return target_dag.const(0)
            acc = terms_u[0]
            for tu in terms_u[1:]:
                acc = target_dag.binary("ADD", acc, tu)
            return acc

        norm_dst_u = build_poly_in_dag(dst, [lidx_to_dst_u[i] for i in range(len(unique_leaf_nids))])
        norm_nid = ptb.import_expr_dag(dst, root_u=norm_dst_u)
        if norm_nid == rebuilt_nid:
            return norm_dst_u, norm_nid, child_lifted_step

        n_lf = len(unique_leaf_nids)
        loc_names = [ptb.fresh_var("__j3_pl") for _ in range(n_lf)]
        abs_dag_l = ExprDAG(loc_names)
        loc_vars_l = [abs_dag_l.var(i) for i in range(n_lf)]
        z_map_l: Dict[int, int] = {}

        def copy_const_sub(src_cu: int) -> int:
            if src_cu in z_map_l:
                return z_map_l[src_cu]
            snd = dst.nodes[src_cu]
            if snd.op == "CONST":
                r_id = abs_dag_l.const(snd.val)
            elif snd.op in UNARY_OPS:
                r_id = abs_dag_l.unary(snd.op, copy_const_sub(snd.lhs))
            else:
                r_id = abs_dag_l.binary(snd.op, copy_const_sub(snd.lhs), copy_const_sub(snd.rhs))
            z_map_l[src_cu] = r_id
            return r_id

        for cu in topo_zone:
            if cu in leaves_set:
                z_map_l[cu] = loc_vars_l[nid_to_lidx[leaf_nids[cu]]]
            else:
                cnd = dst.nodes[cu]
                if cnd.op == "CONST":
                    z_map_l[cu] = abs_dag_l.const(cnd.val)
                elif cnd.op in UNARY_OPS:
                    z_map_l[cu] = abs_dag_l.unary(cnd.op, z_map_l[cnd.lhs])
                elif cnd.op == "SHL":
                    z_map_l[cu] = abs_dag_l.binary("SHL", z_map_l[cnd.lhs], copy_const_sub(cnd.rhs))
                else:
                    z_map_l[cu] = abs_dag_l.binary(cnd.op, z_map_l[cnd.lhs], z_map_l[cnd.rhs])
        abs_dag_l.root = z_map_l[rebuilt_u]

        abs_dag_r = ExprDAG(loc_names)
        loc_vars_r = [abs_dag_r.var(i) for i in range(n_lf)]
        abs_dag_r.root = build_poly_in_dag(abs_dag_r, loc_vars_r)

        abs_l_nid = ptb.import_expr_dag(abs_dag_l)
        abs_r_nid = ptb.import_expr_dag(abs_dag_r)
        le_s = ptb.to_infix_node(abs_l_nid)
        re_s = ptb.to_infix_node(abs_r_nid)
        if len(le_s) > MAX_LEAF_EXPR_CHARS or len(re_s) > MAX_LEAF_EXPR_CHARS:
            raise ProofTreeEmitLimitError("leaf_expr_len_limit")

        gl_r2 = parse_standalone(le_s, w)
        gr_r2 = parse_standalone(re_s, w)
        vn_r2 = sorted(gl_r2.var_set | gr_r2.var_set)
        r2_res = prove_rule2_certified(
            parsed_graph_to_expr_dag(gl_r2, vn_r2),
            parsed_graph_to_expr_dag(gr_r2, vn_r2),
            w=w,
            timeout_s=max(0.05, deadline - time.perf_counter()),
            emit_cert=True,
        )
        if r2_res.verdict != "PROVED_EQUAL" or r2_res.cert_obj is None:
            raise ProofTreeEmitLimitError(f"rule2_zone_expand_failed:{r2_res.reason}")

        s_leaf = ptb.add_leaf(abs_l_nid, abs_r_nid, r2_res.cert_obj, lhs_expr=le_s, rhs_expr=re_s)
        sigma = {loc_names[i]: unique_leaf_nids[i] for i in range(n_lf)}
        s_inst = ptb.add_subst(s_leaf, sigma)
        return norm_dst_u, norm_nid, ptb.add_trans(child_lifted_step, s_inst)

    for u in reach:
        if time.perf_counter() > deadline:
            raise ProverTimeout()
        nd = dag.nodes[u]
        op = nd.op
        orig_u_nid = ptb.import_expr_dag(dag, root_u=u)
        orig_nid_map[u] = orig_u_nid

        if op == "VAR":
            du = dst.var(nd.lhs)
            cur_dst_u[u] = du
            cur_nid_map[u] = orig_u_nid
            step_map[u] = None
        elif op == "CONST":
            du = dst.const(nd.val)
            cur_dst_u[u] = du
            cur_nid_map[u] = orig_u_nid
            step_map[u] = None
        elif op in UNARY_OPS:
            ch = nd.lhs
            du = dst.unary(op, cur_dst_u[ch])
            cnid, cst = ptb.lift_unary(op, orig_nid_map[ch], cur_nid_map[ch], step_map[ch])
            cur_dst_u[u] = du
            cur_nid_map[u] = cnid
            step_map[u] = cst
        else:
            lu, ru = nd.lhs, nd.rhs
            du = dst.binary(op, cur_dst_u[lu], cur_dst_u[ru])
            cnid, cst = ptb.lift_binary(
                op,
                orig_nid_map[lu],
                cur_nid_map[lu],
                step_map[lu],
                orig_nid_map[ru],
                cur_nid_map[ru],
                step_map[ru],
            )
            cur_dst_u[u] = du
            cur_nid_map[u] = cnid
            step_map[u] = cst

        if u in zone_roots:
            ndu, nnid, nst = normalize_zone_at(cur_dst_u[u], cur_nid_map[u], step_map[u])
            cur_dst_u[u] = ndu
            cur_nid_map[u] = nnid
            step_map[u] = nst

    dst.root = cur_dst_u[dag.root]
    return dst, orig_nid_map[dag.root], cur_nid_map[dag.root], step_map[dag.root]


def _collect_unit_monomials(dag: ExprDAG, ptb: ProofTreeBuilder) -> Tuple[Set[int], Set[int]]:
    c_flags = dag.is_const_flags()
    reach = dag.reachable_nodes()
    is_unit_mul = {
        u: bool(dag.nodes[u].op == "MUL" and (not c_flags[dag.nodes[u].lhs]) and (not c_flags[dag.nodes[u].rhs]))
        for u in reach
    }
    under_bw_nids: Set[int] = set()
    all_nids: Set[int] = set()
    vis: Set[Tuple[int, bool, bool]] = set()
    stk: List[Tuple[int, bool, bool]] = [(dag.root, False, False)]
    while stk:
        u, ubw, p_um = stk.pop()
        if (u, ubw, p_um) in vis:
            continue
        vis.add((u, ubw, p_um))
        um = is_unit_mul[u]
        if um and not p_um:
            mnid = ptb.import_expr_dag(dag, root_u=u)
            all_nids.add(mnid)
            if ubw:
                under_bw_nids.add(mnid)
        nd = dag.nodes[u]
        if nd.op in UNARY_OPS:
            stk.append((nd.lhs, ubw, False))
        elif nd.op in BINARY_OPS:
            nxt_ubw = True if nd.op in ("AND", "OR", "XOR") else ubw
            stk.append((nd.lhs, nxt_ubw, um))
            if nd.op != "SHL":
                stk.append((nd.rhs, nxt_ubw, um))
    return under_bw_nids, all_nids


def _rewrite_and_abstract_dag_certified(
    ptb: ProofTreeBuilder,
    dag: ExprDAG,
    rep_map: Dict[int, Tuple[int, Optional[int]]],
    rep_to_zvar: Dict[int, str],
    z_names: Sequence[str],
) -> Tuple[ExprDAG, int, int, Optional[int]]:
    abs_vars = list(dag.var_names) + list(z_names)
    abs_dag = ExprDAG(abs_vars)
    c_flags = dag.is_const_flags()
    reach = dag.reachable_nodes()
    is_unit_mul = {
        u: bool(dag.nodes[u].op == "MUL" and (not c_flags[dag.nodes[u].lhs]) and (not c_flags[dag.nodes[u].rhs]))
        for u in reach
    }

    orig_nid_at: Dict[int, int] = {}
    inner_nid_at: Dict[int, int] = {}
    inner_step_at: Dict[int, Optional[int]] = {}
    inner_abs_u_at: Dict[int, int] = {}
    outer_nid_at: Dict[int, int] = {}
    outer_step_at: Dict[int, Optional[int]] = {}
    outer_abs_u_at: Dict[int, int] = {}

    for u in reach:
        nd = dag.nodes[u]
        op = nd.op
        orig_u_nid = ptb.import_expr_dag(dag, root_u=u)
        orig_nid_at[u] = orig_u_nid

        if op == "VAR":
            in_nid = orig_u_nid
            in_step: Optional[int] = None
            in_au = abs_dag.var(dag.var_names[nd.lhs])
        elif op == "CONST":
            in_nid = orig_u_nid
            in_step = None
            in_au = abs_dag.const(nd.val)
        elif op in UNARY_OPS:
            ch = nd.lhs
            in_nid, in_step = ptb.lift_unary(op, orig_nid_at[ch], outer_nid_at[ch], outer_step_at[ch])
            in_au = abs_dag.unary(op, outer_abs_u_at[ch])
        elif is_unit_mul[u]:
            lu, ru = nd.lhs, nd.rhs
            l_nid = inner_nid_at[lu] if is_unit_mul[lu] else outer_nid_at[lu]
            l_st = inner_step_at[lu] if is_unit_mul[lu] else outer_step_at[lu]
            l_au = inner_abs_u_at[lu] if is_unit_mul[lu] else outer_abs_u_at[lu]
            r_nid = inner_nid_at[ru] if is_unit_mul[ru] else outer_nid_at[ru]
            r_st = inner_step_at[ru] if is_unit_mul[ru] else outer_step_at[ru]
            r_au = inner_abs_u_at[ru] if is_unit_mul[ru] else outer_abs_u_at[ru]
            in_nid, in_step = ptb.lift_binary("MUL", orig_nid_at[lu], l_nid, l_st, orig_nid_at[ru], r_nid, r_st)
            in_au = abs_dag.binary("MUL", l_au, r_au)
        else:
            lu, ru = nd.lhs, nd.rhs
            in_nid, in_step = ptb.lift_binary(
                op,
                orig_nid_at[lu],
                outer_nid_at[lu],
                outer_step_at[lu],
                orig_nid_at[ru],
                outer_nid_at[ru],
                outer_step_at[ru],
            )
            in_au = abs_dag.binary(op, outer_abs_u_at[lu], outer_abs_u_at[ru])

        inner_nid_at[u] = in_nid
        inner_step_at[u] = in_step
        inner_abs_u_at[u] = in_au

        out_nid = in_nid
        out_step = in_step
        out_au = in_au
        if is_unit_mul[u]:
            if out_nid in rep_map:
                rep_nid, merge_step = rep_map[out_nid]
                if rep_nid != out_nid:
                    out_step = ptb.add_trans(out_step, merge_step)
                out_nid = rep_nid
            if out_nid in rep_to_zvar:
                out_au = abs_dag.var(rep_to_zvar[out_nid])

        outer_nid_at[u] = out_nid
        outer_step_at[u] = out_step
        outer_abs_u_at[u] = out_au

    abs_dag.root = outer_abs_u_at[dag.root]
    return abs_dag, orig_nid_at[dag.root], outer_nid_at[dag.root], outer_step_at[dag.root]


# ---------------------------------------------------------------------------
# Unified Single-Pass Entry Point: `prove_n1d_and_n1f_single_pass`
# ---------------------------------------------------------------------------
def prove_n1d_and_n1f_single_pass(
    obf: str,
    out_expr: str,
    w: int = 64,
    timeout_s: float = 10.0,
    reserve_for_a4x: bool = True,
    skip_entry_probes: bool = False,
    enable_2adic_cano: bool = True,
    allow_no_block_prove: bool = True,
    skip_direct_post_n1d_shortcut: bool = False,
    forced_wrong_repl_fn: Optional[Callable[[_PtbAnalyzer, int, str], Optional[List[int]]]] = None,
) -> N1fPipelineResult:
    """Single-pass certified `N1d + N1f` prover and `EQUATIONAL_PROOF_TREE` emitter."""
    t0 = time.perf_counter()
    reserve_s = min(A4X_RESERVE_S, timeout_s * A4X_RESERVE_MAX_FRAC) if (reserve_for_a4x and w == 64) else 0.0
    deadline = t0 + max(0.05, timeout_s - reserve_s)
    res = N1fPipelineResult(verdict="UNKNOWN", stage="NONE", outcome="OTHER", reason=None, tree_obj=None)

    try:
        g1 = parse_standalone(obf, w)
        g2 = parse_standalone(out_expr, w)
        for g_chk in (g1, g2):
            for u in g_chk.reachable():
                op = g_chk.nodes[u].op
                if op not in ("VAR", "CONST") and op not in ALLOWED_TREE_UNARY_OPS and op not in ALLOWED_TREE_BINARY_OPS:
                    res.reason = f"outside_certificate_language:unsupported_op:{op}"
                    res.elapsed_ms = (time.perf_counter() - t0) * 1000.0
                    return res
    except (StandaloneParseError, VerifierLimitError) as exc:
        res.reason = f"outside_certificate_language:{exc}"
        res.elapsed_ms = (time.perf_counter() - t0) * 1000.0
        return res

    vnames = sorted(g1.var_set | g2.var_set)
    d1_orig = parsed_graph_to_expr_dag(g1, vnames)
    d2_orig = parsed_graph_to_expr_dag(g2, vnames)
    d1_orig, d2_orig, names = align_var_names(d1_orig, d2_orig)

    if has_negative_const_shift(d1_orig) or has_negative_const_shift(d2_orig):
        res.reason = "negative_shift"
        res.elapsed_ms = (time.perf_counter() - t0) * 1000.0
        return res

    # Entry counterexample probe on the untouched ORIGINAL pair (can be disabled via skip_entry_probes=True)
    if not skip_entry_probes and 1 <= w <= 64:
        cex_orig = find_counterexample_probes(d1_orig, d2_orig, names, w=w, max_probes=10_000, seed=N1F_SEED)
        if cex_orig is not None:
            cex_ok = confirm_counterexample(d1_orig, d2_orig, names, cex_orig, w)
            if cex_ok is not None:
                res.verdict = "REFUTED"
                res.stage = "PROBES"
                res.outcome = "REFUTED"
                res.reason = "refuted_by_probes"
                res.counterexample = cex_ok
                res.elapsed_ms = (time.perf_counter() - t0) * 1000.0
                return res

    def _run_attempt(use_comm_canon: bool) -> Tuple[N1fPipelineResult, Optional[str]]:
        """Run one `N1d + N1f` attempt; returns `(result, abort_for_fallback_reason_or_None)`."""
        att_res = N1fPipelineResult(
            verdict="UNKNOWN",
            stage="NONE",
            outcome="OTHER",
            reason=None,
            tree_obj=None,
            comm_canon_used=use_comm_canon,
        )
        try:
            ptb = ProofTreeBuilder(w, forbidden_vars=set(names))
            obf_root = ptb.import_parsed_graph(g1)
            out_root = ptb.import_parsed_graph(g2)

            if obf_root == out_root:
                rstep = ptb.add_refl(obf_root)
                att_res.verdict = "PROVED_EQUAL"
                att_res.stage = "REFL"
                att_res.outcome = "N1F_CERT"
                att_res.proved_stage = "REFL"
                att_res.last_tried_stage = "REFL"
                att_res.tree_obj = ptb.export_tree(rstep)
                att_res.elapsed_ms = (time.perf_counter() - t0) * 1000.0
                return att_res, None

            def _finish_chain(
                lhs_nid: int,
                step_l: Optional[int],
                rhs_nid: int,
                step_r: Optional[int],
                mid_step: Optional[int],
                out_stage: str,
                leaf_stage: str,
                outcome_tag: str,
            ) -> N1fPipelineResult:
                chain = ptb.add_trans(step_l, mid_step)
                if step_r is not None:
                    chain = ptb.add_trans(chain, ptb.add_symm(step_r))
                if chain is None:
                    chain = ptb.add_refl(obf_root)
                att_res.verdict = "PROVED_EQUAL"
                att_res.stage = out_stage
                att_res.outcome = outcome_tag
                att_res.proved_stage = leaf_stage
                att_res.last_tried_stage = leaf_stage
                att_res.reason = None
                att_res.tree_obj = ptb.export_tree(chain)
                att_res.elapsed_ms = (time.perf_counter() - t0) * 1000.0
                return att_res

            comm_ctx: Optional[CommCanonContext] = CommCanonContext(ptb) if use_comm_canon else None
            entry_n1_nid = obf_root
            entry_n2_nid = out_root
            step_pre_1: Optional[int] = None
            step_pre_2: Optional[int] = None
            d1_for_n1d = d1_orig
            d2_for_n1d = d2_orig

            if comm_ctx is not None:
                rem_c0 = deadline - time.perf_counter()
                if rem_c0 <= 0.05:
                    raise CommCanonLimitError("comm_canon_timeout")
                c0_dl = time.perf_counter() + min(COMM_CANON_MAX_S, max(0.15, rem_c0 * COMM_CANON_MAX_FRAC), rem_c0)
                [entry_n1_nid, entry_n2_nid], [step_pre_1, step_pre_2], n_sw0 = canonicalize_ptb_roots(
                    comm_ctx, [obf_root, out_root], c0_dl, step_cap=MAX_COMM_CANON_STEPS
                )
                att_res.comm_canon_swaps = comm_ctx.total_swaps
                att_res.comm_canon_steps_added = comm_ctx.total_steps_added
                if entry_n1_nid == entry_n2_nid and not skip_direct_post_n1d_shortcut:
                    return (
                        _finish_chain(
                            entry_n1_nid, step_pre_1, entry_n2_nid, step_pre_2, None, "N1D_REFL", "REFL", "N1D_DIRECT"
                        ),
                        None,
                    )
                if n_sw0 > 0:
                    d1_for_n1d = ptb_nid_to_expr_dag(ptb, entry_n1_nid, names)
                    d2_for_n1d = ptb_nid_to_expr_dag(ptb, entry_n2_nid, names)

            # 1. Single-pass certified Stage 5 (`N1d`)
            n1d_b1 = min(N1D_SIDE_MAX_S, max(0.2, (deadline - time.perf_counter()) * N1D_SIDE_FRAC))
            d1_n1d, orig1, n1d1_nid, s_n1d_1, rep1, hit_b1 = simplify_dag_n1d_certified(
                ptb, d1_for_n1d, w, min(deadline, time.perf_counter() + n1d_b1), set(names)
            )
            if hit_b1:
                att_res.bump_budget("n1d_side_3.5s")
            if time.perf_counter() > deadline:
                raise ProverTimeout()

            n1d_b2 = min(N1D_SIDE_MAX_S, max(0.2, (deadline - time.perf_counter()) * N1D_SIDE_FRAC))
            d2_n1d, orig2, n1d2_nid, s_n1d_2, rep2, hit_b2 = simplify_dag_n1d_certified(
                ptb, d2_for_n1d, w, min(deadline, time.perf_counter() + n1d_b2), set(names)
            )
            if hit_b2:
                att_res.bump_budget("n1d_side_3.5s")
            if time.perf_counter() > deadline:
                raise ProverTimeout()

            if orig1 != entry_n1_nid or orig2 != entry_n2_nid:
                raise RuntimeError("N1d root node mismatch")
            step_n1d_1 = ptb.add_trans(step_pre_1, s_n1d_1)
            step_n1d_2 = ptb.add_trans(step_pre_2, s_n1d_2)
            att_res.n1d_replacements = rep1 + rep2

            if comm_ctx is not None and (rep1 + rep2) > 0:
                rem_c1 = deadline - time.perf_counter()
                if rem_c1 > 0.05:
                    c1_dl = time.perf_counter() + min(COMM_CANON_MAX_S, max(0.1, rem_c1 * COMM_CANON_MAX_FRAC), rem_c1)
                    [n1d1_nid, n1d2_nid], [sc_n1, sc_n2], n_sw1 = canonicalize_ptb_roots(
                        comm_ctx, [n1d1_nid, n1d2_nid], c1_dl, step_cap=MAX_COMM_CANON_STEPS
                    )
                    if n_sw1 > 0:
                        step_n1d_1 = ptb.add_trans(step_n1d_1, sc_n1)
                        step_n1d_2 = ptb.add_trans(step_n1d_2, sc_n2)
                        d1_n1d = ptb_nid_to_expr_dag(ptb, n1d1_nid, names)
                        d2_n1d = ptb_nid_to_expr_dag(ptb, n1d2_nid, names)
                        att_res.comm_canon_swaps = comm_ctx.total_swaps
                        att_res.comm_canon_steps_added = comm_ctx.total_steps_added

            # 2. Check if Stage 5 (`N1d`) alone already cleared all MUL-under-bitwise and proves directly!
            d1_n1d, d2_n1d, _ = align_var_names(d1_n1d, d2_n1d)
            _, ib1_n1d, _ = analyze_mul_structure(d1_n1d)
            _, ib2_n1d, _ = analyze_mul_structure(d2_n1d)

            if not skip_direct_post_n1d_shortcut:
                if n1d1_nid == n1d2_nid:
                    return (
                        _finish_chain(
                            n1d1_nid, step_n1d_1, n1d2_nid, step_n1d_2, None, "N1D_REFL", "REFL", "N1D_DIRECT"
                        ),
                        None,
                    )
                if not (ib1_n1d or ib2_n1d):
                    le_n1d = ptb.to_infix_node(n1d1_nid)
                    re_n1d = ptb.to_infix_node(n1d2_nid)
                    if len(le_n1d) <= MAX_LEAF_EXPR_CHARS and len(re_n1d) <= MAX_LEAF_EXPR_CHARS:
                        gn1 = parse_standalone(le_n1d, w)
                        gn2 = parse_standalone(re_n1d, w)
                        vn_n = sorted(gn1.var_set | gn2.var_set)
                        cpr_n1d = _prove_certified_pair(
                            parsed_graph_to_expr_dag(gn1, vn_n),
                            parsed_graph_to_expr_dag(gn2, vn_n),
                            w,
                            deadline,
                            emit_cert=True,
                            allow_refute=False,
                        )
                        att_res.last_tried_stage = cpr_n1d.last_tried_stage
                        if (
                            cpr_n1d.verdict == "PROVED_EQUAL"
                            and cpr_n1d.cert_obj is not None
                            and cpr_n1d.proved_stage is not None
                        ):
                            mid_s = ptb.add_leaf(n1d1_nid, n1d2_nid, cpr_n1d.cert_obj, lhs_expr=le_n1d, rhs_expr=re_n1d)
                            return (
                                _finish_chain(
                                    n1d1_nid,
                                    step_n1d_1,
                                    n1d2_nid,
                                    step_n1d_2,
                                    mid_s,
                                    f"N1D_{cpr_n1d.proved_stage}",
                                    cpr_n1d.proved_stage,
                                    "N1D_DIRECT",
                                ),
                                None,
                            )

            # 3. Single-pass certified `N1f` block + top-level zone healing
            ana = _PtbAnalyzer(ptb, names, w, seed=N1F_SEED)
            healed1_nid, step_h1, healed2_nid, step_h2 = _heal_blocks_and_top_zones(
                ana,
                n1d1_nid,
                step_n1d_1,
                n1d2_nid,
                step_n1d_2,
                names,
                deadline,
                {},
                att_res,
                enable_2adic_cano=enable_2adic_cano,
                forced_wrong_repl_fn=forced_wrong_repl_fn,
                comm_ctx=comm_ctx,
            )
            att_res.healed_obf_str = ptb.to_infix_node(healed1_nid)
            att_res.healed_out_str = ptb.to_infix_node(healed2_nid)

            if att_res.n_blocks_initial == 0 and att_res.n_top_zones_initial == 0 and not allow_no_block_prove:
                att_res.outcome = "NO_BLOCK"
                att_res.reason = "no_block_or_top_zone_found"
                att_res.elapsed_ms = (time.perf_counter() - t0) * 1000.0
                return att_res, None

            if healed1_nid == healed2_nid:
                return (
                    _finish_chain(healed1_nid, step_h1, healed2_nid, step_h2, None, "N1F_CERT", "REFL", "N1F_CERT"),
                    None,
                )

            g_h1 = parse_standalone(att_res.healed_obf_str, w)
            g_h2 = parse_standalone(att_res.healed_out_str, w)
            d1_healed = parsed_graph_to_expr_dag(g_h1, names)
            d2_healed = parsed_graph_to_expr_dag(g_h2, names)
            d1_healed, d2_healed, _ = align_var_names(d1_healed, d2_healed)

            _, ib1_h, _ = analyze_mul_structure(d1_healed)
            _, ib2_h, _ = analyze_mul_structure(d2_healed)

            if not (ib1_h or ib2_h):
                att_res.abs_obf_str = att_res.healed_obf_str
                att_res.abs_out_str = att_res.healed_out_str
                if len(att_res.healed_obf_str) > MAX_LEAF_EXPR_CHARS or len(att_res.healed_out_str) > MAX_LEAF_EXPR_CHARS:
                    raise ProofTreeEmitLimitError("leaf_expr_len_limit")
                vn_h = sorted(g_h1.var_set | g_h2.var_set)
                cpr_h = _prove_certified_pair(
                    parsed_graph_to_expr_dag(g_h1, vn_h),
                    parsed_graph_to_expr_dag(g_h2, vn_h),
                    w,
                    deadline,
                    emit_cert=True,
                    allow_refute=False,
                )
                att_res.last_tried_stage = cpr_h.last_tried_stage
                if cpr_h.verdict == "PROVED_EQUAL" and cpr_h.cert_obj is not None and cpr_h.proved_stage is not None:
                    mid_h = ptb.add_leaf(
                        healed1_nid,
                        healed2_nid,
                        cpr_h.cert_obj,
                        lhs_expr=att_res.healed_obf_str,
                        rhs_expr=att_res.healed_out_str,
                    )
                    st_out = "N1F_N1" if cpr_h.proved_stage == "N1" else "N1F_CERT"
                    return (
                        _finish_chain(
                            healed1_nid, step_h1, healed2_nid, step_h2, mid_h, st_out, cpr_h.proved_stage, st_out
                        ),
                        None,
                    )
                if cpr_h.reason in RESOURCE_PROVE_REASONS or time.perf_counter() > deadline:
                    att_res.outcome = "RESOURCE_PROVE"
                    att_res.reason = cpr_h.reason or "timeout"
                else:
                    att_res.outcome = "OTHER"
                    att_res.reason = f"no_mul_in_bw_after_heal_unproved:{cpr_h.reason or 'unknown'}"
                att_res.elapsed_ms = (time.perf_counter() - t0) * 1000.0
                return att_res, None

            # 4. Single-pass certified polynomial zone normalization on `(d1_healed, d2_healed)`
            d1_norm, h1_in, norm1_nid, step_poly_1 = _normalize_dag_polynomials_certified(ptb, d1_healed, w, deadline)
            d2_norm, h2_in, norm2_nid, step_poly_2 = _normalize_dag_polynomials_certified(ptb, d2_healed, w, deadline)
            if h1_in != healed1_nid or h2_in != healed2_nid:
                raise RuntimeError("Polynomial normalization input nid mismatch")

            step_lhs_pre = ptb.add_trans(step_h1, step_poly_1)
            step_rhs_pre = ptb.add_trans(step_h2, step_poly_2)

            if comm_ctx is not None:
                rem_cn = deadline - time.perf_counter()
                if rem_cn > 0.05:
                    cn_dl = time.perf_counter() + min(COMM_CANON_MAX_S, max(0.1, rem_cn * COMM_CANON_MAX_FRAC), rem_cn)
                    [norm1_nid, norm2_nid], [sc_p1, sc_p2], n_swp = canonicalize_ptb_roots(
                        comm_ctx, [norm1_nid, norm2_nid], cn_dl, step_cap=MAX_COMM_CANON_STEPS
                    )
                    if n_swp > 0:
                        step_lhs_pre = ptb.add_trans(step_lhs_pre, sc_p1)
                        step_rhs_pre = ptb.add_trans(step_rhs_pre, sc_p2)
                        d1_norm = ptb_nid_to_expr_dag(ptb, norm1_nid, names)
                        d2_norm = ptb_nid_to_expr_dag(ptb, norm2_nid, names)
                        att_res.comm_canon_swaps = comm_ctx.total_swaps
                        att_res.comm_canon_steps_added = comm_ctx.total_steps_added

            if norm1_nid == norm2_nid:
                return (
                    _finish_chain(
                        norm1_nid, step_lhs_pre, norm2_nid, step_rhs_pre, None, "N1F_CERT", "REFL", "N1F_CERT"
                    ),
                    None,
                )

            _, ib1_n, _ = analyze_mul_structure(d1_norm)
            _, ib2_n, _ = analyze_mul_structure(d2_norm)
            if not (ib1_n or ib2_n):
                le_n = ptb.to_infix_node(norm1_nid)
                re_n = ptb.to_infix_node(norm2_nid)
                att_res.abs_obf_str = le_n
                att_res.abs_out_str = re_n
                if len(le_n) > MAX_LEAF_EXPR_CHARS or len(re_n) > MAX_LEAF_EXPR_CHARS:
                    raise ProofTreeEmitLimitError("leaf_expr_len_limit")
                gn_l = parse_standalone(le_n, w)
                gn_r = parse_standalone(re_n, w)
                vn_norm = sorted(gn_l.var_set | gn_r.var_set)
                cpr_n = _prove_certified_pair(
                    parsed_graph_to_expr_dag(gn_l, vn_norm),
                    parsed_graph_to_expr_dag(gn_r, vn_norm),
                    w,
                    deadline,
                    emit_cert=True,
                    allow_refute=False,
                )
                att_res.last_tried_stage = cpr_n.last_tried_stage
                if cpr_n.verdict == "PROVED_EQUAL" and cpr_n.cert_obj is not None and cpr_n.proved_stage is not None:
                    mid_n = ptb.add_leaf(norm1_nid, norm2_nid, cpr_n.cert_obj, lhs_expr=le_n, rhs_expr=re_n)
                    st_out = "N1F_N1" if cpr_n.proved_stage == "N1" else "N1F_CERT"
                    return (
                        _finish_chain(
                            norm1_nid, step_lhs_pre, norm2_nid, step_rhs_pre, mid_n, st_out, cpr_n.proved_stage, st_out
                        ),
                        None,
                    )
                if cpr_n.reason in RESOURCE_PROVE_REASONS or time.perf_counter() > deadline:
                    att_res.outcome = "RESOURCE_PROVE"
                    att_res.reason = cpr_h.reason if False else (cpr_n.reason or "timeout")
                else:
                    att_res.outcome = "OTHER"
                    att_res.reason = f"no_mul_in_bw_after_norm_unproved:{cpr_n.reason or 'unknown'}"
                att_res.elapsed_ms = (time.perf_counter() - t0) * 1000.0
                return att_res, None

            # 5. Single-pass certified candidate monomial equivalence merging & abstraction
            ubw1, all1 = _collect_unit_monomials(d1_norm, ptb)
            ubw2, all2 = _collect_unit_monomials(d2_norm, ptb)
            cand_ubw = ubw1 | ubw2
            all_mons = sorted(all1 | all2)

            if len(all_mons) > MAX_N1E_CAND_MONOMIALS:
                att_res.bump_budget("cand_monomials_64")
                raise _N1fResourceError("too_many_candidate_monomials", "cand_monomials_64")

            nv = max(len(names), 1)
            rng_p = np.random.default_rng(N1F_SEED + w)
            X_p = (
                rng_p.integers(0, 1 << 64, size=(nv, 64), dtype=np.uint64)
                if w == 64
                else rng_p.integers(0, 1 << min(w, 63), size=(nv, 64), dtype=np.uint64)
            )
            sig_buckets: Dict[bytes, List[int]] = {}
            for mnid in all_mons:
                ms = ptb.to_infix_node(mnid)
                md = parsed_graph_to_expr_dag(parse_standalone(ms, w), names)
                if w <= 64:
                    sig_b = eval_dag_batch_w(md, X_p, w).tobytes()
                else:
                    sig_b = ms.encode("utf-8")
                sig_buckets.setdefault(sig_b, []).append(mnid)

            rep_map_cert: Dict[int, Tuple[int, Optional[int]]] = {}
            n_merged = 0
            for bucket in sig_buckets.values():
                reps: List[int] = []
                ordered_b = sorted(bucket, key=lambda m: (0 if m in cand_ubw else 1, len(ptb.to_infix_node(m)), m))
                for mnid in ordered_b:
                    matched_rep: Optional[int] = None
                    merge_leaf_step: Optional[int] = None
                    for r_cand in reps:
                        if time.perf_counter() > deadline:
                            raise ProverTimeout()
                        le_m = ptb.to_infix_node(mnid)
                        re_m = ptb.to_infix_node(r_cand)
                        if len(le_m) > MAX_LEAF_EXPR_CHARS or len(re_m) > MAX_LEAF_EXPR_CHARS:
                            continue
                        gm1 = parse_standalone(le_m, w)
                        gm2 = parse_standalone(re_m, w)
                        vm_names = sorted(gm1.var_set | gm2.var_set)
                        now_m = time.perf_counter()
                        m_capped = (now_m + MON_MERGE_PAIR_CAP_S) < deadline
                        m_dl = min(deadline, now_m + MON_MERGE_PAIR_CAP_S)
                        cpr_m = _prove_certified_pair(
                            parsed_graph_to_expr_dag(gm1, vm_names),
                            parsed_graph_to_expr_dag(gm2, vm_names),
                            w,
                            m_dl,
                            emit_cert=True,
                            allow_refute=False,
                        )
                        if cpr_m.reason == "timeout" and m_capped and time.perf_counter() < deadline:
                            att_res.bump_budget("mon_merge_pair_1.5s")
                        if cpr_m.verdict == "PROVED_EQUAL" and cpr_m.cert_obj is not None:
                            merge_leaf_step = ptb.add_leaf(mnid, r_cand, cpr_m.cert_obj, lhs_expr=le_m, rhs_expr=re_m)
                            matched_rep = r_cand
                            n_merged += 1
                            break
                    if matched_rep is None:
                        reps.append(mnid)
                        rep_map_cert[mnid] = (mnid, None)
                    else:
                        rep_map_cert[mnid] = (matched_rep, merge_leaf_step)

            active_reps = sorted({rep_map_cert[m][0] for m in cand_ubw})
            reps_in_1 = {rep_map_cert[m][0] for m in all1 if rep_map_cert[m][0] in active_reps}
            reps_in_2 = {rep_map_cert[m][0] for m in all2 if rep_map_cert[m][0] in active_reps}
            has_shared = bool(reps_in_1 & reps_in_2)

            z_names = [ptb.fresh_var("__j3b_mon") for _ in active_reps]
            rep_to_zvar = {r_id: z_names[i] for i, r_id in enumerate(active_reps)}
            active_rep_map = {m: rep_map_cert[m] for m in all_mons if rep_map_cert[m][0] in rep_to_zvar}

            abs_1, o_norm1, merged1_nid, step_merge_1 = _rewrite_and_abstract_dag_certified(
                ptb, d1_norm, active_rep_map, rep_to_zvar, z_names
            )
            abs_2, o_norm2, merged2_nid, step_merge_2 = _rewrite_and_abstract_dag_certified(
                ptb, d2_norm, active_rep_map, rep_to_zvar, z_names
            )
            if o_norm1 != norm1_nid or o_norm2 != norm2_nid:
                raise RuntimeError("Monomial abstraction input nid mismatch")

            abs_1_al, abs_2_al, abs_var_names = align_var_names(abs_1, abs_2)
            att_res.n_abstracted_monomials = len(active_reps)
            att_res.n_merged_monomials = n_merged
            att_res.has_shared_monomial = has_shared

            abs1_nid = ptb.import_expr_dag(abs_1)
            abs2_nid = ptb.import_expr_dag(abs_2)
            sigma_mon = {z_names[i]: active_reps[i] for i in range(len(active_reps))}
            le_a = ptb.to_infix_node(abs1_nid)
            re_a = ptb.to_infix_node(abs2_nid)
            att_res.abs_obf_str = le_a
            att_res.abs_out_str = re_a

            lhs_chain = ptb.add_trans(step_lhs_pre, step_merge_1)
            rhs_chain = ptb.add_trans(step_rhs_pre, step_merge_2)

            if abs1_nid == abs2_nid:
                return (
                    _finish_chain(
                        merged1_nid, lhs_chain, merged2_nid, rhs_chain, None, "N1F_CERT", "REFL", "N1F_CERT"
                    ),
                    None,
                )

            if len(le_a) > MAX_LEAF_EXPR_CHARS or len(re_a) > MAX_LEAF_EXPR_CHARS:
                raise ProofTreeEmitLimitError("leaf_expr_len_limit")

            ga1 = parse_standalone(le_a, w)
            ga2 = parse_standalone(re_a, w)
            va_names = sorted(ga1.var_set | ga2.var_set)
            cpr_a = _prove_certified_pair(
                parsed_graph_to_expr_dag(ga1, va_names),
                parsed_graph_to_expr_dag(ga2, va_names),
                w,
                deadline,
                emit_cert=True,
                allow_refute=False,
            )
            att_res.last_tried_stage = cpr_a.last_tried_stage
            if cpr_a.verdict == "PROVED_EQUAL" and cpr_a.cert_obj is not None and cpr_a.proved_stage is not None:
                s_abs_leaf = ptb.add_leaf(abs1_nid, abs2_nid, cpr_a.cert_obj, lhs_expr=le_a, rhs_expr=re_a)
                step_abs_inst = ptb.add_subst(s_abs_leaf, sigma_mon)
                il, ir = ptb.step_pairs[step_abs_inst]
                if il != merged1_nid or ir != merged2_nid:
                    raise RuntimeError("Internal node mismatch after N1f monomial SUBST")
                st_out = "N1F_N1" if cpr_a.proved_stage == "N1" else "N1F_CERT"
                return (
                    _finish_chain(
                        merged1_nid, lhs_chain, merged2_nid, rhs_chain, step_abs_inst, st_out, cpr_a.proved_stage, st_out
                    ),
                    None,
                )

            if cpr_a.reason in RESOURCE_PROVE_REASONS or time.perf_counter() > deadline:
                att_res.outcome = "RESOURCE_PROVE"
                att_res.reason = cpr_a.reason or "timeout"
                att_res.elapsed_ms = (time.perf_counter() - t0) * 1000.0
                return att_res, None

            if active_reps and not has_shared:
                att_res.outcome = "NO_SHARED_MONOMIAL"
                att_res.reason = "no_shared_candidate_monomial_after_heal"
                att_res.elapsed_ms = (time.perf_counter() - t0) * 1000.0
                return att_res, None

            cex_abs = (
                find_counterexample_probes(abs_1_al, abs_2_al, abs_var_names, w=w, max_probes=10_000, seed=N1F_SEED)
                if 1 <= w <= 64
                else None
            )
            if has_shared and cex_abs is not None:
                att_res.outcome = "TOO_COARSE"
                att_res.reason = "abstracted_pair_refuted_by_probes"
                att_res.elapsed_ms = (time.perf_counter() - t0) * 1000.0
                return att_res, None

            att_res.outcome = "OTHER"
            att_res.reason = cpr_a.reason or ("abstracted_refuted_no_shared" if cex_abs is not None else "unclassified_unknown")
            att_res.elapsed_ms = (time.perf_counter() - t0) * 1000.0
            return att_res, None

        except CommCanonLimitError as exc:
            att_res.bump_budget("comm_canon_fallback")
            att_res.elapsed_ms = (time.perf_counter() - t0) * 1000.0
            return att_res, f"comm_canon_limit:{exc}"
        except ProofTreeEmitLimitError as exc:
            att_res.verdict = "UNKNOWN"
            att_res.stage = "NONE"
            att_res.outcome = "TREE_SIZE_LIMIT"
            att_res.hit_tree_size_limit = True
            att_res.tree_size_limit_reason = str(exc)
            att_res.reason = f"tree_size_limit:{exc}"
            att_res.elapsed_ms = (time.perf_counter() - t0) * 1000.0
            fb_rsn = f"tree_size_limit_after_comm_canon:{exc}" if (use_comm_canon and att_res.comm_canon_steps_added > 0) else None
            return att_res, fb_rsn
        except ProverTimeout:
            att_res.verdict = "UNKNOWN"
            att_res.stage = "NONE"
            att_res.outcome = "RESOURCE_PREP"
            att_res.reason = "n1f_timeout"
            att_res.elapsed_ms = (time.perf_counter() - t0) * 1000.0
            return att_res, None
        except _N1fResourceError as exc:
            if exc.budget_key is not None:
                att_res.bump_budget(exc.budget_key)
            att_res.verdict = "UNKNOWN"
            att_res.stage = "NONE"
            att_res.outcome = "RESOURCE_PREP"
            att_res.reason = exc.reason
            att_res.elapsed_ms = (time.perf_counter() - t0) * 1000.0
            return att_res, None
        except (StateCapExceeded, AlphabetCapExceeded) as exc:
            att_res.verdict = "UNKNOWN"
            att_res.stage = "NONE"
            att_res.outcome = "RESOURCE_PREP"
            att_res.reason = f"prep_cap:{exc}"
            att_res.elapsed_ms = (time.perf_counter() - t0) * 1000.0
            return att_res, None

    res_can, fb_reason = _run_attempt(use_comm_canon=True)
    if res_can.verdict == "PROVED_EQUAL":
        return res_can
    if fb_reason is None and res_can.comm_canon_swaps > 0 and forced_wrong_repl_fn is None and (deadline - time.perf_counter()) > 0.25:
        fb_reason = f"unproved_after_comm_canon:{res_can.reason}"
    if fb_reason is not None and (deadline - time.perf_counter()) > 0.1:
        res_fb, _ = _run_attempt(use_comm_canon=False)
        res_fb.comm_canon_fallback_reason = fb_reason
        if "comm_canon_fallback" in res_can.sub_budget_hits:
            res_fb.bump_budget("comm_canon_fallback", res_can.sub_budget_hits["comm_canon_fallback"])
        if res_fb.verdict == "PROVED_EQUAL" or fb_reason.startswith(("comm_canon_limit:", "tree_size_limit_after_comm_canon:")):
            return res_fb
    return res_can
