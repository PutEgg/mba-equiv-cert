"""Unified single-function certified stage dispatcher (`_prove_certified_pair`).

Replaces both `explore/j3/n1e_monomial_abs.py:_prove_certified_pair` and
`explore/j3b/n1f_block_heal.py:_prove_certified_pair_traced` per DIRECTIVE_08A §3.1:
  - Runs certified stages `A6 -> RULE2_FF -> RULE1_SYNTACTIC -> RULE1_ATOM_SIMP -> N1` (never `A4X`).
  - Separates `proved_stage` (`None` unless `verdict == "PROVED_EQUAL"`) from `last_tried_stage`
    (solving §4 item 7 so unproved rows never populate `proved_stage`).
  - Inter-stage timeout contract (`deadline - time.perf_counter() <= 0`):
      returns `verdict = "UNKNOWN"`, `proved_stage = None`,
      `last_tried_stage = stages_tried[-1][0] if stages_tried else None`, `reason = "timeout"`.
  - Refutation contract (§3.1 & §3.2):
      * When `allow_refute=False` (default, used for all local-cut lemmas, monomial merges,
        post-`N1d`, post-heal, and monomial-abstracted subproblems): any `"REFUTED"` from an
        individual stage is recorded in `stages_tried` for telemetry and converted to outward
        `verdict = "UNKNOWN"`, `reason = f"subproblem_refuted:{stage}"`, `counterexample = None`,
        and Stage 6 (`N1`) runs with `confirm_cex_on_orig=False` (returning `"UNKNOWN"` on
        non-zero terminal submodules).
      * When `allow_refute=True` (used ONLY on the untouched original `(d1, d2)` expression pair):
        a stage may return `verdict = "REFUTED"` ONLY when accompanied by a confirmed concrete
        counterexample on `(d1, d2)`.
"""

from __future__ import annotations

from dataclasses import dataclass, field
import time
from typing import Any, Dict, List, Optional, Tuple

from src.ir import ExprDAG, align_var_names
from src.joint.a6_cert import prove_a6_certified
from src.joint.common import analyze_mul_structure, confirm_counterexample, is_pure_poly_dag
from src.joint.n1_cert import prove_n1_certified
from src.joint.n1_fallback import prove_n1_fallback
from src.joint.rule1 import prove_rule1_atom_simp, prove_rule1_syntactic
from src.joint.rule2 import prove_rule2_certified

CERT_PAIR_RULE2_CAP_S = 4.0
CERT_PAIR_RULE1_SYN_CAP_S = 3.0
CERT_PAIR_RULE1_AS_CAP_S = 4.0


@dataclass
class CertifiedPairResult:
    verdict: str  # "PROVED_EQUAL" | "REFUTED" | "UNKNOWN"
    proved_stage: Optional[str]
    last_tried_stage: Optional[str]
    reason: Optional[str]
    cert_obj: Optional[Dict[str, Any]]
    counterexample: Optional[Dict[str, int]] = None
    stages_tried: List[Tuple[str, str, Optional[str]]] = field(default_factory=list)


def _prove_certified_pair(
    d1: ExprDAG,
    d2: ExprDAG,
    w: int,
    deadline: float,
    emit_cert: bool = True,
    allow_refute: bool = False,
) -> CertifiedPairResult:
    """Single unified certified-stage prover (`A6 / RULE2_FF / RULE1_SYNTACTIC / RULE1_ATOM_SIMP / N1`)."""
    stages_tried: List[Tuple[str, str, Optional[str]]] = []
    d1, d2, names = align_var_names(d1, d2)
    has_m1, in_bw1, _ = analyze_mul_structure(d1)
    has_m2, in_bw2, _ = analyze_mul_structure(d2)

    if in_bw1 or in_bw2:
        return CertifiedPairResult("UNKNOWN", None, None, "still_mul_inside_bitwise", None, None, stages_tried)

    def _handle_refute(stage_name: str, cex: Optional[Dict[str, int]]) -> CertifiedPairResult:
        if allow_refute and cex is not None:
            cex_ok = confirm_counterexample(d1, d2, names, cex, w)
            if cex_ok is not None:
                return CertifiedPairResult("REFUTED", None, stage_name, None, None, cex_ok, stages_tried)
        return CertifiedPairResult(
            "UNKNOWN", None, stage_name, f"subproblem_refuted:{stage_name}", None, None, stages_tried
        )

    def _timeout_res() -> CertifiedPairResult:
        last_st = stages_tried[-1][0] if stages_tried else None
        return CertifiedPairResult("UNKNOWN", None, last_st, "timeout", None, None, stages_tried)

    rem = deadline - time.perf_counter()
    if rem <= 0:
        return _timeout_res()

    if not (has_m1 or has_m2):
        r_a6 = prove_a6_certified(d1, d2, w=w, timeout_s=rem, emit_cert=emit_cert)
        stages_tried.append(("A6", r_a6.verdict, r_a6.reason))
        if r_a6.verdict == "PROVED_EQUAL" and (r_a6.cert_obj is not None or not emit_cert):
            return CertifiedPairResult("PROVED_EQUAL", "A6", "A6", None, r_a6.cert_obj, None, stages_tried)
        if r_a6.verdict == "REFUTED":
            return _handle_refute("A6", r_a6.counterexample)
        return CertifiedPairResult("UNKNOWN", None, "A6", r_a6.reason or "a6_unknown", None, None, stages_tried)

    if is_pure_poly_dag(d1) and is_pure_poly_dag(d2):
        rem = deadline - time.perf_counter()
        if rem <= 0:
            return _timeout_res()
        r_r2 = prove_rule2_certified(d1, d2, w=w, timeout_s=min(CERT_PAIR_RULE2_CAP_S, rem), emit_cert=emit_cert)
        stages_tried.append(("RULE2_FF", r_r2.verdict, r_r2.reason))
        if r_r2.verdict == "PROVED_EQUAL" and (r_r2.cert_obj is not None or not emit_cert):
            return CertifiedPairResult("PROVED_EQUAL", "RULE2_FF", "RULE2_FF", None, r_r2.cert_obj, None, stages_tried)
        if r_r2.verdict == "REFUTED":
            return _handle_refute("RULE2_FF", r_r2.counterexample)
        if r_r2.reason in ("timeout", "poly_term_cap"):
            return CertifiedPairResult("UNKNOWN", None, "RULE2_FF", r_r2.reason, None, None, stages_tried)

    rem = deadline - time.perf_counter()
    if rem <= 0:
        return _timeout_res()
    r_r1s = prove_rule1_syntactic(d1, d2, w=w, timeout_s=min(CERT_PAIR_RULE1_SYN_CAP_S, rem), emit_cert=emit_cert)
    stages_tried.append(("RULE1_SYNTACTIC", r_r1s.verdict, r_r1s.reason))
    if r_r1s.verdict == "PROVED_EQUAL" and (r_r1s.cert_obj is not None or not emit_cert):
        return CertifiedPairResult(
            "PROVED_EQUAL", "RULE1_SYNTACTIC", "RULE1_SYNTACTIC", None, r_r1s.cert_obj, None, stages_tried
        )
    if r_r1s.verdict == "REFUTED":
        return _handle_refute("RULE1_SYNTACTIC", r_r1s.counterexample)

    rem = deadline - time.perf_counter()
    if rem <= 0:
        return _timeout_res()
    r_r1a = prove_rule1_atom_simp(d1, d2, w=w, timeout_s=min(CERT_PAIR_RULE1_AS_CAP_S, rem), emit_cert=emit_cert)
    stages_tried.append(("RULE1_ATOM_SIMP", r_r1a.verdict, r_r1a.reason))
    if r_r1a.verdict == "PROVED_EQUAL" and (r_r1a.cert_obj is not None or not emit_cert):
        return CertifiedPairResult(
            "PROVED_EQUAL", "RULE1_ATOM_SIMP", "RULE1_ATOM_SIMP", None, r_r1a.cert_obj, None, stages_tried
        )
    if r_r1a.verdict == "REFUTED":
        return _handle_refute("RULE1_ATOM_SIMP", r_r1a.counterexample)
    if r_r1a.reason in ("timeout", "alphabet_cap"):
        return CertifiedPairResult("UNKNOWN", None, "RULE1_ATOM_SIMP", r_r1a.reason, None, None, stages_tried)

    rem = deadline - time.perf_counter()
    if rem <= 0:
        return _timeout_res()

    if not emit_cert:
        if not (1 <= w <= 64):
            return CertifiedPairResult("UNKNOWN", None, "N1", "n1_width_gt_64", None, None, stages_tried)
        r_n1 = prove_n1_fallback(d1, d2, w=w, timeout_s=rem)
        stages_tried.append(("N1", r_n1.verdict, r_n1.reason))
        if r_n1.verdict == "PROVED_EQUAL":
            return CertifiedPairResult("PROVED_EQUAL", "N1", "N1", None, None, None, stages_tried)
        if r_n1.verdict == "REFUTED":
            return _handle_refute("N1", r_n1.counterexample)
        return CertifiedPairResult("UNKNOWN", None, "N1", r_n1.reason or "n1_nonzero", None, None, stages_tried)

    er_n1 = prove_n1_certified(
        d1.to_infix(), d2.to_infix(), w=w, timeout_s=rem, confirm_cex_on_orig=allow_refute
    )
    stages_tried.append(("N1", er_n1.verdict, er_n1.reason))
    if er_n1.verdict == "PROVED_EQUAL" and er_n1.emitted and er_n1.cert_obj is not None:
        return CertifiedPairResult("PROVED_EQUAL", "N1", "N1", None, er_n1.cert_obj, None, stages_tried)
    if er_n1.verdict == "REFUTED":
        return _handle_refute("N1", er_n1.counterexample)
    return CertifiedPairResult("UNKNOWN", None, "N1", er_n1.reason or "n1_unemitted", None, None, stages_tried)
