"""Joint non-SMT certified MBA equivalence dispatcher (DIRECTIVE_04 §3.1).

Exact dispatch order (10s total single-threaded budget including parse; sequential remaining time):
  0. Parse & tag (our repo's own classifier + tags + mul_inside_bitwise).
  5. Contains S-tag op (LSHR / ROTL / ROTR / UDIV / UREM): A4x ONLY, reported separately.
  1. IN-class (no P, no S, no shl_nonconst): A6 (certified) -> fallback A4x if UNKNOWN.
  2. OUT-class, all non-const MUL outside bitwise ops:
     Rule 1 (syntactic, certified) -> Rule 1 (atom-simp, certified) -> Rule 2 (falling factorial, certified)
     -> N1 (N1_uncertified) -> A4x (A4X_<rule>).
  3. OUT-class, non-const MUL inside bitwise ops:
     Non-destructive N1d local DAG simplification -> re-classify -> dispatch via (1) or (2)
     (tagged N1D_uncertified on proof; any REFUTED counterexample strictly verified on ORIGINAL pair!).
     If not proved, pass ORIGINAL pair to (4) A4x.
  4. Still unproved (or shl_nonconst): A4x (non-SMT).

Soundness invariant:
  - REFUTED is NEVER returned without a counterexample confirmed by eval_dag_scalar on the ORIGINAL pair.
"""

from __future__ import annotations

import hashlib
import json
import re
import time
from pathlib import Path
from typing import Any, Dict, List, Optional

from src.ir import ExprDAG, classify_pair, compute_tags
from src.joint.a4x_stage import prove_a4x_stage
from src.joint.a6_cert import prove_a6_certified
from src.joint.common import (
    JointResult,
    analyze_mul_structure,
    confirm_counterexample,
    find_counterexample_probes,
    has_negative_const_shift,
)
from src.joint.n1_fallback import prove_n1_fallback
from src.joint.n1d_local import simplify_dag_n1d
from src.joint.rule1 import prove_rule1_atom_simp, prove_rule1_syntactic
from src.joint.rule2 import prove_rule2_certified
from src.parser import ParseError, parse_pair


def _safe_filename(qid: str) -> str:
    stem = re.sub(r"[^A-Za-z0-9._-]+", "_", str(qid)).strip("_")
    h = hashlib.sha256(str(qid).encode("utf-8")).hexdigest()[:10]
    if len(stem) > 80:
        stem = stem[:80]
    return f"{stem}_{h}.cert.json" if stem else f"q_{h}.cert.json"


def _maybe_save_cert(
    cert_obj: Optional[Dict[str, Any]], cert_dir: Optional[Path], qid: str
) -> Optional[str]:
    if cert_obj is None or cert_dir is None:
        return None
    cert_dir.mkdir(parents=True, exist_ok=True)
    p = cert_dir / _safe_filename(qid)
    p.write_text(json.dumps(cert_obj, separators=(",", ":")) + "\n", encoding="utf-8")
    return str(p)


def _dispatch_mul_outside(
    d1: ExprDAG,
    d2: ExprDAG,
    names: List[str],
    w: int,
    deadline: float,
    emit_cert: bool,
) -> JointResult:
    """Run Rule 1 (syntactic) -> Rule 1 (atom-simp) -> Rule 2 (falling factorial) -> N1."""
    # 2a. Rule 1 syntactic
    rem = deadline - time.perf_counter()
    if rem <= 0:
        return JointResult("UNKNOWN", "timeout", "NONE")
    r1s = prove_rule1_syntactic(d1, d2, w=w, timeout_s=min(rem, 4.0), emit_cert=emit_cert)
    if r1s.verdict == "PROVED_EQUAL":
        return JointResult("PROVED_EQUAL", None, "RULE1_SYNTACTIC", r1s.cert_type, None, r1s.cert_obj)
    if r1s.verdict == "REFUTED" and r1s.counterexample is not None:
        cex = confirm_counterexample(d1, d2, names, r1s.counterexample, w)
        if cex is not None:
            return JointResult("REFUTED", None, "RULE1_SYNTACTIC", None, None, None, cex)

    # 2b. Rule 1 with atom simplification
    rem = deadline - time.perf_counter()
    if rem <= 0:
        return JointResult("UNKNOWN", "timeout", "NONE")
    r1a = prove_rule1_atom_simp(d1, d2, w=w, timeout_s=min(rem, 4.0), emit_cert=emit_cert)
    if r1a.verdict == "PROVED_EQUAL":
        return JointResult("PROVED_EQUAL", None, "RULE1_ATOM_SIMP", r1a.cert_type, None, r1a.cert_obj)
    if r1a.verdict == "REFUTED" and r1a.counterexample is not None:
        cex = confirm_counterexample(d1, d2, names, r1a.counterexample, w)
        if cex is not None:
            return JointResult("REFUTED", None, "RULE1_ATOM_SIMP", None, None, None, cex)

    # 2c. Rule 2 (falling factorial, pure poly only)
    rem = deadline - time.perf_counter()
    if rem <= 0:
        return JointResult("UNKNOWN", "timeout", "NONE")
    r2 = prove_rule2_certified(d1, d2, w=w, timeout_s=min(rem, 4.0), emit_cert=emit_cert)
    if r2.verdict == "PROVED_EQUAL":
        return JointResult("PROVED_EQUAL", None, "RULE2_FF", r2.cert_type, None, r2.cert_obj)
    if r2.verdict == "REFUTED" and r2.counterexample is not None:
        cex = confirm_counterexample(d1, d2, names, r2.counterexample, w)
        if cex is not None:
            return JointResult("REFUTED", None, "RULE2_FF", None, None, None, cex)

    # 2d. N1 fallback (Howell linear representation; uncertified)
    rem = deadline - time.perf_counter()
    if rem <= 0:
        return JointResult("UNKNOWN", "timeout", "NONE")
    rn1 = prove_n1_fallback(d1, d2, w=w, timeout_s=rem)
    if rn1.verdict == "PROVED_EQUAL":
        return JointResult("PROVED_EQUAL", None, "N1", "N1_uncertified", None, None)
    if rn1.verdict == "REFUTED" and rn1.counterexample is not None:
        cex = confirm_counterexample(d1, d2, names, rn1.counterexample, w)
        if cex is not None:
            return JointResult("REFUTED", None, "N1", None, None, None, cex)

    return JointResult("UNKNOWN", rn1.reason or "unproved", "NONE")


def prove_joint_pair(
    obf: str,
    out_expr: str,
    w: int = 64,
    timeout_s: float = 10.0,
    qid: str = "q",
    cert_dir: Optional[Path] = None,
    emit_cert: bool = True,
    state_cap: int = 4096,
    alphabet_cap: int = 12,
) -> JointResult:
    """Run the full DIRECTIVE_04 §3.1 joint non-SMT certified verifier on (obf, out_expr) at width w."""
    t0 = time.perf_counter()
    deadline = t0 + timeout_s

    try:
        d1, d2, names = parse_pair(obf, out_expr)
    except ParseError as exc:
        return JointResult(
            verdict="UNKNOWN",
            reason=f"parse_error:{str(exc)[:100]}",
            stage="PARSE_ERROR",
            elapsed_ms=round((time.perf_counter() - t0) * 1000.0, 3),
            route="PARSE_ERROR",
        )

    cls, out_reasons = classify_pair(d1, d2)
    tags = compute_tags(d1, d2, w=w)

    def _finish(res: JointResult, route: str) -> JointResult:
        res.route = route
        res.tags = tags
        res.elapsed_ms = round((time.perf_counter() - t0) * 1000.0, 3)
        if res.verdict == "PROVED_EQUAL":
            res.cert_path = _maybe_save_cert(res.cert_obj, cert_dir, qid)
        elif res.verdict == "REFUTED":
            # Final defense-in-depth counterexample gate on ORIGINAL (d1, d2)
            if res.counterexample is None or confirm_counterexample(d1, d2, names, res.counterexample, w) is None:
                res.verdict = "UNKNOWN"
                res.reason = "unconfirmed_cex_guard"
                res.counterexample = None
        return res

    # Negative constant shift check (DIRECTIVE_04 §3.3): never claim PROVED_EQUAL or REFUTED
    if has_negative_const_shift(d1) or has_negative_const_shift(d2):
        return _finish(JointResult("UNKNOWN", "negative_shift", "NONE"), "NEG_SHIFT")

    # Branch 5: S-tag ops (LSHR / ROTL / ROTR / UDIV / UREM) -> A4x ONLY, reported separately
    if "S" in tags:
        rem = deadline - time.perf_counter()
        if rem <= 0:
            return _finish(JointResult("UNKNOWN", "timeout", "NONE"), "S_ONLY_A4X")
        ra4x = prove_a4x_stage(d1, d2, w=w, timeout_s=rem)
        if ra4x.verdict == "PROVED_EQUAL":
            return _finish(JointResult("PROVED_EQUAL", None, "A4X", ra4x.cert_type), "S_ONLY_A4X")
        if ra4x.verdict == "REFUTED":
            return _finish(JointResult("REFUTED", None, "A4X", None, None, None, ra4x.counterexample), "S_ONLY_A4X")
        return _finish(JointResult("UNKNOWN", ra4x.reason or "unproved", "NONE"), "S_ONLY_A4X")

    # Branch 1: IN-class -> A6 (certified), fallback to Step 4 (A4x) if UNKNOWN
    if cls == "IN":
        rem = deadline - time.perf_counter()
        if rem <= 0:
            return _finish(JointResult("UNKNOWN", "timeout", "NONE"), "IN")
        ra6 = prove_a6_certified(
            d1, d2, w=w, state_cap=state_cap, alphabet_cap=alphabet_cap, timeout_s=rem, emit_cert=emit_cert
        )
        if ra6.verdict == "PROVED_EQUAL":
            return _finish(
                JointResult("PROVED_EQUAL", None, "A6", "A6_CARRY_AUTOMATON_POTENTIAL", None, ra6.cert_obj), "IN"
            )
        if ra6.verdict == "REFUTED":
            return _finish(JointResult("REFUTED", None, "A6", None, None, None, ra6.counterexample), "IN")
        # Step 4 fallback: A4x
        rem = deadline - time.perf_counter()
        if rem > 0.05:
            ra4x = prove_a4x_stage(d1, d2, w=w, timeout_s=rem)
            if ra4x.verdict == "PROVED_EQUAL":
                return _finish(JointResult("PROVED_EQUAL", None, "A4X", ra4x.cert_type), "IN")
            if ra4x.verdict == "REFUTED":
                return _finish(JointResult("REFUTED", None, "A4X", None, None, None, ra4x.counterexample), "IN")
        return _finish(JointResult("UNKNOWN", ra6.reason or "unproved", "NONE"), "IN")

    # OUT-class without S-tag: check shl_nonconst vs mul_inside_bitwise
    if "shl_nonconst" in out_reasons:
        rem = deadline - time.perf_counter()
        if rem > 0.05:
            ra4x = prove_a4x_stage(d1, d2, w=w, timeout_s=rem)
            if ra4x.verdict == "PROVED_EQUAL":
                return _finish(JointResult("PROVED_EQUAL", None, "A4X", ra4x.cert_type), "OUT_SHL_NONCONST")
            if ra4x.verdict == "REFUTED":
                return _finish(
                    JointResult("REFUTED", None, "A4X", None, None, None, ra4x.counterexample), "OUT_SHL_NONCONST"
                )
        return _finish(JointResult("UNKNOWN", "shl_nonconst", "NONE"), "OUT_SHL_NONCONST")

    _m1, in_bw1, _ = analyze_mul_structure(d1)
    _m2, in_bw2, _ = analyze_mul_structure(d2)
    mul_in_bw = in_bw1 or in_bw2

    # Branch 2: OUT-class, all non-const MUL outside bitwise ops
    if not mul_in_bw:
        r2_out = _dispatch_mul_outside(d1, d2, names, w, deadline, emit_cert=emit_cert)
        if r2_out.verdict in ("PROVED_EQUAL", "REFUTED"):
            return _finish(r2_out, "OUT_MUL_OUTSIDE")
        # Step 4 fallback: A4x
        rem = deadline - time.perf_counter()
        if rem > 0.05:
            ra4x = prove_a4x_stage(d1, d2, w=w, timeout_s=rem)
            if ra4x.verdict == "PROVED_EQUAL":
                return _finish(JointResult("PROVED_EQUAL", None, "A4X", ra4x.cert_type), "OUT_MUL_OUTSIDE")
            if ra4x.verdict == "REFUTED":
                return _finish(
                    JointResult("REFUTED", None, "A4X", None, None, None, ra4x.counterexample), "OUT_MUL_OUTSIDE"
                )
        return _finish(JointResult("UNKNOWN", r2_out.reason or "unproved", "NONE"), "OUT_MUL_OUTSIDE")

    # Branch 3: OUT-class, non-const MUL inside bitwise ops -> non-destructive N1d local simplification
    rem = deadline - time.perf_counter()
    if rem > 0.1:
        forb = set(names)
        s1 = simplify_dag_n1d(d1, w=w, timeout_s=min(rem * 0.5, 4.0), forbidden_names=forb)
        rem2 = deadline - time.perf_counter()
        s2 = simplify_dag_n1d(d2, w=w, timeout_s=min(max(rem2, 0.05) * 0.5, 4.0), forbidden_names=forb)
        if s1.replacements_made > 0 or s2.replacements_made > 0:
            ds1 = s1.simplified_dag
            ds2 = s2.simplified_dag
            cls_s, reasons_s = classify_pair(ds1, ds2)
            tags_s = compute_tags(ds1, ds2, w=w)
            rem3 = deadline - time.perf_counter()
            if rem3 > 0.05 and "S" not in tags_s and "shl_nonconst" not in reasons_s:
                if cls_s == "IN":
                    ra6_s = prove_a6_certified(
                        ds1, ds2, w=w, state_cap=state_cap, alphabet_cap=alphabet_cap, timeout_s=rem3, emit_cert=False
                    )
                    if ra6_s.verdict == "PROVED_EQUAL":
                        return _finish(
                            JointResult("PROVED_EQUAL", None, "N1D_A6", "N1D_uncertified", None, None), "OUT_MUL_INSIDE"
                        )
                    if ra6_s.verdict == "REFUTED" and ra6_s.counterexample is not None:
                        cex_orig = confirm_counterexample(d1, d2, names, ra6_s.counterexample, w)
                        if cex_orig is not None:
                            return _finish(
                                JointResult("REFUTED", None, "N1D_A6", None, None, None, cex_orig), "OUT_MUL_INSIDE"
                            )
                else:
                    _, in_s1, _ = analyze_mul_structure(ds1)
                    _, in_s2, _ = analyze_mul_structure(ds2)
                    if not (in_s1 or in_s2):
                        r_sub = _dispatch_mul_outside(ds1, ds2, names, w, deadline, emit_cert=False)
                        if r_sub.verdict == "PROVED_EQUAL":
                            return _finish(
                                JointResult("PROVED_EQUAL", None, f"N1D_{r_sub.stage}", "N1D_uncertified", None, None),
                                "OUT_MUL_INSIDE",
                            )
                        if r_sub.verdict == "REFUTED" and r_sub.counterexample is not None:
                            cex_orig = confirm_counterexample(d1, d2, names, r_sub.counterexample, w)
                            if cex_orig is not None:
                                return _finish(
                                    JointResult("REFUTED", None, f"N1D_{r_sub.stage}", None, None, None, cex_orig),
                                    "OUT_MUL_INSIDE",
                                )

    # Step 4 fallback: pass ORIGINAL (d1, d2) to A4x!
    rem = deadline - time.perf_counter()
    if rem > 0.05:
        ra4x = prove_a4x_stage(d1, d2, w=w, timeout_s=rem)
        if ra4x.verdict == "PROVED_EQUAL":
            return _finish(JointResult("PROVED_EQUAL", None, "A4X", ra4x.cert_type), "OUT_MUL_INSIDE")
        if ra4x.verdict == "REFUTED":
            return _finish(JointResult("REFUTED", None, "A4X", None, None, None, ra4x.counterexample), "OUT_MUL_INSIDE")

    # Optional final probe check ONLY if we didn't get a verdict (Wait: A4x doesn't run on w != 64!)
    # If w != 64 and still UNKNOWN, quick <= 10k probe check can still find confirmed counterexamples cleanly
    if w != 64 and (deadline - time.perf_counter()) > 0.05:
        cex = find_counterexample_probes(d1, d2, names, w=w, max_probes=min(4096, 10_000))
        if cex is not None:
            return _finish(JointResult("REFUTED", None, "PROBE_CEX", None, None, None, cex), "OUT_MUL_INSIDE")

    return _finish(JointResult("UNKNOWN", "unproved", "NONE"), "OUT_MUL_INSIDE")
