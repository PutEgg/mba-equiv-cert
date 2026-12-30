"""Joint non-SMT certified MBA equivalence dispatcher (DIRECTIVE_04 §3.1 & DIRECTIVE_08A §3).

Exact dispatch order (10s total single-threaded budget including parse and single-pass certificate/tree emission):
  0. Parse & tag (our repo's own classifier + tags + mul_inside_bitwise).
  G1. Negative constant shift -> UNKNOWN("negative_shift").
  G2. Contains S-tag op (LSHR / ROTL / ROTR / UDIV / UREM): A4x ONLY, reported separately (`S_ONLY_A4X`).
  G3. Contains non-constant left shift (`shl_nonconst`): A4x ONLY (`OUT_SHL_NONCONST`).
  R.  After G1–G3, if both sides parse within the 11-operator certificate language (`parse_standalone`) and
      merge to the same DAG node, emit a 1-step `REFL` `EQUATIONAL_PROOF_TREE` (`stage = "REFL"`).
  1. IN-class (no P, no S, no shl_nonconst): A6 (certified) -> fallback A4x if UNKNOWN.
  2. OUT-class, all non-const MUL outside bitwise ops:
     Rule 1 (syntactic, certified) -> Rule 1 (atom-simp, certified) -> Rule 2 (falling factorial, certified)
     -> N1 (certified `N1_LAYERED_SUBMODULE`) -> A4x (`A4X_<rule>`).
  3. OUT-class, non-const MUL inside bitwise ops:
     Single-pass certified `N1d + N1f` (`EQUATIONAL_PROOF_TREE`, distinguishing `N1D_*` direct proofs from
     `N1F_CERT` / `N1F_N1` block/top-zone healed proofs, reserving `A4X_RESERVE_S` for A4x and falling through
     with `UNKNOWN("tree_size_limit:...")` if a spec size cap is exceeded).
     If not proved, pass ORIGINAL untouched pair to A4x.

Soundness invariant:
  - REFUTED is NEVER returned on any modified/healed/abstracted expression, and NEVER without a counterexample
    confirmed by eval_dag_scalar on the untouched ORIGINAL pair.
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
from src.joint.n1_cert import prove_n1_certified
from src.joint.n1_fallback import prove_n1_fallback
from src.joint.n1f_heal import prove_n1d_and_n1f_single_pass
from src.joint.proof_tree import (
    ALLOWED_TREE_BINARY_OPS,
    ALLOWED_TREE_UNARY_OPS,
    ProofTreeBuilder,
    ProofTreeEmitLimitError,
)
from src.joint.rule1 import prove_rule1_atom_simp, prove_rule1_syntactic
from src.joint.rule2 import prove_rule2_certified
from src.parser import ParseError, parse_pair
from tools.verify_cert_standalone import (
    StandaloneParseError,
    VerifierLimitError,
    eval_const_graph_z,
    parse_standalone,
)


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
    obf: Optional[str] = None,
    out_expr: Optional[str] = None,
) -> JointResult:
    """Run Rule 1 (syntactic) -> Rule 1 (atom-simp) -> Rule 2 (falling factorial) -> certified N1."""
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

    # 2d. Stage 6 (`N1`): single-pass certified layered submodule (`N1_LAYERED_SUBMODULE`)
    rem = deadline - time.perf_counter()
    if rem <= 0:
        return JointResult("UNKNOWN", "timeout", "NONE")
    if not emit_cert:
        rn1 = prove_n1_fallback(d1, d2, w=w, timeout_s=rem)
        if rn1.verdict == "PROVED_EQUAL":
            return JointResult("PROVED_EQUAL", None, "N1", "N1_LAYERED_SUBMODULE", None, None)
        if rn1.verdict == "REFUTED" and rn1.counterexample is not None:
            cex = confirm_counterexample(d1, d2, names, rn1.counterexample, w)
            if cex is not None:
                return JointResult("REFUTED", None, "N1", None, None, None, cex)
        return JointResult("UNKNOWN", rn1.reason or "unproved", "NONE")

    lhs_str = obf if obf is not None else d1.to_infix()
    rhs_str = out_expr if out_expr is not None else d2.to_infix()
    er_n1 = prove_n1_certified(lhs_str, rhs_str, w=w, timeout_s=rem, confirm_cex_on_orig=True)
    if er_n1.verdict == "PROVED_EQUAL" and er_n1.emitted and er_n1.cert_obj is not None:
        return JointResult("PROVED_EQUAL", None, "N1", "N1_LAYERED_SUBMODULE", None, er_n1.cert_obj)
    if er_n1.verdict == "REFUTED" and er_n1.counterexample is not None:
        cex = confirm_counterexample(d1, d2, names, er_n1.counterexample, w)
        if cex is not None:
            return JointResult("REFUTED", None, "N1", None, None, None, cex)
    n1_reason = er_n1.reason or "unproved"
    if n1_reason.startswith("standalone_parse_rejected:"):
        n1_reason = "outside_certificate_language:" + n1_reason[len("standalone_parse_rejected:") :]
    return JointResult("UNKNOWN", n1_reason, "NONE")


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
    skip_entry_probes: bool = False,
) -> JointResult:
    """Run the full joint non-SMT certified verifier on (obf, out_expr) at width w."""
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
            # Final defense-in-depth counterexample gate on untouched ORIGINAL (d1, d2)
            if res.counterexample is None or confirm_counterexample(d1, d2, names, res.counterexample, w) is None:
                res.verdict = "UNKNOWN"
                res.reason = "unconfirmed_cex_guard"
                res.counterexample = None
        return res

    # Guard 1: Negative constant shift check (never claim PROVED_EQUAL or REFUTED)
    if has_negative_const_shift(d1) or has_negative_const_shift(d2):
        return _finish(JointResult("UNKNOWN", "negative_shift", "NONE"), "NEG_SHIFT")

    # Guard 2: S-tag ops (LSHR / ROTL / ROTR / UDIV / UREM) -> A4x ONLY, reported separately
    if "S" in tags:
        rem = deadline - time.perf_counter()
        if rem <= 0:
            return _finish(JointResult("UNKNOWN", "timeout", "NONE"), "S_ONLY_A4X")
        ra4x = prove_a4x_stage(d1, d2, w=w, timeout_s=rem, skip_entry_probes=skip_entry_probes)
        if ra4x.verdict == "PROVED_EQUAL":
            return _finish(JointResult("PROVED_EQUAL", None, "A4X", ra4x.cert_type), "S_ONLY_A4X")
        if ra4x.verdict == "REFUTED":
            return _finish(JointResult("REFUTED", None, "A4X", None, None, None, ra4x.counterexample), "S_ONLY_A4X")
        return _finish(JointResult("UNKNOWN", ra4x.reason or "unproved", "NONE"), "S_ONLY_A4X")

    # Guard 3: Non-constant left shift (`shl_nonconst`) -> A4x ONLY
    if "shl_nonconst" in out_reasons:
        rem = deadline - time.perf_counter()
        if rem > 0.05:
            ra4x = prove_a4x_stage(d1, d2, w=w, timeout_s=rem, skip_entry_probes=skip_entry_probes)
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

    # Reflexivity shortcut (DIRECTIVE_08A §3.5): ONLY after Guards 1–3, within 11-op language, and shift < w
    try:
        g1_st = parse_standalone(obf, w)
        g2_st = parse_standalone(out_expr, w)
        in_tree_lang = True
        for g_chk in (g1_st, g2_st):
            for u_chk in g_chk.reachable():
                nd_chk = g_chk.nodes[u_chk]
                op_chk = nd_chk.op
                if (
                    op_chk not in ("VAR", "CONST")
                    and op_chk not in ALLOWED_TREE_UNARY_OPS
                    and op_chk not in ALLOWED_TREE_BINARY_OPS
                ):
                    in_tree_lang = False
                    break
                if op_chk == "SHL":
                    sv_chk = eval_const_graph_z(g_chk, nd_chk.rhs, w)
                    if sv_chk is None or sv_chk < 0 or sv_chk >= w:
                        in_tree_lang = False
                        break
            if not in_tree_lang:
                break
        if in_tree_lang:
            ptb_refl = ProofTreeBuilder(w)
            nid1_r = ptb_refl.import_parsed_graph(g1_st)
            nid2_r = ptb_refl.import_parsed_graph(g2_st)
            if nid1_r == nid2_r:
                tree_obj_r: Optional[Dict[str, Any]] = None
                if emit_cert:
                    rstep = ptb_refl.add_refl(nid1_r)
                    tree_obj_r = ptb_refl.export_tree(rstep)
                refl_route = "IN" if cls == "IN" else ("OUT_MUL_OUTSIDE" if not mul_in_bw else "OUT_MUL_INSIDE")
                return _finish(
                    JointResult("PROVED_EQUAL", None, "REFL", "EQUATIONAL_PROOF_TREE", None, tree_obj_r),
                    refl_route,
                )
    except (StandaloneParseError, VerifierLimitError, ProofTreeEmitLimitError):
        pass

    # Branch 1: IN-class -> A6 (certified), fallback to A4x if UNKNOWN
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
        # Fallback: A4x
        rem = deadline - time.perf_counter()
        if rem > 0.05:
            ra4x = prove_a4x_stage(d1, d2, w=w, timeout_s=rem, skip_entry_probes=skip_entry_probes)
            if ra4x.verdict == "PROVED_EQUAL":
                return _finish(JointResult("PROVED_EQUAL", None, "A4X", ra4x.cert_type), "IN")
            if ra4x.verdict == "REFUTED":
                return _finish(JointResult("REFUTED", None, "A4X", None, None, None, ra4x.counterexample), "IN")
        return _finish(JointResult("UNKNOWN", ra6.reason or "unproved", "NONE"), "IN")

    # Branch 2: OUT-class, all non-const MUL outside bitwise ops
    if not mul_in_bw:
        r2_out = _dispatch_mul_outside(d1, d2, names, w, deadline, emit_cert=emit_cert, obf=obf, out_expr=out_expr)
        if r2_out.verdict in ("PROVED_EQUAL", "REFUTED"):
            return _finish(r2_out, "OUT_MUL_OUTSIDE")
        # Fallback: A4x
        rem = deadline - time.perf_counter()
        if rem > 0.05:
            ra4x = prove_a4x_stage(d1, d2, w=w, timeout_s=rem, skip_entry_probes=skip_entry_probes)
            if ra4x.verdict == "PROVED_EQUAL":
                return _finish(JointResult("PROVED_EQUAL", None, "A4X", ra4x.cert_type), "OUT_MUL_OUTSIDE")
            if ra4x.verdict == "REFUTED":
                return _finish(
                    JointResult("REFUTED", None, "A4X", None, None, None, ra4x.counterexample), "OUT_MUL_OUTSIDE"
                )
        return _finish(JointResult("UNKNOWN", r2_out.reason or "unproved", "NONE"), "OUT_MUL_OUTSIDE")

    # Branch 3: OUT-class, non-const MUL inside bitwise ops -> single-pass certified `N1d + N1f` -> A4x
    rem = deadline - time.perf_counter()
    n1f_reason: Optional[str] = None
    if rem > 0.05:
        n1f_res = prove_n1d_and_n1f_single_pass(
            obf,
            out_expr,
            w=w,
            timeout_s=rem,
            reserve_for_a4x=True,
            skip_entry_probes=skip_entry_probes,
        )
        if n1f_res.verdict == "PROVED_EQUAL" and n1f_res.tree_obj is not None:
            return _finish(
                JointResult(
                    "PROVED_EQUAL",
                    None,
                    n1f_res.stage,
                    "EQUATIONAL_PROOF_TREE",
                    None,
                    n1f_res.tree_obj if emit_cert else None,
                ),
                "OUT_MUL_INSIDE",
            )
        if n1f_res.verdict == "REFUTED" and n1f_res.counterexample is not None:
            return _finish(
                JointResult("REFUTED", None, n1f_res.stage, None, None, None, n1f_res.counterexample),
                "OUT_MUL_INSIDE",
            )
        n1f_reason = n1f_res.reason

    # Fallback: pass untouched ORIGINAL (d1, d2) to A4x (protected by A4X_RESERVE_S)
    rem = deadline - time.perf_counter()
    if rem > 0.05:
        ra4x = prove_a4x_stage(d1, d2, w=w, timeout_s=rem, skip_entry_probes=skip_entry_probes)
        if ra4x.verdict == "PROVED_EQUAL":
            return _finish(JointResult("PROVED_EQUAL", None, "A4X", ra4x.cert_type), "OUT_MUL_INSIDE")
        if ra4x.verdict == "REFUTED":
            return _finish(JointResult("REFUTED", None, "A4X", None, None, None, ra4x.counterexample), "OUT_MUL_INSIDE")

    if (
        not skip_entry_probes
        and w != 64
        and not (n1f_reason or "").startswith("outside_certificate_language:")
        and (deadline - time.perf_counter()) > 0.05
    ):
        cex = find_counterexample_probes(d1, d2, names, w=w, max_probes=min(4096, 10_000))
        if cex is not None:
            return _finish(JointResult("REFUTED", None, "PROBE_CEX", None, None, None, cex), "OUT_MUL_INSIDE")

    return _finish(JointResult("UNKNOWN", n1f_reason or "unproved", "NONE"), "OUT_MUL_INSIDE")
