"""Non-SMT A4x wrapper stage for DIRECTIVE_04 J1.

Guarantees:
  - Strictly non-SMT (delegates to src.a4x_wrapper which locks out all SMT calls).
  - Guards bitwidth: since mba_neurosym_snapshot is 64-bit, returns UNKNOWN("a4x_width_not_64")
    whenever w != 64 so small-width verification is 100% sound.
  - Strictly enforces §3.1 counterexample law: whenever A4x detects a probe mismatch, extracts
    the concrete failing input vector and confirms it via eval_dag_scalar before returning REFUTED.
  - Labels proved output as `A4X_<cert_rule>` per §3.2.
"""

from __future__ import annotations

import time
from dataclasses import dataclass
from typing import Dict, Optional

from src.a4x_wrapper import prove_a4x
from src.ir import ExprDAG, align_var_names
from src.joint.common import find_counterexample_probes, has_negative_const_shift


@dataclass
class A4xStageResult:
    verdict: str  # "PROVED_EQUAL", "REFUTED", "UNKNOWN"
    reason: Optional[str]
    cert_type: Optional[str] = None
    counterexample: Optional[Dict[str, int]] = None
    elapsed_ms: float = 0.0


def prove_a4x_stage(
    d1: ExprDAG,
    d2: ExprDAG,
    w: int = 64,
    timeout_s: float = 10.0,
    skip_entry_probes: bool = False,
) -> A4xStageResult:
    t0 = time.perf_counter()
    if w != 64:
        return A4xStageResult("UNKNOWN", "a4x_width_not_64", elapsed_ms=(time.perf_counter() - t0) * 1000.0)
    if has_negative_const_shift(d1) or has_negative_const_shift(d2):
        return A4xStageResult("UNKNOWN", "negative_shift", elapsed_ms=(time.perf_counter() - t0) * 1000.0)

    d1, d2, names = align_var_names(d1, d2)
    res = prove_a4x(d1, d2, timeout_s=timeout_s, skip_entry_probes=skip_entry_probes)
    elapsed_ms = (time.perf_counter() - t0) * 1000.0

    if res.verdict == "PROVED_EQUAL":
        rule_tag = res.cert_rule or "UNKNOWN_RULE"
        return A4xStageResult("PROVED_EQUAL", None, f"A4X_{rule_tag}", None, elapsed_ms)

    if res.verdict == "REFUTED":
        # Extract & confirm concrete counterexample via our reference evaluator (never unconfirmed REFUTED!)
        cex = find_counterexample_probes(d1, d2, names, w=64, max_probes=10_000)
        elapsed_ms = (time.perf_counter() - t0) * 1000.0
        if cex is not None:
            return A4xStageResult("REFUTED", None, None, cex, elapsed_ms)
        return A4xStageResult("UNKNOWN", "a4x_refuted_without_cex", None, None, elapsed_ms)

    return A4xStageResult("UNKNOWN", res.reason, None, None, elapsed_ms)
