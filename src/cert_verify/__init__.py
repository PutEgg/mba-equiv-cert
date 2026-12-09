"""Standalone, zero-prover-import certificate verifiers for DIRECTIVE_04 J1.

STRICT ISOLATION INVARIANT:
  Modules inside `src/cert_verify/` import ONLY Python standard library modules and
  sibling modules within `src/cert_verify/`. Zero imports from `src.joint`, `src.automata`,
  `src.ir`, `src.parser`, `src.eval_ref`, `src.a4x_wrapper`, or `explore`.
"""

from __future__ import annotations

from src.cert_verify.common_parse import VerifyResult
from src.cert_verify.verify_cert import verify_certificate

__all__ = ["VerifyResult", "verify_certificate"]
