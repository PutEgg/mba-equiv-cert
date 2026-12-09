#!/usr/bin/env python3
"""Unified standalone certificate verifier entry point (ZERO prover imports)."""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path
from typing import Any, Dict, Union

from src.cert_verify.common_parse import VerifyResult
from src.cert_verify.verify_a6 import verify_a6_certificate
from src.cert_verify.verify_rule1 import verify_rule1_certificate
from src.cert_verify.verify_rule2 import verify_rule2_certificate


def verify_certificate(
    obf: str,
    out_expr: str,
    width: int,
    cert_or_path: Union[Dict[str, Any], str, Path],
) -> VerifyResult:
    """Verify any J1 certificate (A6, Rule 1 syntactic/atom-simp, Rule 2 falling factorial)."""
    if isinstance(cert_or_path, (str, Path)):
        p = Path(cert_or_path)
        if not p.exists():
            return VerifyResult(False, f"Certificate file does not exist: {p}")
        try:
            cert = json.loads(p.read_text(encoding="utf-8"))
        except Exception as exc:
            return VerifyResult(False, f"Failed to parse JSON certificate: {exc}")
    elif isinstance(cert_or_path, dict):
        cert = cert_or_path
    else:
        return VerifyResult(False, "cert_or_path must be a dict or path")

    if not isinstance(cert, dict):
        return VerifyResult(False, "Certificate payload must be a JSON object")

    ct = cert.get("cert_type")
    if ct == "A6_CARRY_AUTOMATON_POTENTIAL":
        return verify_a6_certificate(obf, out_expr, width, cert)
    if ct in ("RULE1_SYNTACTIC_MINTERM_POLY", "RULE1_ATOM_SIMP_MINTERM_POLY"):
        return verify_rule1_certificate(obf, out_expr, width, cert)
    if ct == "RULE2_FALLING_FACTORIAL":
        return verify_rule2_certificate(obf, out_expr, width, cert)
    return VerifyResult(False, f"Unsupported or uncertified cert_type: {ct!r}")


def main() -> int:
    ap = argparse.ArgumentParser(description="Standalone J1 MBA certificate verifier (zero prover imports).")
    ap.add_argument("--obf", required=True)
    ap.add_argument("--out", required=True)
    ap.add_argument("--width", type=int, default=64)
    ap.add_argument("--cert", required=True, help="Path to JSON certificate file")
    args = ap.parse_args()
    res = verify_certificate(args.obf, args.out, args.width, args.cert)
    print(json.dumps({"ok": res.ok, "error": res.error}))
    return 0 if res.ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
