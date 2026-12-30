#!/usr/bin/env python3
"""Single-threaded JSONL CLI for the J1 joint non-SMT certified MBA verifier (DIRECTIVE_04 §3.6).

Input JSONL (stdin or --input):
  {"qid": "...", "obf": "...", "out": "...", "width": 64}
Output JSONL (stdout or --output):
  {"qid": "...", "verdict": "...", "reason": ..., "ms": ..., "stage": "...",
   "cert_type": ..., "cert_path": ..., ["counterexample": {...}]}
Timing includes expression parsing and runs strictly single-threaded.
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path
from typing import Optional, TextIO

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))

from src.joint.dispatcher import prove_joint_pair


def process_stream(
    fin: TextIO,
    fout: TextIO,
    timeout_s: float = 10.0,
    cert_dir: Optional[Path] = None,
    state_cap: int = 4096,
    alphabet_cap: int = 12,
    verify_certs: bool = False,
) -> int:
    verifier_fn = None
    if verify_certs:
        from tools.verify_cert_standalone import verify_cert_or_tree
        verifier_fn = verify_cert_or_tree

    count = 0
    for line in fin:
        s = line.strip()
        if not s:
            continue
        req = json.loads(s)
        qid = req["qid"]
        obf = req["obf"]
        out_expr = req["out"]
        width = int(req.get("width", 64))

        res = prove_joint_pair(
            obf=obf,
            out_expr=out_expr,
            w=width,
            timeout_s=timeout_s,
            qid=str(qid),
            cert_dir=cert_dir,
            emit_cert=(cert_dir is not None or verify_certs),
            state_cap=state_cap,
            alphabet_cap=alphabet_cap,
        )

        if verify_certs and res.verdict == "PROVED_EQUAL" and res.cert_obj is not None:
            assert verifier_fn is not None
            vr = verifier_fn(obf, out_expr, width, res.cert_obj)
            if not vr.ok:
                raise RuntimeError(f"Certificate verification FAILED on qid={qid}: {vr.error}")

        resp = {
            "qid": qid,
            "verdict": res.verdict,
            "reason": res.reason,
            "ms": res.elapsed_ms,
            "stage": res.stage,
            "cert_type": res.cert_type,
            "cert_path": res.cert_path,
        }
        if res.verdict == "REFUTED" and res.counterexample is not None:
            resp["counterexample"] = res.counterexample
        fout.write(json.dumps(resp, separators=(",", ":")) + "\n")
        fout.flush()
        count += 1
    return count


def main() -> int:
    ap = argparse.ArgumentParser(description="J1 joint non-SMT certified MBA equivalence CLI (single-threaded).")
    ap.add_argument("--input", "-i", type=str, default="-", help="Input JSONL path or '-' for stdin")
    ap.add_argument("--output", "-o", type=str, default="-", help="Output JSONL path or '-' for stdout")
    ap.add_argument("--cert-dir", type=str, default=None, help="Directory to persist JSON certificates")
    ap.add_argument("--timeout-s", type=float, default=10.0)
    ap.add_argument("--state-cap", type=int, default=4096)
    ap.add_argument("--alphabet-cap", type=int, default=12)
    ap.add_argument("--verify-certs", action="store_true", help="Independently verify emitted certificates")
    args = ap.parse_args()

    cdir = Path(args.cert_dir) if args.cert_dir else None
    fin = sys.stdin if args.input == "-" else open(args.input, "r", encoding="utf-8")
    fout = sys.stdout if args.output == "-" else open(args.output, "w", encoding="utf-8")
    try:
        process_stream(
            fin,
            fout,
            timeout_s=args.timeout_s,
            cert_dir=cdir,
            state_cap=args.state_cap,
            alphabet_cap=args.alphabet_cap,
            verify_certs=args.verify_certs,
        )
    finally:
        if args.input != "-":
            fin.close()
        if args.output != "-":
            fout.close()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
