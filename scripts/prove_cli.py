#!/usr/bin/env python3
"""Single-threaded JSONL CLI for the frozen carry-automaton equivalence prover (A6).

Input JSONL (stdin or --input): {"qid": ..., "obf": "...", "out": "...", "width": 64}
Output JSONL (stdout or --output): {"qid": ..., "verdict": "...", "reason": ..., "ms": ..., "counterexample": ...}
Timing includes expression parsing and runs single-threaded.
"""

from __future__ import annotations

import argparse
import json
import sys
import time
from pathlib import Path
from typing import TextIO

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))

from src.automata import make_arm_config, prove_equiv
from src.parser import ParseError, parse_pair


def process_stream(
    fin: TextIO,
    fout: TextIO,
    arm: str = "A6",
    state_cap: int = 4096,
    alphabet_cap: int = 12,
    timeout_s: float = 10.0,
) -> int:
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

        t0 = time.perf_counter()
        try:
            d1, d2, _ = parse_pair(obf, out_expr)
        except ParseError as exc:
            ms = round((time.perf_counter() - t0) * 1000.0, 3)
            resp = {
                "qid": qid,
                "verdict": "UNKNOWN",
                "reason": f"parse_error:{str(exc)[:100]}",
                "ms": ms,
            }
            fout.write(json.dumps(resp, separators=(",", ":")) + "\n")
            fout.flush()
            count += 1
            continue

        cfg = make_arm_config(
            arm,
            w=width,
            state_cap=state_cap,
            alphabet_cap=alphabet_cap,
            timeout_s=timeout_s,
        )
        res = prove_equiv(d1, d2, cfg)
        total_ms = round((time.perf_counter() - t0) * 1000.0, 3)
        resp = {
            "qid": qid,
            "verdict": res.verdict,
            "reason": res.reason,
            "ms": total_ms,
        }
        if res.verdict == "REFUTED" and res.counterexample is not None:
            resp["counterexample"] = res.counterexample
        fout.write(json.dumps(resp, separators=(",", ":")) + "\n")
        fout.flush()
        count += 1
    return count


def main() -> int:
    ap = argparse.ArgumentParser(description="Carry-automaton equivalence prover JSONL CLI (single-threaded).")
    ap.add_argument("--input", "-i", type=str, default="-", help="Input JSONL path or '-' for stdin")
    ap.add_argument("--output", "-o", type=str, default="-", help="Output JSONL path or '-' for stdout")
    ap.add_argument("--arm", choices=["A3", "A4", "A5", "A6"], default="A6")
    ap.add_argument("--state-cap", type=int, default=4096)
    ap.add_argument("--alphabet-cap", type=int, default=12)
    ap.add_argument("--timeout-s", type=float, default=10.0)
    args = ap.parse_args()

    fin = sys.stdin if args.input == "-" else open(args.input, "r", encoding="utf-8")
    fout = sys.stdout if args.output == "-" else open(args.output, "w", encoding="utf-8")
    try:
        process_stream(
            fin,
            fout,
            arm=args.arm,
            state_cap=args.state_cap,
            alphabet_cap=args.alphabet_cap,
            timeout_s=args.timeout_s,
        )
    finally:
        if args.input != "-":
            fin.close()
        if args.output != "-":
            fout.close()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
