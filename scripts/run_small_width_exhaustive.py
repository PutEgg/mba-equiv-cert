#!/usr/bin/env python3
"""Small-width (w in {1, 2, 3, 4}, t <= 3) exhaustive truth-table oracle evaluation
for the standalone Python and Node.js certificate checkers (>= 100,000 cases).

Every case accepted by either checker is independently checked by exhaustive evaluation
over all 2^(w * t) input assignments using `src.parser.parse_pair` and
`src.eval_ref.eval_dag_scalar` without consulting the certificate format specification.
"""

from __future__ import annotations

import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor, ThreadPoolExecutor
import copy
import datetime
import hashlib
import itertools
import json
import multiprocessing as mp
import os
from pathlib import Path
import random
import subprocess
import sys
import tempfile
import time
from typing import Any, Dict, List, Optional, Sequence, Tuple

os.environ["RAYON_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"

ROOT = Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from scripts.run_j1_eval import (
    _random_tamper_cert,
    tamper_in_range_state_swaps,
    tamper_paired_const_and_u00,
)
from src.eval_ref import eval_dag_scalar
from src.joint.dispatcher import prove_joint_pair
from src.parser import parse_pair

PY_TCB = ROOT / "tools" / "verify_cert_standalone.py"
MJS_TCB = ROOT / "tools" / "verify_cert_standalone.mjs"
SPEC_DOC = ROOT / "docs" / "CERTIFICATE_FORMAT.md"
OUT_JSON = ROOT / "results" / "d06" / "d06d_a7_small_width_exhaustive.json"


def _sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        while True:
            blk = f.read(1 << 20)
            if not blk:
                break
            h.update(blk)
    return h.hexdigest()


def exhaustively_equal(e1: str, e2: str, w: int) -> Tuple[bool, Optional[Dict[str, int]], int]:
    """Compare e1 and e2 on all 2^(w * t) assignments via parse_pair + eval_dag_scalar."""
    d1, d2, names = parse_pair(e1, e2)
    t = len(names)
    domain = range(1 << w)
    pts = 0
    for env in itertools.product(domain, repeat=t):
        pts += 1
        if eval_dag_scalar(d1, env, w) != eval_dag_scalar(d2, env, w):
            return False, {nm: val for nm, val in zip(names, env)}, pts
    return True, None, pts


def _fmt_lit(val: int, rng: random.Random) -> str:
    if val < 0:
        inner = _fmt_lit(-val, rng)
        return f"(-{inner})"
    if rng.random() < 0.3:
        return hex(val)
    return str(val)


def _gen_const_lit(w: int, rng: random.Random) -> str:
    two_w = 1 << w
    pool = [
        0,
        1,
        2,
        max(0, w - 1),
        w,
        max(0, two_w - 2),
        two_w - 1,
        two_w,
        two_w + 1,
        two_w + 3,
        1 << (2 * w),
        -1,
        -2,
        -two_w,
        -(two_w + 1),
    ]
    return _fmt_lit(rng.choice(pool), rng)


def _gen_shift_const_expr(w: int, rng: random.Random, target_band: Optional[str] = None) -> str:
    """Generate a constant shift subexpression covering literals, +, -, <<, and nesting."""
    two_w = 1 << w
    if target_band == "lt_w":
        v = rng.randint(0, w - 1)
    elif target_band == "w_to_2w":
        v = rng.randint(w, two_w - 1)
    elif target_band == "ge_2w":
        # Values >= 2^w whose mod-2^w residue lies in [0, w-1] expose exact-Z vs w-bit shift divergence.
        rem = rng.randint(0, w - 1)
        mult = rng.choice([1, 2])
        v = mult * two_w + rem
    else:
        r = rng.random()
        if r < 0.50:
            v = rng.randint(0, w - 1)
        elif r < 0.80:
            v = rng.randint(w, two_w - 1)
        elif r < 0.95:
            v = two_w + rng.randint(0, w - 1)
        else:
            v = -rng.randint(1, 3)

    style = rng.randint(0, 5)
    if style == 0 or v < 0:
        return _fmt_lit(v, rng)
    if style == 1:
        a = rng.randint(0, max(0, v))
        b = v - a
        return f"({_fmt_lit(a, rng)} + {_fmt_lit(b, rng)})"
    if style == 2:
        delta = rng.randint(1, two_w)
        return f"({_fmt_lit(v + delta, rng)} - {_fmt_lit(delta, rng)})"
    if style == 3 and v > 0 and (v & (v - 1)) == 0:
        sh = v.bit_length() - 1
        if sh >= 2 and rng.random() < 0.5:
            s1 = sh // 2
            s2 = sh - s1
            return f"((1 << {s1}) << {s2})"
        return f"(1 << {_fmt_lit(sh, rng)})"
    if style == 4:
        # Nested (+, -, <<) constant subexpression evaluating to v
        k = rng.randint(0, min(w, 3))
        base = 1 << k
        diff = v - base
        if diff >= 0:
            return f"((1 << {k}) + ({_fmt_lit(diff + 1, rng)} - 1))"
        return f"((1 << {k}) - {_fmt_lit(-diff, rng)})"
    a = rng.randint(0, max(0, v))
    b = rng.randint(0, 3)
    c = v - a + b
    return f"(({_fmt_lit(a, rng)} + {_fmt_lit(c, rng)}) - {_fmt_lit(b, rng)})"


def _gen_pow_exp_expr(rng: random.Random, max_e: int = 4) -> Tuple[str, int]:
    """Generate an integer exponent subexpression over {CONST, NEG, NOT, ADD, SUB, MUL, **}."""
    e = rng.randint(0, max_e)
    style = rng.randint(0, 4)
    if style == 0:
        return str(e), e
    if style == 1:
        a = rng.randint(0, e)
        return f"({a} + {e - a})", e
    if style == 2:
        d = rng.randint(1, 4)
        return f"({e + d} - {d})", e
    if style == 3 and e == 4:
        return "(2 ** (1 + 1))", 4
    return f"((1 + {e}) - 1)", e


def _gen_mba_expr(w: int, vars_seq: Sequence[str], rng: random.Random, depth: int = 0) -> str:
    if depth >= 2 or (depth >= 1 and rng.random() < 0.42):
        if vars_seq and rng.random() < 0.72:
            v = rng.choice(vars_seq)
            if rng.random() < 0.18:
                return f"(~{v})"
            if rng.random() < 0.18:
                return f"(-{v})"
            return v
        return _gen_const_lit(w, rng)

    choice = rng.random()
    if choice < 0.24:
        # Arithmetic operator
        op = rng.choice(["+", "-", "*"])
        l = _gen_mba_expr(w, vars_seq, rng, depth + 1)
        if op == "*" and rng.random() < 0.55:
            r = _gen_const_lit(w, rng)
        else:
            r = _gen_mba_expr(w, vars_seq, rng, depth + 1)
        return f"({l} {op} {r})"
    if choice < 0.50:
        # Arithmetic nested inside bitwise
        bop = rng.choice(["&", "|", "^"])
        a1 = _gen_mba_expr(w, vars_seq, rng, depth + 1)
        a2 = _gen_mba_expr(w, vars_seq, rng, depth + 1)
        if rng.random() < 0.5 and vars_seq:
            c = _gen_const_lit(w, rng)
            a1 = f"({a1} + {c})"
        return f"({a1} {bop} {a2})"
    if choice < 0.72:
        # Shift with constant subexpression RHS
        base = _gen_mba_expr(w, vars_seq, rng, depth + 1)
        sh_s = _gen_shift_const_expr(w, rng)
        return f"({base} << {sh_s})"
    if choice < 0.88:
        # Exponentiation (including nested ** and constant-subexpression exponent)
        base = _gen_mba_expr(w, vars_seq, rng, depth + 1)
        exp_s, _ = _gen_pow_exp_expr(rng, max_e=3)
        if depth == 0 and rng.random() < 0.35:
            exp_s2, _ = _gen_pow_exp_expr(rng, max_e=2)
            return f"(({base} ** {exp_s}) ** {exp_s2})"
        return f"({base} ** {exp_s})"
    uop = rng.choice(["~", "-"])
    sub = _gen_mba_expr(w, vars_seq, rng, depth + 1)
    return f"({uop}{sub})"


def _gen_structured_candidate_pair(w: int, vars_seq: Sequence[str], rng: random.Random) -> Tuple[str, str]:
    """Sample a candidate pair (obf, out) spanning all 4 certificate schemas and shift/exponent forms."""
    arm = rng.randint(0, 6)
    a = _gen_mba_expr(w, vars_seq, rng, depth=1)
    b = _gen_mba_expr(w, vars_seq, rng, depth=1)
    z = rng.choice(vars_seq) if vars_seq else "1"

    if arm == 0:
        # Linear / nested bitwise-arithmetic MBA identity (A6)
        kind = rng.randint(0, 3)
        if kind == 0:
            sh = _gen_shift_const_expr(w, rng, "lt_w")
            return f"((({a} ^ {b}) + 2 * ({a} & {b})) << {sh})", f"(({a} + {b}) << {sh})"
        if kind == 1:
            return f"(({a} & {z}) + ({a} & (~{z})))", a
        if kind == 2:
            c = _gen_const_lit(w, rng)
            return f"(({a} | {b}) + ({a} & {b}) + {c})", f"({a} + {b} + {c})"
        sh_hi = _gen_shift_const_expr(w, rng, "w_to_2w")
        return f"({a} + ({b} << {sh_hi}))", a

    if arm == 1:
        # Syntactic outer polynomial over pure-Boolean / opaque bitwise subtrees (Rule 1 syntactic)
        v0 = vars_seq[0] if vars_seq else "1"
        v1 = vars_seq[1] if len(vars_seq) >= 2 else v0
        if rng.random() < 0.5:
            return f"(({v0} & {v1}) * ({v0} | {v1}) + ({v0} & (~{v1})) * ((~{v0}) & {v1}))", f"({v0} * {v1})"
        op_sub = f"(({v0} + { _gen_const_lit(w, rng) }) & {v1})"
        return f"(({op_sub} + ({v0} ^ {v1})) - {op_sub})", f"(({v0} | {v1}) - ({v0} & {v1}))"

    if arm == 2:
        # Inner carry-automaton simplified bitwise atom inside outer multiplication (Rule 1 atom-simp)
        v0 = vars_seq[0] if vars_seq else "1"
        v1 = vars_seq[1] if len(vars_seq) >= 2 else v0
        return (
            f"((((( {v0} ^ {v1} ) + 2 * ( {v0} & {v1} ) - {v0} - {v1}) | {v0})) * {z})",
            f"({v0} * {z})",
        )

    if arm == 3:
        # Polynomial / falling-factorial identity with nested ** and constant-subexpression exponents (Rule 2)
        v0 = vars_seq[0] if vars_seq else "1"
        exp2, _ = _gen_pow_exp_expr(rng, max_e=2)
        if w == 1:
            return f"(({v0} ** (1 + 1)) + {a})", f"({v0} + {a})"
        if w == 2:
            return f"((2 * (({v0} ** (3 - 1)) - {v0})) + {v0})", v0
        coeff = 1 << (w - 1)
        if rng.random() < 0.5:
            return f"(({_fmt_lit(coeff, rng)} * ({v0} * ({v0} - 1))) + ({v0} ** {exp2}))", f"({v0} ** {exp2})"
        return f"((({v0} + 1) ** (1 + 1)) - (({v0} ** 2) + (2 * {v0})))", "1"

    if arm == 4:
        # Shift boundary exploration across [0, w-1], [w, 2^w-1], and >= 2^w with composite constant shifts
        band = rng.choice(["lt_w", "w_to_2w", "ge_2w"])
        sh_expr = _gen_shift_const_expr(w, rng, band)
        if band == "lt_w":
            # Compare x << sh against x * 2^sh using independent parse
            return f"({a} << {sh_expr})", f"({a} << ({sh_expr} + 0))"
        # For band in {"w_to_2w", "ge_2w"}, test against 0 (or a + (b << sh) vs a):
        # if sh >= 2^w, the prover's exact-Z shift evaluator treats (b << sh) as 0 and emits a certificate!
        if rng.random() < 0.5:
            return f"({a} << {sh_expr})", "0"
        return f"({a} + ({b} << {sh_expr}))", a

    if arm == 5:
        # Purely independent random pair from the grammar
        return _gen_mba_expr(w, vars_seq, rng, depth=0), _gen_mba_expr(w, vars_seq, rng, depth=0)

    # Nested ** identity
    v0 = vars_seq[0] if vars_seq else "1"
    return f"(({v0} ** (1 + 1)) ** (3 - 1))", f"(({v0} ** 2) * ({v0} ** (1 + 1)))"


def _mutate_to_nonequal_expr(
    obf: str,
    out: str,
    w: int,
    vars_seq: Sequence[str],
    rng: random.Random,
) -> Tuple[str, str]:
    """Replace one side so `(new_obf, new_out)` is strictly non-equal under `eval_ref`."""
    side = rng.randint(0, 1)
    base = obf if side == 0 else out
    other = out if side == 0 else obf

    candidates = [
        f"({base} + 1)",
        f"({base} ^ 1)",
        f"(~({base}))",
        f"({base} + {_fmt_lit((1 << (w - 1)), rng)})",
    ]
    if vars_seq:
        v0 = rng.choice(vars_seq)
        sh_ge = _gen_shift_const_expr(w, rng, "ge_2w")
        candidates.append(f"({base} + ({v0} << {sh_ge}))")
        candidates.append(_gen_mba_expr(w, vars_seq, rng, depth=0))
    rng.shuffle(candidates)

    for cand in candidates:
        m_obf, m_out = (cand, other) if side == 0 else (other, cand)
        try:
            eq, _, _ = exhaustively_equal(m_obf, m_out, w)
            if not eq:
                return m_obf, m_out
        except Exception:
            continue

    # Guaranteed fallback: compare `other` against `other + 1` (never equal mod 2^w for any w >= 1)
    m_obf, m_out = (f"(({other}) + 1)", other) if side == 0 else (other, f"(({other}) + 1)")
    eq, _, _ = exhaustively_equal(m_obf, m_out, w)
    assert not eq
    return m_obf, m_out


def _mutate_cert_deep(cert: Dict[str, Any], w: int, rng: random.Random) -> Dict[str, Any]:
    """Mutate certificate fields across all 4 certificate schemas."""
    choice = rng.random()
    if choice < 0.20:
        swaps = tamper_in_range_state_swaps(cert, rng)
        if swaps:
            return swaps[rng.randrange(len(swaps))][1]
    if choice < 0.35:
        pc = tamper_paired_const_and_u00(cert)
        if pc is not None:
            return pc
    if choice < 0.80:
        return _random_tamper_cert(cert, rng)

    tc = copy.deepcopy(cert)
    ctype = tc.get("cert_type")
    if ctype == "A6_CARRY_AUTOMATON_POTENTIAL":
        sub = rng.randint(0, 2)
        if sub == 0 and tc.get("dag1", {}).get("nodes"):
            tc["dag1"]["nodes"][0]["id"] = 2_000_000
        elif sub == 1:
            tc["diff_weighted"]["K"] = (int(tc["diff_weighted"]["K"]) + 1) & ((1 << w) - 1)
        else:
            tc["width"] = w + 1
    elif ctype in ("RULE1_SYNTACTIC_MINTERM_POLY", "RULE1_ATOM_SIMP_MINTERM_POLY"):
        if rng.random() < 0.5:
            tc["expanded_poly"] = [[[0], 1]]
        elif tc.get("minterm_basis"):
            tc["minterm_basis"] = tc["minterm_basis"][:-1]
        else:
            tc["width"] = w + 1
    elif ctype == "RULE2_FALLING_FACTORIAL":
        if tc.get("ff_terms"):
            tc["ff_terms"][0]["v2_sum"] = w - 1
        elif tc.get("monomial_poly"):
            tc["monomial_poly"][0]["coeff"] = 1
        else:
            tc["monomial_poly"] = [{"exps": [2049] + [0] * max(0, len(tc.get("var_names", [])) - 1), "coeff": 1}]
    return tc


def _generate_chunk_v2(params: Tuple[int, int, int, int, int]) -> List[Dict[str, Any]]:
    chunk_id, chunk_seed, n_s1, n_s2, n_s3 = params
    rng = random.Random(chunk_seed)
    var_universe = ("x", "y", "z")

    s1_pool: List[Tuple[int, Tuple[str, ...], str, str, Dict[str, Any]]] = []
    cases: List[Dict[str, Any]] = []

    attempts = 0
    while len(s1_pool) < n_s1:
        attempts += 1
        w = rng.choice((1, 2, 3, 4))
        t = rng.choice((1, 2, 3)) if rng.random() < 0.92 else 0
        vseq = var_universe[:t]
        obf, out = _gen_structured_candidate_pair(w, vseq, rng)
        try:
            res = prove_joint_pair(obf, out, w=w, timeout_s=0.5, emit_cert=True)
        except Exception:
            continue
        if res.verdict == "PROVED_EQUAL" and res.cert_obj is not None:
            idx = len(s1_pool)
            s1_pool.append((w, vseq, obf, out, res.cert_obj))
            cases.append(
                {
                    "id": f"c{chunk_id}_s1_{idx}",
                    "source": "prover_certified",
                    "width": w,
                    "obf": obf,
                    "out": out,
                    "cert": res.cert_obj,
                }
            )

    for j in range(n_s2):
        w, vseq, obf, out, cert = s1_pool[j % len(s1_pool)]
        m_obf, m_out = _mutate_to_nonequal_expr(obf, out, w, vseq, rng)
        cases.append(
            {
                "id": f"c{chunk_id}_s2_{j}",
                "source": "mutated_expression",
                "width": w,
                "obf": m_obf,
                "out": m_out,
                "cert": cert,
            }
        )

    for k in range(n_s3):
        w, vseq, obf, out, cert = s1_pool[(k * 7 + 3) % len(s1_pool)]
        if k % 2 == 1:
            use_obf, use_out = _mutate_to_nonequal_expr(obf, out, w, vseq, rng)
        else:
            use_obf, use_out = obf, out
        t_cert = _mutate_cert_deep(cert, w, rng)
        cases.append(
            {
                "id": f"c{chunk_id}_s3_{k}",
                "source": "mutated_certificate_field",
                "width": w,
                "obf": use_obf,
                "out": use_out,
                "cert": t_cert,
            }
        )

    return cases


class _ResilientBatchProc:
    """Persistent `--batch-jsonl -` checker pipe that recovers cleanly if a pre-fix checker crashes."""

    def __init__(self, cmd: List[str]) -> None:
        self.cmd = cmd
        self.proc: Optional[subprocess.Popen[str]] = None
        self._start()

    def _start(self) -> None:
        env = dict(os.environ)
        env["PYTHONUNBUFFERED"] = "1"
        self.proc = subprocess.Popen(
            self.cmd,
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            encoding="utf-8",
            bufsize=1,
            env=env,
        )

    def check_line(self, line: str) -> Tuple[str, Optional[str]]:
        if self.proc is None or self.proc.poll() is not None:
            self._start()
        assert self.proc is not None and self.proc.stdin is not None and self.proc.stdout is not None
        try:
            self.proc.stdin.write(line + "\n")
            self.proc.stdin.flush()
            out_ln = self.proc.stdout.readline()
            if not out_ln:
                self.close()
                return "CRASH", "EOF on checker stdout"
            resp = json.loads(out_ln)
            if resp.get("ok") is True:
                return "ACCEPT", None
            return "REJECT", str(resp.get("error"))
        except Exception as exc:
            self.close()
            return "CRASH", f"{type(exc).__name__}: {exc}"

    def close(self) -> None:
        if self.proc is None:
            return
        if self.proc.stdin:
            try:
                self.proc.stdin.close()
            except Exception:
                pass
        try:
            self.proc.wait(timeout=5.0)
        except Exception:
            self.proc.kill()
            self.proc.wait()
        self.proc = None


def _eval_case_chunk_on_checkers(
    cases: List[Dict[str, Any]],
    py_script: Path,
    mjs_script: Optional[Path],
) -> Dict[str, Any]:
    py_proc = _ResilientBatchProc([sys.executable, str(py_script), "--batch-jsonl", "-"])
    mjs_proc = _ResilientBatchProc(["node", str(mjs_script), "--batch-jsonl", "-"]) if mjs_script is not None else None

    by_source_total: Counter[str] = Counter()
    by_source_py_acc: Counter[str] = Counter()
    by_source_mjs_acc: Counter[str] = Counter()
    by_source_either_acc: Counter[str] = Counter()
    by_cert_type_acc: Counter[str] = Counter()
    by_width_total: Counter[str] = Counter()
    py_crashes = 0
    mjs_crashes = 0
    divergences = 0
    divergence_samples: List[Dict[str, Any]] = []
    oracle_checked = 0
    oracle_points_evaluated = 0
    forgeries = 0
    forgery_samples: List[Dict[str, Any]] = []

    try:
        for c in cases:
            src = c["source"]
            w = int(c["width"])
            by_source_total[src] += 1
            by_width_total[str(w)] += 1
            line = json.dumps(
                {"id": c["id"], "obf": c["obf"], "out": c["out"], "width": w, "cert": c["cert"]},
                separators=(",", ":"),
            )
            pv, perr = py_proc.check_line(line)
            if pv == "CRASH":
                py_crashes += 1

            if mjs_proc is not None:
                mv, merr = mjs_proc.check_line(line)
                if mv == "CRASH":
                    mjs_crashes += 1
                if pv != mv:
                    divergences += 1
                    if len(divergence_samples) < 15:
                        divergence_samples.append(
                            {
                                "id": c["id"],
                                "source": src,
                                "width": w,
                                "obf": c["obf"],
                                "out": c["out"],
                                "py": pv,
                                "py_err": perr,
                                "mjs": mv,
                                "mjs_err": merr,
                            }
                        )
            else:
                mv, merr = pv, perr

            if pv == "ACCEPT":
                by_source_py_acc[src] += 1
            if mv == "ACCEPT":
                by_source_mjs_acc[src] += 1

            if pv == "ACCEPT" or mv == "ACCEPT":
                by_source_either_acc[src] += 1
                by_cert_type_acc[str(c["cert"].get("cert_type", "UNKNOWN"))] += 1
                oracle_checked += 1
                eq, cex, pts = exhaustively_equal(c["obf"], c["out"], w)
                oracle_points_evaluated += pts
                if not eq:
                    forgeries += 1
                    if len(forgery_samples) < 15:
                        forgery_samples.append(
                            {
                                "id": c["id"],
                                "source": src,
                                "width": w,
                                "cert_type": str(c["cert"].get("cert_type")),
                                "obf": c["obf"],
                                "out": c["out"],
                                "py": pv,
                                "mjs": mv,
                                "counterexample": cex,
                            }
                        )
    finally:
        py_proc.close()
        if mjs_proc is not None:
            mjs_proc.close()

    return {
        "total": len(cases),
        "by_source_total": dict(by_source_total),
        "by_source_py_accepted": dict(by_source_py_acc),
        "by_source_mjs_accepted": dict(by_source_mjs_acc),
        "by_source_either_accepted": dict(by_source_either_acc),
        "accepted_by_cert_type": dict(by_cert_type_acc),
        "by_width_total": dict(by_width_total),
        "py_crashes": py_crashes,
        "mjs_crashes": mjs_crashes,
        "divergences": divergences,
        "divergence_samples": divergence_samples,
        "exhaustive_oracle_checked": oracle_checked,
        "exhaustive_truth_table_points": oracle_points_evaluated,
        "accepted_nonequal_forgeries": forgeries,
        "forgery_samples": forgery_samples,
    }


def evaluate_cases_parallel(
    all_chunks: List[List[Dict[str, Any]]],
    py_script: Path,
    mjs_script: Optional[Path],
    workers: int,
) -> Dict[str, Any]:
    t0 = time.perf_counter()
    with ThreadPoolExecutor(max_workers=workers) as ex:
        futs = [ex.submit(_eval_case_chunk_on_checkers, ch, py_script, mjs_script) for ch in all_chunks]
        part_results = [f.result() for f in futs]

    tot = 0
    by_src_tot: Counter[str] = Counter()
    by_src_py: Counter[str] = Counter()
    by_src_mjs: Counter[str] = Counter()
    by_src_either: Counter[str] = Counter()
    by_ct: Counter[str] = Counter()
    by_w: Counter[str] = Counter()
    py_cr = 0
    mjs_cr = 0
    div = 0
    div_samples: List[Dict[str, Any]] = []
    ora_chk = 0
    ora_pts = 0
    forg = 0
    forg_samples: List[Dict[str, Any]] = []

    for pr in part_results:
        tot += pr["total"]
        by_src_tot.update(pr["by_source_total"])
        by_src_py.update(pr["by_source_py_accepted"])
        by_src_mjs.update(pr["by_source_mjs_accepted"])
        by_src_either.update(pr["by_source_either_accepted"])
        by_ct.update(pr["accepted_by_cert_type"])
        by_w.update(pr["by_width_total"])
        py_cr += pr["py_crashes"]
        mjs_cr += pr["mjs_crashes"]
        div += pr["divergences"]
        for ds in pr["divergence_samples"]:
            if len(div_samples) < 15:
                div_samples.append(ds)
        ora_chk += pr["exhaustive_oracle_checked"]
        ora_pts += pr["exhaustive_truth_table_points"]
        forg += pr["accepted_nonequal_forgeries"]
        for fs in pr["forgery_samples"]:
            if len(forg_samples) < 15:
                forg_samples.append(fs)

    return {
        "elapsed_s": round(time.perf_counter() - t0, 2),
        "total_cases": tot,
        "by_source_total": dict(sorted(by_src_tot.items())),
        "by_source_python_accepted": dict(sorted(by_src_py.items())),
        "by_source_nodejs_accepted": dict(sorted(by_src_mjs.items())),
        "by_source_either_accepted": dict(sorted(by_src_either.items())),
        "accepted_by_cert_type": dict(sorted(by_ct.items())),
        "by_width_total": dict(sorted(by_w.items())),
        "python_accepted_total": sum(by_src_py.values()),
        "nodejs_accepted_total": sum(by_src_mjs.values()),
        "either_accepted_total": sum(by_src_either.values()),
        "exhaustive_oracle_pairs_checked": ora_chk,
        "exhaustive_truth_table_points_evaluated": ora_pts,
        "python_crash_count": py_cr,
        "nodejs_crash_count": mjs_cr,
        "divergence_count": div,
        "divergence_samples": div_samples,
        "accepted_nonequal_forgery_count": forg,
        "forgery_samples": forg_samples,
    }


def generate_small_width_chunks(seed: int, total_cases: int, workers: int) -> List[List[Dict[str, Any]]]:
    n_chunks = max(1, workers * 2)
    per_source = total_cases // 3
    rem = total_cases - 3 * per_source

    chunk_params: List[Tuple[int, int, int, int, int]] = []
    for cid in range(n_chunks):
        s1 = per_source // n_chunks + (1 if cid < (per_source % n_chunks) else 0)
        s2 = per_source // n_chunks + (1 if cid < (per_source % n_chunks) else 0)
        s3_tot = per_source + rem
        s3 = s3_tot // n_chunks + (1 if cid < (s3_tot % n_chunks) else 0)
        chunk_params.append((cid, seed + cid * 100_003, s1, s2, s3))

    ctx = mp.get_context("spawn")
    with ProcessPoolExecutor(max_workers=workers, mp_context=ctx) as ex:
        chunks = list(ex.map(_generate_chunk_v2, chunk_params))
    return chunks


def main() -> int:
    ap = argparse.ArgumentParser(description="Run >=100,000 small-width exhaustive oracle checks.")
    ap.add_argument("--seed", type=int, default=20261207)
    ap.add_argument("--total-cases", type=int, default=105000)
    ap.add_argument("--workers", type=int, default=8)
    ap.add_argument(
        "--also-run-git-ref",
        type=str,
        default=None,
        help="Optional git ref of pre-fix checkers to confirm autonomous F2 discovery with the same seed.",
    )
    ap.add_argument("--require-clean-git", action="store_true")
    ap.add_argument("--out-json", type=str, default=str(OUT_JSON))
    args = ap.parse_args()

    head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    dirty = bool(subprocess.check_output(["git", "status", "--porcelain"], cwd=ROOT, text=True).strip())
    if args.require_clean_git and dirty:
        raise RuntimeError("Working tree is dirty; commit before running with --require-clean-git.")

    t0 = time.perf_counter()
    print(f"Generating {args.total_cases} small-width (w in 1..4, t <= 3) cases (seed={args.seed})...", flush=True)
    chunks = generate_small_width_chunks(args.seed, args.total_cases, args.workers)
    gen_s = round(time.perf_counter() - t0, 2)
    actual_total = sum(len(c) for c in chunks)
    print(f"Generated {actual_total} cases in {gen_s}s.", flush=True)

    pre_fix_eval: Optional[Dict[str, Any]] = None
    if args.also_run_git_ref:
        ref_sha = subprocess.check_output(
            ["git", "rev-parse", f"{args.also_run_git_ref}^{{commit}}"], cwd=ROOT, text=True
        ).strip()
        print(f"Evaluating identical seed cases on pre-fix checkers ({ref_sha[:12]})...", flush=True)
        with tempfile.TemporaryDirectory(prefix="prefix_checkers_") as tmp_s:
            tmp_d = Path(tmp_s)
            pre_py = tmp_d / "verify_cert_standalone.py"
            pre_mjs = tmp_d / "verify_cert_standalone.mjs"
            pre_py.write_bytes(
                subprocess.check_output(["git", "show", f"{ref_sha}:tools/verify_cert_standalone.py"], cwd=ROOT)
            )
            pre_mjs.write_bytes(
                subprocess.check_output(["git", "show", f"{ref_sha}:tools/verify_cert_standalone.mjs"], cwd=ROOT)
            )
            pre_res = evaluate_cases_parallel(chunks, pre_py, pre_mjs, args.workers)
            pre_res["pre_fix_commit"] = ref_sha
            pre_res["pre_fix_py_sha256"] = _sha256_file(pre_py)
            pre_res["pre_fix_mjs_sha256"] = _sha256_file(pre_mjs)
            pre_fix_eval = pre_res
        print(
            f"  [pre-fix] accepted_either={pre_fix_eval['either_accepted_total']}, "
            f"forgeries_found={pre_fix_eval['accepted_nonequal_forgery_count']}, "
            f"divergences={pre_fix_eval['divergence_count']}",
            flush=True,
        )
        if pre_fix_eval["accepted_nonequal_forgery_count"] == 0:
            raise RuntimeError(
                "Pre-fix evaluation found 0 forgeries; generator failed to autonomously discover F2!"
            )

    print("Evaluating cases on current standalone Python and Node.js checkers...", flush=True)
    post_res = evaluate_cases_parallel(chunks, PY_TCB, MJS_TCB, args.workers)
    print(
        f"  [post-fix] total={post_res['total_cases']}, accepted_either={post_res['either_accepted_total']}, "
        f"oracle_checked={post_res['exhaustive_oracle_pairs_checked']}, "
        f"forgeries={post_res['accepted_nonequal_forgery_count']}, "
        f"divergences={post_res['divergence_count']}, "
        f"crashes=({post_res['python_crash_count']},{post_res['nodejs_crash_count']})",
        flush=True,
    )

    all_pass = (
        post_res["total_cases"] == args.total_cases
        and post_res["accepted_nonequal_forgery_count"] == 0
        and post_res["divergence_count"] == 0
        and post_res["python_crash_count"] == 0
        and post_res["nodejs_crash_count"] == 0
        and post_res["exhaustive_oracle_pairs_checked"] == post_res["either_accepted_total"]
        and (pre_fix_eval is None or pre_fix_eval["accepted_nonequal_forgery_count"] > 0)
    )

    out_doc: Dict[str, Any] = {
        "provenance": {
            "git_head": head,
            "git_dirty": dirty,
            "seed": args.seed,
            "generation_elapsed_s": gen_s,
            "total_elapsed_s": round(time.perf_counter() - t0, 2),
            "generated_at_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(timespec="seconds"),
            "spec_sha256": _sha256_file(SPEC_DOC),
            "py_tcb_sha256": _sha256_file(PY_TCB),
            "mjs_tcb_sha256": _sha256_file(MJS_TCB),
            "script_sha256": _sha256_file(Path(__file__).resolve()),
        },
        "post_fix_evaluation": post_res,
        "all_checks_passed": all_pass,
    }
    if pre_fix_eval is not None:
        out_doc["pre_fix_same_seed_discovery"] = pre_fix_eval

    out_p = Path(args.out_json)
    out_p.parent.mkdir(parents=True, exist_ok=True)
    out_p.write_text(json.dumps(out_doc, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    return 0 if all_pass else 1


if __name__ == "__main__":
    raise SystemExit(main())
