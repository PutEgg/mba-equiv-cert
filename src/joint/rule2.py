"""Certifying Rule 2 prover (multivariate falling-factorial zero test over Z / 2^w Z) for DIRECTIVE_04 J1.

Formalization upgrades per DIRECTIVE_04 §3.2 & §3.3:
  - Operates directly on ExprDAG (no ast.unparse string roundtrip, handles ** and arbitrary width w).
  - Lowers bitwise NOT directly inside DAG->polynomial conversion via ~u = -u - 1 (mod 2^w).
  - Rejects negative constant shift amounts (SHL with shift < 0) cleanly with UNKNOWN.
  - Emits complete unpruned mod-2^w power-monomial polynomial AND falling-factorial coefficients
    with v_2(c_d), [v_2(d_i!)], and v_2(c_d) + sum_i v_2(d_i!) >= w for independent verification.
  - On REFUTED, constructs a deterministic exact counterexample from a coordinate-wise minimal
    violating multi-index d (verified via eval_dag_scalar, with 10k-probe fallback).
"""

from __future__ import annotations

import math
import time
from dataclasses import dataclass
from functools import lru_cache
from typing import Any, Dict, List, Optional, Tuple

from src.ir import ExprDAG, align_var_names
from src.joint.common import (
    confirm_counterexample,
    eval_const_z,
    find_counterexample_probes,
    has_negative_const_shift,
    is_pure_poly_dag,
)

ExpPoly = Dict[Tuple[int, ...], int]


@dataclass
class Rule2Result:
    verdict: str  # "PROVED_EQUAL", "REFUTED", "NOT_PURE_POLY", "UNKNOWN"
    reason: Optional[str]
    cert_type: Optional[str] = None
    cert_obj: Optional[Dict[str, Any]] = None
    counterexample: Optional[Dict[str, int]] = None
    elapsed_ms: float = 0.0


class _Rule2CapError(Exception):
    pass


def v2_int(n: int) -> int:
    assert n != 0
    a = abs(n)
    return (a & -a).bit_length() - 1


def v2_fact(k: int) -> int:
    assert k >= 0
    return k - k.bit_count()


@lru_cache(maxsize=256)
def _stirling2_row(n: int) -> Tuple[int, ...]:
    if n == 0:
        return (1,)
    prev = _stirling2_row(n - 1)
    cur = [0] * (n + 1)
    for k in range(1, n + 1):
        a = prev[k - 1] if k - 1 < len(prev) else 0
        b = prev[k] if k < len(prev) else 0
        cur[k] = a + k * b
    return tuple(cur)


def _ep_add(p1: ExpPoly, p2: ExpPoly, mask: int, sign: int = 1) -> ExpPoly:
    out = dict(p1)
    for exps, c in p2.items():
        nv = (out.get(exps, 0) + sign * c) & mask
        if nv == 0:
            out.pop(exps, None)
        else:
            out[exps] = nv
    return out


def _ep_scale(p: ExpPoly, fac: int, mask: int) -> ExpPoly:
    f = fac & mask
    if f == 0:
        return {}
    out: ExpPoly = {}
    for exps, c in p.items():
        nv = (c * f) & mask
        if nv != 0:
            out[exps] = nv
    return out


def _ep_mul(p1: ExpPoly, p2: ExpPoly, mask: int, term_cap: int, deadline: float) -> ExpPoly:
    if not p1 or not p2:
        return {}
    out: ExpPoly = {}
    for e1, c1 in p1.items():
        if time.perf_counter() > deadline:
            raise _Rule2CapError("timeout")
        for e2, c2 in p2.items():
            ek = tuple(a + b for a, b in zip(e1, e2))
            nv = (out.get(ek, 0) + c1 * c2) & mask
            if nv == 0:
                out.pop(ek, None)
            else:
                out[ek] = nv
                if len(out) > term_cap:
                    raise _Rule2CapError("poly_term_cap")
    return out


def _dag_to_power_poly(
    dag: ExprDAG, w: int, n_vars: int, term_cap: int, deadline: float
) -> ExpPoly:
    """Direct DAG -> power-monomial polynomial mod 2^w (handling ~u = -u - 1 inline)."""
    mask = (1 << w) - 1
    zero_key = (0,) * n_vars
    memo: Dict[int, ExpPoly] = {}
    for u in dag.reachable_nodes():
        if time.perf_counter() > deadline:
            raise _Rule2CapError("timeout")
        nd = dag.nodes[u]
        op = nd.op
        if op == "CONST":
            v = nd.val & mask
            memo[u] = {} if v == 0 else {zero_key: v}
        elif op == "VAR":
            k = [0] * n_vars
            k[nd.lhs] = 1
            memo[u] = {tuple(k): 1}
        elif op == "NEG":
            memo[u] = _ep_scale(memo[nd.lhs], -1, mask)
        elif op == "NOT":
            # Direct AST/DAG lowering: ~u == -u - 1 (mod 2^w)
            neg_p = _ep_scale(memo[nd.lhs], -1, mask)
            memo[u] = _ep_add(neg_p, {zero_key: (-1) & mask}, mask, 1)
        elif op == "ADD":
            memo[u] = _ep_add(memo[nd.lhs], memo[nd.rhs], mask, 1)
        elif op == "SUB":
            memo[u] = _ep_add(memo[nd.lhs], memo[nd.rhs], mask, -1)
        elif op == "MUL":
            memo[u] = _ep_mul(memo[nd.lhs], memo[nd.rhs], mask, term_cap, deadline)
        elif op == "SHL":
            sv = eval_const_z(dag, nd.rhs)
            if sv is None or sv < 0:
                raise _Rule2CapError("negative_shift")
            memo[u] = {} if sv >= w else _ep_scale(memo[nd.lhs], 1 << sv, mask)
        else:
            raise ValueError(f"Non-polynomial op: {op}")
    return memo[dag.root]


def _power_poly_to_ff_unpruned(
    poly: ExpPoly, n_vars: int, w: int, term_cap: int, deadline: float
) -> ExpPoly:
    """Convert power-monomial polynomial mod 2^w to exact UNPRUNED falling-factorial basis mod 2^w.

    Keeps ALL terms with c_d != 0 (mod 2^w) so the certificate lists exact c_d and 2-adic valuations.
    """
    mask = (1 << w) - 1
    zero_key = (0,) * n_vars
    ff_out: ExpPoly = {}
    for exps, coeff in poly.items():
        if time.perf_counter() > deadline:
            raise _Rule2CapError("timeout")
        c = coeff & mask
        if c == 0:
            continue
        active = [(i, exps[i]) for i in range(n_vars) if exps[i] > 0]
        if not active:
            nv = (ff_out.get(zero_key, 0) + c) & mask
            if nv == 0:
                ff_out.pop(zero_key, None)
            else:
                ff_out[zero_key] = nv
            continue

        cur_deg = [0] * n_vars

        def rec(pos: int, acc_c: int) -> None:
            if acc_c == 0:
                return
            if pos == len(active):
                key = tuple(cur_deg)
                nv = (ff_out.get(key, 0) + acc_c) & mask
                if nv == 0:
                    ff_out.pop(key, None)
                else:
                    ff_out[key] = nv
                    if len(ff_out) > term_cap:
                        raise _Rule2CapError("ff_term_cap")
                return
            vi, e_i = active[pos]
            srow = _stirling2_row(e_i)
            for k_i in range(1, e_i + 1):
                sk = srow[k_i] & mask
                if sk == 0:
                    continue
                nc = (acc_c * sk) & mask
                if nc == 0:
                    continue
                cur_deg[vi] = k_i
                rec(pos + 1, nc)
            cur_deg[vi] = 0

        rec(0, c)

    return ff_out


def prove_rule2_certified(
    d1: ExprDAG,
    d2: ExprDAG,
    w: int = 64,
    term_cap: int = 80_000,
    timeout_s: float = 5.0,
    emit_cert: bool = True,
) -> Rule2Result:
    """Decide pure-polynomial equivalence mod 2^w via falling factorials, with certificate & exact CEX."""
    t0 = time.perf_counter()
    deadline = t0 + timeout_s
    d1, d2, names = align_var_names(d1, d2)

    if has_negative_const_shift(d1) or has_negative_const_shift(d2):
        return Rule2Result("UNKNOWN", "negative_shift", elapsed_ms=(time.perf_counter() - t0) * 1000.0)

    if not (is_pure_poly_dag(d1) and is_pure_poly_dag(d2)):
        return Rule2Result("NOT_PURE_POLY", "non_poly_op", elapsed_ms=(time.perf_counter() - t0) * 1000.0)

    mask = (1 << w) - 1
    n_vars = len(names)
    try:
        p1 = _dag_to_power_poly(d1, w, n_vars, term_cap, deadline)
        p2 = _dag_to_power_poly(d2, w, n_vars, term_cap, deadline)
        diff_mon = _ep_add(p1, p2, mask, -1)
        ff_poly = _power_poly_to_ff_unpruned(diff_mon, n_vars, w, term_cap, deadline)
    except _Rule2CapError as exc:
        return Rule2Result("UNKNOWN", str(exc), elapsed_ms=(time.perf_counter() - t0) * 1000.0)
    except ValueError as exc:
        return Rule2Result("NOT_PURE_POLY", str(exc), elapsed_ms=(time.perf_counter() - t0) * 1000.0)

    # Check Hungerbuhler-Specker / Singmaster criterion on every nonzero mod-2^w FF term
    violating: List[Tuple[Tuple[int, ...], int]] = []
    ff_cert_terms: List[Dict[str, Any]] = []
    for exps, coeff in sorted(ff_poly.items()):
        v2c = v2_int(coeff)
        v2fs = [v2_fact(d) for d in exps]
        v2s = v2c + sum(v2fs)
        if v2s < w:
            violating.append((exps, coeff))
        elif emit_cert:
            ff_cert_terms.append(
                {
                    "exps": list(exps),
                    "coeff": coeff,
                    "v2_coeff": v2c,
                    "v2_facts": v2fs,
                    "v2_sum": v2s,
                }
            )

    elapsed_ms = (time.perf_counter() - t0) * 1000.0
    if not violating:
        cert_obj: Optional[Dict[str, Any]] = None
        if emit_cert:
            mon_cert = [{"exps": list(e), "coeff": c} for e, c in sorted(diff_mon.items())]
            cert_obj = {
                "cert_type": "RULE2_FALLING_FACTORIAL",
                "version": 1,
                "width": w,
                "var_names": list(names),
                "monomial_poly": mon_cert,
                "ff_terms": ff_cert_terms,
            }
        return Rule2Result("PROVED_EQUAL", None, "RULE2_FALLING_FACTORIAL", cert_obj, None, elapsed_ms)

    # Exact deterministic O(1) counterexample: pick a coordinate-wise minimal violating multi-index d
    # (sorting by total degree sum(d) guarantees no strictly smaller d' < d can be in violating!)
    violating.sort(key=lambda item: (sum(item[0]), item[0]))
    for exps, _ in violating[:16]:
        cand = {names[i]: exps[i] for i in range(n_vars)}
        cex = confirm_counterexample(d1, d2, names, cand, w)
        if cex is not None:
            return Rule2Result("REFUTED", None, None, None, cex, elapsed_ms)

    # Fallback probe search (<= 10,000 inputs) if e.g. d_i wrapped around small 2^w
    cex = find_counterexample_probes(d1, d2, names, w=w, max_probes=10_000)
    if cex is not None:
        return Rule2Result("REFUTED", None, None, None, cex, (time.perf_counter() - t0) * 1000.0)
    return Rule2Result("UNKNOWN", "refuted_without_cex", None, None, None, (time.perf_counter() - t0) * 1000.0)
