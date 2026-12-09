"""Standalone independent verifier for Rule 2 (multivariate falling-factorial) certificates.

ZERO prover imports (stdlib + src.cert_verify.common_parse ONLY).
Verifies:
  1. Independently parses raw (obf, out) and rejects any non-polynomial op (handling ~u = -u - 1 inline).
  2. Independently computes exact power-monomial polynomial P = (obf) - (out) mod 2^w and checks
     exact entry-for-entry match with `cert["monomial_poly"]`.
  3. Independently computes Stirling numbers of the second kind S(e, k) and converts `monomial_poly`
     to exact unpruned mod-2^w falling-factorial basis.
  4. Checks exact entry-for-entry match with `cert["ff_terms"]` (no missing/extra/altered terms).
  5. Independently verifies v_2(coeff), [v_2(d_i!) = d_i - popcount(d_i)], v_2_sum, AND v_2_sum >= width!
"""

from __future__ import annotations

from functools import lru_cache
from typing import Any, Dict, List, Optional, Tuple

from src.cert_verify.common_parse import (
    ParsedGraph,
    StandaloneParseError,
    VerifyResult,
    eval_const_graph_z,
    parse_standalone,
)

ExpPoly = Dict[Tuple[int, ...], int]


def _is_int(x: Any) -> bool:
    return isinstance(x, int) and not isinstance(x, bool)


def _v2_int(n: int) -> int:
    assert n > 0
    return (n & -n).bit_length() - 1


def _v2_fact(k: int) -> int:
    assert k >= 0
    return k - k.bit_count()


@lru_cache(maxsize=256)
def _stirling2(n: int) -> Tuple[int, ...]:
    if n == 0:
        return (1,)
    prev = _stirling2(n - 1)
    cur = [0] * (n + 1)
    for k in range(1, n + 1):
        a = prev[k - 1] if k - 1 < len(prev) else 0
        b = prev[k] if k < len(prev) else 0
        cur[k] = a + k * b
    return tuple(cur)


def _ep_add(p1: ExpPoly, p2: ExpPoly, mask: int, sign: int = 1) -> ExpPoly:
    out = dict(p1)
    for e, c in p2.items():
        nv = (out.get(e, 0) + sign * c) & mask
        if nv == 0:
            out.pop(e, None)
        else:
            out[e] = nv
    return out


def _ep_scale(p: ExpPoly, fac: int, mask: int) -> ExpPoly:
    f = fac & mask
    if f == 0:
        return {}
    return {e: (c * f) & mask for e, c in p.items() if (c * f) & mask}


def _ep_mul(p1: ExpPoly, p2: ExpPoly, mask: int, cap: int = 200_000) -> ExpPoly:
    if not p1 or not p2:
        return {}
    out: ExpPoly = {}
    for e1, c1 in p1.items():
        for e2, c2 in p2.items():
            ek = tuple(a + b for a, b in zip(e1, e2))
            nv = (out.get(ek, 0) + c1 * c2) & mask
            if nv == 0:
                out.pop(ek, None)
            else:
                out[ek] = nv
                if len(out) > cap:
                    raise OverflowError("verifier rule2 poly cap")
    return out


def _graph_to_power_poly(g: ParsedGraph, var_to_idx: Dict[str, int], w: int) -> Tuple[Optional[ExpPoly], Optional[str]]:
    mask = (1 << w) - 1
    nv = len(var_to_idx)
    zk = (0,) * nv
    memo: Dict[int, ExpPoly] = {}
    for u in g.reachable():
        nd = g.nodes[u]
        op = nd.op
        if op == "CONST":
            v = nd.val & mask
            memo[u] = {} if v == 0 else {zk: v}
        elif op == "VAR":
            k = [0] * nv
            k[var_to_idx[nd.var_name]] = 1
            memo[u] = {tuple(k): 1}
        elif op == "NEG":
            memo[u] = _ep_scale(memo[nd.lhs], -1, mask)
        elif op == "NOT":
            memo[u] = _ep_add(_ep_scale(memo[nd.lhs], -1, mask), {zk: mask}, mask, 1)
        elif op == "ADD":
            memo[u] = _ep_add(memo[nd.lhs], memo[nd.rhs], mask, 1)
        elif op == "SUB":
            memo[u] = _ep_add(memo[nd.lhs], memo[nd.rhs], mask, -1)
        elif op == "MUL":
            memo[u] = _ep_mul(memo[nd.lhs], memo[nd.rhs], mask)
        elif op == "SHL":
            sv = eval_const_graph_z(g, nd.rhs)
            if sv is None or sv < 0:
                return None, "Invalid or negative constant shift"
            memo[u] = {} if sv >= w else _ep_scale(memo[nd.lhs], 1 << sv, mask)
        else:
            return None, f"Non-polynomial operator {op}"
    return memo[g.root], None


def _power_to_ff_exact(poly: ExpPoly, nv: int, w: int, cap: int = 200_000) -> ExpPoly:
    mask = (1 << w) - 1
    zk = (0,) * nv
    ff_out: ExpPoly = {}
    for exps, coeff in poly.items():
        c = coeff & mask
        if c == 0:
            continue
        active = [(i, exps[i]) for i in range(nv) if exps[i] > 0]
        if not active:
            nv_c = (ff_out.get(zk, 0) + c) & mask
            if nv_c == 0:
                ff_out.pop(zk, None)
            else:
                ff_out[zk] = nv_c
            continue
        cur = [0] * nv

        def rec(pos: int, acc: int) -> None:
            if acc == 0:
                return
            if pos == len(active):
                key = tuple(cur)
                nv_c = (ff_out.get(key, 0) + acc) & mask
                if nv_c == 0:
                    ff_out.pop(key, None)
                else:
                    ff_out[key] = nv_c
                    if len(ff_out) > cap:
                        raise OverflowError("verifier rule2 ff cap")
                return
            vi, ei = active[pos]
            srow = _stirling2(ei)
            for ki in range(1, ei + 1):
                sk = srow[ki] & mask
                if sk == 0:
                    continue
                nc = (acc * sk) & mask
                if nc == 0:
                    continue
                cur[vi] = ki
                rec(pos + 1, nc)
            cur[vi] = 0

        rec(0, c)
    return ff_out


def verify_rule2_certificate(obf: str, out_expr: str, width: int, cert: Dict[str, Any]) -> VerifyResult:
    if not isinstance(cert, dict):
        return VerifyResult(False, "Certificate must be a JSON object")
    if cert.get("cert_type") != "RULE2_FALLING_FACTORIAL":
        return VerifyResult(False, f"Unexpected cert_type: {cert.get('cert_type')!r}")
    if cert.get("width") != width or not _is_int(width) or width < 1:
        return VerifyResult(False, "Width mismatch")

    var_names = cert.get("var_names")
    if not isinstance(var_names, list) or not all(isinstance(v, str) for v in var_names) or var_names != sorted(set(var_names)):
        return VerifyResult(False, "Invalid var_names")

    try:
        g1 = parse_standalone(obf)
        g2 = parse_standalone(out_expr)
    except StandaloneParseError as exc:
        return VerifyResult(False, f"Parse error: {exc}")

    if var_names != sorted(g1.var_set | g2.var_set):
        return VerifyResult(False, "var_names != parsed variables")

    nv = len(var_names)
    mask = (1 << width) - 1
    v2i = {nm: i for i, nm in enumerate(var_names)}

    try:
        p1, err = _graph_to_power_poly(g1, v2i, width)
        if err or p1 is None:
            return VerifyResult(False, f"obf poly check failed: {err}")
        p2, err = _graph_to_power_poly(g2, v2i, width)
        if err or p2 is None:
            return VerifyResult(False, f"out poly check failed: {err}")
        true_mon = _ep_add(p1, p2, mask, -1)
        true_ff = _power_to_ff_exact(true_mon, nv, width)
    except OverflowError as exc:
        return VerifyResult(False, str(exc))

    # Check exact match with cert["monomial_poly"]
    mon_raw = cert.get("monomial_poly")
    if not isinstance(mon_raw, list):
        return VerifyResult(False, "monomial_poly must be a list")
    decl_mon: ExpPoly = {}
    prev_e: Optional[Tuple[int, ...]] = None
    for ent in mon_raw:
        if not isinstance(ent, dict):
            return VerifyResult(False, "monomial_poly entry not dict")
        exps = ent.get("exps")
        c = ent.get("coeff")
        if not isinstance(exps, list) or len(exps) != nv or not all(_is_int(x) and x >= 0 for x in exps):
            return VerifyResult(False, "monomial_poly invalid exps")
        if not _is_int(c) or not (1 <= c <= mask):
            return VerifyResult(False, "monomial_poly invalid coeff")
        ek = tuple(exps)
        if prev_e is not None and ek <= prev_e:
            return VerifyResult(False, "monomial_poly not strictly sorted")
        prev_e = ek
        decl_mon[ek] = c
    if decl_mon != true_mon:
        return VerifyResult(False, "monomial_poly does not match independently expanded (obf)-(out)")

    # Check exact match with cert["ff_terms"] AND check every 2-adic valuation inequality!
    ff_raw = cert.get("ff_terms")
    if not isinstance(ff_raw, list):
        return VerifyResult(False, "ff_terms must be a list")
    decl_ff: ExpPoly = {}
    prev_fe: Optional[Tuple[int, ...]] = None
    for idx, ent in enumerate(ff_raw):
        if not isinstance(ent, dict):
            return VerifyResult(False, f"ff_terms[{idx}] not dict")
        exps = ent.get("exps")
        c = ent.get("coeff")
        v2c = ent.get("v2_coeff")
        v2fs = ent.get("v2_facts")
        v2s = ent.get("v2_sum")
        if not isinstance(exps, list) or len(exps) != nv or not all(_is_int(x) and x >= 0 for x in exps):
            return VerifyResult(False, f"ff_terms[{idx}] invalid exps")
        if not _is_int(c) or not (1 <= c <= mask):
            return VerifyResult(False, f"ff_terms[{idx}] invalid coeff")
        if not _is_int(v2c) or not isinstance(v2fs, list) or len(v2fs) != nv or not all(_is_int(x) for x in v2fs) or not _is_int(v2s):
            return VerifyResult(False, f"ff_terms[{idx}] invalid valuation fields")
        ek = tuple(exps)
        if prev_fe is not None and ek <= prev_fe:
            return VerifyResult(False, f"ff_terms[{idx}] not strictly sorted")
        prev_fe = ek
        # Independently verify v_2(coeff), v_2(d_i!), v_2_sum, AND v_2_sum >= width
        true_v2c = _v2_int(c)
        true_v2fs = [_v2_fact(d) for d in ek]
        true_v2s = true_v2c + sum(true_v2fs)
        if v2c != true_v2c or v2fs != true_v2fs or v2s != true_v2s:
            return VerifyResult(False, f"ff_terms[{idx}] 2-adic valuation mismatch")
        if true_v2s < width:
            return VerifyResult(False, f"ff_terms[{idx}] fails Hungerbuhler-Specker bound: {true_v2s} < {width}")
        decl_ff[ek] = c

    if decl_ff != true_ff:
        return VerifyResult(False, "ff_terms does not match independently computed falling-factorial basis")

    return VerifyResult(True, None)
