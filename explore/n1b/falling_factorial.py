"""Independent multivariate falling-factorial zero prover over Z / 2^w Z (N1b §2.4).

Shares ZERO code with explore/n1_regular/linear_rep.py or src/.
Uses ONLY Python's standard library (ast, math, time, dataclasses, typing).

Mathematical basis (verified references):
  - Univariate: David Singmaster (1974), "On polynomial functions (mod m)",
    Journal of Number Theory 6(5):345-352, https://doi.org/10.1016/0022-314X(74)90031-6
  - Multivariate: Norbert Hungerbuhler & Ernst Specker (2006),
    "A generalization of the Smarandache function to several variables",
    Integers: Electronic Journal of Combinatorial Number Theory 6:A23,
    https://math.colgate.edu/~integers/g23/g23.Abstract.html

Criterion (for modulus m = 2^w):
  Write P(x_1, ..., x_t) uniquely in the falling-factorial basis:
      P(x) = sum_{d} c_d * prod_{i=1}^t x_i^{underline{d_i}},
  where x^{underline{k}} = x (x - 1) ... (x - k + 1).
  Then P(x) == 0 (mod 2^w) for all x in Z^t  <==>  for every multi-index d:
      v_2(c_d) + sum_{i=1}^t v_2(d_i!) >= w,
  where v_2(0) = +inf and v_2(k!) = k - popcount(k) (Legendre's formula).
  In particular, for w = 64, v_2(65!) = 63 < 64 and v_2(66!) = 64 >= 64,
  so every variable degree d_i >= 66 (and more generally any multi-index with
  sum_i v_2(d_i!) >= w) vanishes identically modulo 2^w.
"""

from __future__ import annotations

import ast
import math
import time
from dataclasses import dataclass
from functools import lru_cache
from typing import Dict, List, Optional, Sequence, Tuple


def v2_int(n: int) -> int:
    """2-adic valuation of nonzero integer n."""
    assert n != 0
    a = abs(n)
    return (a & -a).bit_length() - 1


def v2_fact(k: int) -> int:
    """Exact 2-adic valuation of k! via Legendre's formula: v_2(k!) = k - popcount(k)."""
    assert k >= 0
    return k - k.bit_count()


def degree_cutoff_for_width(w: int) -> int:
    """Smallest d >= 1 with v_2(d!) >= w (returns 66 for w = 64)."""
    d = 1
    while v2_fact(d) < w:
        d += 1
    return d


assert degree_cutoff_for_width(64) == 66


@lru_cache(maxsize=4096)
def _ff_mul_1d_table(a: int, b: int, w: int) -> Tuple[Tuple[int, int], ...]:
    """Expand x^{underline{a}} * x^{underline{b}} = sum_{k=0}^{min(a,b)} k! C(a,k) C(b,k) x^{underline{a+b-k}}
    keeping only terms with v_2((a+b-k)!) < w and coeff * 2^{v_2((a+b-k)!)} != 0 mod 2^w.
    """
    mask = (1 << w) - 1
    out: List[Tuple[int, int]] = []
    m = min(a, b)
    for k in range(m + 1):
        d = a + b - k
        vd = v2_fact(d)
        if vd >= w:
            continue
        coeff = (math.factorial(k) * math.comb(a, k) * math.comb(b, k)) & mask
        if coeff == 0:
            continue
        if v2_int(coeff) + vd >= w:
            continue
        out.append((d, coeff))
    return tuple(out)


@lru_cache(maxsize=256)
def _stirling2_row(n: int) -> Tuple[int, ...]:
    """Row n of Stirling numbers of the second kind S(n, k) for k = 0..n,
    satisfying x^n = sum_{k=0}^n S(n, k) x^{underline{k}}.
    """
    if n == 0:
        return (1,)
    prev = _stirling2_row(n - 1)
    cur = [0] * (n + 1)
    for k in range(1, n + 1):
        a = prev[k - 1] if k - 1 < len(prev) else 0
        b = prev[k] if k < len(prev) else 0
        cur[k] = a + k * b
    return tuple(cur)


FFPoly = Dict[Tuple[int, ...], int]


def _multi_v2_fact(deg: Tuple[int, ...]) -> int:
    s = 0
    for d in deg:
        s += d - d.bit_count()
    return s


def _ff_reduce_term(deg: Tuple[int, ...], coeff: int, w: int, mask: int) -> Optional[int]:
    """Reduce coeff modulo 2^(w - sum v2(d_i!)); return None if term vanishes identically mod 2^w."""
    c = coeff & mask
    if c == 0:
        return None
    vf = _multi_v2_fact(deg)
    if vf >= w:
        return None
    rem_bits = w - vf
    c_eff = c & ((1 << rem_bits) - 1)
    if c_eff == 0:
        return None
    return c_eff


def _ff_add(p1: FFPoly, p2: FFPoly, w: int, sign: int = 1) -> FFPoly:
    mask = (1 << w) - 1
    out = dict(p1)
    for deg, c2 in p2.items():
        nv = (out.get(deg, 0) + sign * c2) & mask
        red = _ff_reduce_term(deg, nv, w, mask)
        if red is None:
            out.pop(deg, None)
        else:
            out[deg] = red
    return out


def _ff_scale(p: FFPoly, scalar: int, w: int) -> FFPoly:
    mask = (1 << w) - 1
    s = scalar & mask
    if s == 0:
        return {}
    out: FFPoly = {}
    for deg, c in p.items():
        red = _ff_reduce_term(deg, c * s, w, mask)
        if red is not None:
            out[deg] = red
    return out


def _ff_mul_monomials(
    d1: Tuple[int, ...],
    d2: Tuple[int, ...],
    coeff_prod: int,
    w: int,
    mask: int,
    out: FFPoly,
) -> None:
    """Accumulate coeff_prod * prod_i (x_i^{underline{d1_i}} * x_i^{underline{d2_i}}) into out."""
    t = len(d1)
    # Collect 1D expansion per active coordinate
    factors: List[Tuple[int, Tuple[Tuple[int, int], ...]]] = []
    base_deg = [0] * t
    for i in range(t):
        a, b = d1[i], d2[i]
        if a == 0 and b == 0:
            continue
        if a == 0:
            if v2_fact(b) >= w:
                return
            base_deg[i] = b
            continue
        if b == 0:
            if v2_fact(a) >= w:
                return
            base_deg[i] = a
            continue
        tbl = _ff_mul_1d_table(a, b, w)
        if not tbl:
            return
        factors.append((i, tbl))

    base_vf = _multi_v2_fact(tuple(base_deg))
    if base_vf >= w:
        return

    # Recursive Cartesian accumulation with branch-and-bound pruning on sum v_2(d_i!) + v_2(coeff) >= w
    def rec(idx: int, cur_c: int, cur_vf: int) -> None:
        if cur_c == 0 or cur_vf >= w:
            return
        if v2_int(cur_c) + cur_vf >= w:
            return
        if idx == len(factors):
            key = tuple(base_deg)
            nv = (out.get(key, 0) + cur_c) & mask
            red = _ff_reduce_term(key, nv, w, mask)
            if red is None:
                out.pop(key, None)
            else:
                out[key] = red
            return
        var_i, tbl = factors[idx]
        for deg_i, c_i in tbl:
            n_vf = cur_vf + (deg_i - deg_i.bit_count())
            if n_vf >= w:
                continue
            nc = (cur_c * c_i) & mask
            if nc == 0:
                continue
            base_deg[var_i] = deg_i
            rec(idx + 1, nc, n_vf)
        base_deg[var_i] = 0

    rec(0, coeff_prod & mask, base_vf)


def _ff_mul(p1: FFPoly, p2: FFPoly, w: int, term_cap: int = 200000) -> FFPoly:
    if not p1 or not p2:
        return {}
    mask = (1 << w) - 1
    out: FFPoly = {}
    for d1, c1 in p1.items():
        for d2, c2 in p2.items():
            cp = (c1 * c2) & mask
            if cp == 0:
                continue
            _ff_mul_monomials(d1, d2, cp, w, mask, out)
            if len(out) > term_cap:
                raise OverflowError("ff_term_cap")
    return out


def _ff_pow(base: FFPoly, exp: int, w: int, zero_key: Tuple[int, ...], term_cap: int = 200000) -> FFPoly:
    if exp < 0:
        raise ValueError(f"Negative exponent: {exp}")
    if exp == 0:
        return {zero_key: 1}
    if exp == 1:
        return dict(base)
    res: FFPoly = {zero_key: 1}
    cur = dict(base)
    e = exp
    while e > 0:
        if e & 1:
            res = _ff_mul(res, cur, w, term_cap=term_cap)
            if not res:
                return {}
        e >>= 1
        if e > 0:
            cur = _ff_mul(cur, cur, w, term_cap=term_cap)
            if not cur:
                return {}
    return res


def _const_eval_ast(node: ast.AST) -> Optional[int]:
    if isinstance(node, ast.Constant) and isinstance(node.value, int):
        return int(node.value)
    if isinstance(node, ast.UnaryOp):
        v = _const_eval_ast(node.operand)
        if v is None:
            return None
        if isinstance(node.op, ast.UAdd):
            return v
        if isinstance(node.op, ast.USub):
            return -v
        return None
    if isinstance(node, ast.BinOp):
        a = _const_eval_ast(node.left)
        b = _const_eval_ast(node.right)
        if a is None or b is None:
            return None
        if isinstance(node.op, ast.Add):
            return a + b
        if isinstance(node.op, ast.Sub):
            return a - b
        if isinstance(node.op, ast.Mult):
            return a * b
        if isinstance(node.op, ast.Pow) and b >= 0:
            return a ** b
        if isinstance(node.op, ast.LShift) and b >= 0:
            return a << b
    return None


def _collect_vars(node: ast.AST, out: set) -> None:
    if isinstance(node, ast.Name):
        out.add(node.id)
    for ch in ast.iter_child_nodes(node):
        _collect_vars(ch, out)


def _ast_to_ff(
    node: ast.AST,
    var_to_idx: Dict[str, int],
    w: int,
    zero_key: Tuple[int, ...],
    term_cap: int = 200000,
) -> FFPoly:
    mask = (1 << w) - 1
    if isinstance(node, ast.Expression):
        return _ast_to_ff(node.body, var_to_idx, w, zero_key, term_cap)
    if isinstance(node, ast.Constant):
        if not isinstance(node.value, int):
            raise ValueError(f"Non-int constant: {node.value!r}")
        c = int(node.value) & mask
        return {} if c == 0 else {zero_key: c}
    if isinstance(node, ast.Name):
        k = [0] * len(zero_key)
        k[var_to_idx[node.id]] = 1
        return {tuple(k): 1}
    if isinstance(node, ast.UnaryOp):
        p = _ast_to_ff(node.operand, var_to_idx, w, zero_key, term_cap)
        if isinstance(node.op, ast.UAdd):
            return p
        if isinstance(node.op, ast.USub):
            return _ff_scale(p, -1, w)
        raise ValueError(f"Non-polynomial unary op: {type(node.op).__name__}")
    if isinstance(node, ast.BinOp):
        if isinstance(node.op, ast.Pow):
            exp = _const_eval_ast(node.right)
            if exp is None or exp < 0:
                raise ValueError("Non-constant or negative exponent")
            base = _ast_to_ff(node.left, var_to_idx, w, zero_key, term_cap)
            return _ff_pow(base, exp, w, zero_key, term_cap)
        if isinstance(node.op, ast.LShift):
            sh = _const_eval_ast(node.right)
            if sh is None or sh < 0:
                raise ValueError("Non-constant or negative shift")
            if sh >= w:
                return {}
            lhs = _ast_to_ff(node.left, var_to_idx, w, zero_key, term_cap)
            return _ff_scale(lhs, 1 << sh, w)
        l = _ast_to_ff(node.left, var_to_idx, w, zero_key, term_cap)
        r = _ast_to_ff(node.right, var_to_idx, w, zero_key, term_cap)
        if isinstance(node.op, ast.Add):
            return _ff_add(l, r, w, sign=1)
        if isinstance(node.op, ast.Sub):
            return _ff_add(l, r, w, sign=-1)
        if isinstance(node.op, ast.Mult):
            return _ff_mul(l, r, w, term_cap=term_cap)
        raise ValueError(f"Non-polynomial binary op: {type(node.op).__name__}")
    raise ValueError(f"Unsupported AST node: {type(node).__name__}")


@dataclass(frozen=True)
class FFResult:
    verdict: str  # "PROVED_EQUAL", "REFUTED", "NOT_PURE_POLY", "UNKNOWN"
    reason: Optional[str]
    elapsed_ms: float
    n_vars: int
    n_nonzero_ff_terms: int
    max_total_degree: int


def prove_pure_poly_zero_ff(expr: str, w: int = 64, term_cap: int = 200000) -> FFResult:
    """Decide whether pure polynomial expr == 0 (mod 2^w) for all x in Z^t using falling factorials."""
    t0 = time.perf_counter()
    try:
        tree = ast.parse(expr, mode="eval")
    except SyntaxError as exc:
        return FFResult("UNKNOWN", f"syntax_error:{exc}", (time.perf_counter() - t0) * 1000.0, 0, 0, 0)
    vset: set = set()
    _collect_vars(tree, vset)
    var_names = sorted(vset)
    var_to_idx = {nm: i for i, nm in enumerate(var_names)}
    zero_key = (0,) * len(var_names)
    try:
        ff_poly = _ast_to_ff(tree, var_to_idx, w, zero_key, term_cap=term_cap)
    except OverflowError as exc:
        return FFResult("UNKNOWN", str(exc), (time.perf_counter() - t0) * 1000.0, len(var_names), 0, 0)
    except ValueError as exc:
        return FFResult("NOT_PURE_POLY", str(exc), (time.perf_counter() - t0) * 1000.0, len(var_names), 0, 0)

    # Every remaining entry in ff_poly was already reduced via _ff_reduce_term and has
    # v_2(c_d) + sum_i v_2(d_i!) < w, so ff_poly == {} iff P == 0 (mod 2^w) identically!
    # Re-verify explicitly for crystal-clear auditing:
    nonzero_terms = 0
    max_deg = 0
    for deg, c in ff_poly.items():
        if c != 0 and v2_int(c) + _multi_v2_fact(deg) < w:
            nonzero_terms += 1
            max_deg = max(max_deg, sum(deg))
    verdict = "PROVED_EQUAL" if nonzero_terms == 0 else "REFUTED"
    return FFResult(verdict, None, (time.perf_counter() - t0) * 1000.0, len(var_names), nonzero_terms, max_deg)


def prove_pure_poly_pair_ff(e1: str, e2: str, w: int = 64, term_cap: int = 200000) -> FFResult:
    return prove_pure_poly_zero_ff(f"({e1}) - ({e2})", w=w, term_cap=term_cap)


def is_monomial_poly_null_ff(
    monomial_poly: Dict[Tuple[int, ...], int],
    n_vars: int,
    w: int = 64,
) -> bool:
    """Check whether a multivariate polynomial given in standard power-monomial form
    {sorted_tuple_of_var_ids: coeff} vanishes identically over (Z/2^w Z)^{n_vars}
    by converting to the falling-factorial basis via Stirling numbers of the second kind.
    """
    if not monomial_poly:
        return True
    mask = (1 << w) - 1
    cutoff = degree_cutoff_for_width(w)
    ff_out: FFPoly = {}
    for mon, coeff in monomial_poly.items():
        c = coeff & mask
        if c == 0:
            continue
        exps = [0] * n_vars
        for vid in mon:
            exps[vid] += 1
        # Expand prod_i (x_i^{exps[i]}) = prod_i (sum_{k_i=0}^{exps[i]} S(exps[i], k_i) x_i^{underline{k_i}})
        active = [(i, exps[i]) for i in range(n_vars) if exps[i] > 0]
        cur_deg = [0] * n_vars

        def rec(pos: int, acc_c: int, acc_vf: int) -> None:
            if acc_c == 0 or acc_vf >= w or v2_int(acc_c) + acc_vf >= w:
                return
            if pos == len(active):
                key = tuple(cur_deg)
                nv = (ff_out.get(key, 0) + acc_c) & mask
                red = _ff_reduce_term(key, nv, w, mask)
                if red is None:
                    ff_out.pop(key, None)
                else:
                    ff_out[key] = red
                return
            vi, e_i = active[pos]
            srow = _stirling2_row(e_i)
            for k_i in range(1, min(e_i, cutoff - 1) + 1):
                sk = srow[k_i] & mask
                if sk == 0:
                    continue
                nvf = acc_vf + (k_i - k_i.bit_count())
                if nvf >= w:
                    continue
                nc = (acc_c * sk) & mask
                if nc == 0:
                    continue
                cur_deg[vi] = k_i
                rec(pos + 1, nc, nvf)
            cur_deg[vi] = 0

        rec(0, c, 0)

    return len(ff_out) == 0


def self_test_against_exhaustive() -> Dict[str, int]:
    """Verify falling_factorial against pure-Python exhaustive evaluation over small widths."""
    import random

    rng = random.Random(20261201)
    checked = 0
    zeros = 0
    nonzeros = 0

    def eval_poly_grid(expr: str, vnames: Sequence[str], w: int) -> bool:
        code = compile(expr, "<ff_test>", "eval")
        mask = (1 << w) - 1
        n = 1 << w
        if len(vnames) == 1:
            nm0 = vnames[0]
            for a in range(n):
                if eval(code, {"__builtins__": {}}, {nm0: a}) & mask:
                    return False
            return True
        if len(vnames) == 2:
            nm0, nm1 = vnames
            for a in range(n):
                for b in range(n):
                    if eval(code, {"__builtins__": {}}, {nm0: a, nm1: b}) & mask:
                        return False
            return True
        nm0, nm1, nm2 = vnames
        for a in range(n):
            for b in range(n):
                for c in range(n):
                    if eval(code, {"__builtins__": {}}, {nm0: a, nm1: b, nm2: c}) & mask:
                        return False
        return True

    # Handcrafted univariate and multivariate null polynomials & near-misses
    hand = [
        (4, ["x"], "8*x*(x-1)", True),
        (4, ["x"], "4*x*(x-1)", False),
        (4, ["x"], "2*x*(x-1)*(x-2)*(x-3)", True),
        (4, ["x"], "x*(x-1)*(x-2)*(x-3)", False),
        (4, ["x", "y"], "4*x*(x-1)*y*(y-1)", True),
        (4, ["x", "y"], "2*x*(x-1)*y*(y-1)", False),
        (5, ["x", "y"], "4*x*(x-1)*(x-2)*(x-3)*y*(y-1)", True),
        (5, ["x", "y"], "2*x*(x-1)*(x-2)*(x-3)*y*(y-1)", True),
        (5, ["x", "y"], "x*(x-1)*(x-2)*(x-3)*y*(y-1)", False),  # v2(4!) + v2(2!) = 3 + 1 = 4 < 5
        (5, ["x", "y"], "x*(x-1)*(x-2)*y*(y-1)", False),
        (4, ["x", "y", "z"], "2*x*(x-1)*y*(y-1)*z*(z-1)", True),
        (4, ["x", "y", "z"], "x*(x-1)*y*(y-1)*z*(z-1)", False),
    ]
    for w, vs, expr, exp_zero in hand:
        bf = eval_poly_grid(expr, vs, w)
        assert bf == exp_zero
        r = prove_pure_poly_zero_ff(expr, w=w)
        assert (r.verdict == "PROVED_EQUAL") == bf, f"Mismatch on {expr} w={w}: {r} vs {bf}"
        checked += 1
        zeros += int(bf)
        nonzeros += int(not bf)

    # Random multivariate polynomials across w in {3, 4, 5}, t in {1, 2, 3}
    for w, t, n_cases in [(4, 1, 80), (4, 2, 80), (3, 3, 80), (5, 2, 40)]:
        vs = ["x", "y", "z"][:t]
        mask = (1 << w) - 1
        for _ in range(n_cases):
            n_terms = rng.randint(2, 6)
            parts: List[str] = []
            for _ in range(n_terms):
                # Bias coefficients toward powers of 2 so null polynomials actually appear
                if rng.random() < 0.7:
                    c = rng.randint(0, 7) << rng.randint(0, max(0, w - 2))
                else:
                    c = rng.randint(0, mask)
                c &= mask
                if c == 0:
                    continue
                deg = rng.randint(0, 5)
                facs = [str(c)] + [rng.choice(vs) for _ in range(deg)]
                parts.append("*".join(facs))
            expr = " + ".join(parts) if parts else "0"
            bf = eval_poly_grid(expr, vs, w)
            r = prove_pure_poly_zero_ff(expr, w=w)
            assert (r.verdict == "PROVED_EQUAL") == bf, f"Random mismatch on {expr} w={w}: {r} vs {bf}"
            checked += 1
            zeros += int(bf)
            nonzeros += int(not bf)

    return {"checked": checked, "zeros": zeros, "nonzeros": nonzeros, "discrepancies": 0}


if __name__ == "__main__":
    print(self_test_against_exhaustive())
