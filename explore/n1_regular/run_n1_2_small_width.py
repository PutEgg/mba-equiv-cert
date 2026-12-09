#!/usr/bin/env python3
"""N1-2: Small-width exhaustive verification of linear_rep.py vs independent bruteforce_ref.py.

Per DIRECTIVE_03.md N1-2:
  - Widths w in {4, 5, 6}, variables t in {2, 3}.
  - Two atom tiers: bitwise_only vs arith_inside_bitwise.
  - Set A: >= 20,000 random expressions (degree 1..4, heavy high-power-of-2 coeffs so zeros appear).
  - Set B: >= 20 hand-crafted "functionally zero, formally non-zero" examples.
  - Set C: >= 2,000 mutation controls (identities with 1 coeff or 1 operator mutated).
  - Max 2 processes, nice -n 15.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import multiprocessing as mp
import random
import subprocess
import sys
import time
from collections import Counter
from pathlib import Path
from typing import List, Tuple

ROOT = Path(__file__).resolve().parent.parent.parent
sys.path.insert(0, str(ROOT))

from explore.n1_regular.bruteforce_ref import exhaustive_is_zero
from explore.n1_regular.linear_rep import prove_zero_linear_rep


def _rand_bitwise_atom(vs: List[str], rng: random.Random, w: int) -> str:
    depth = rng.choice([0, 1, 1, 2])
    if depth == 0:
        v = rng.choice(vs)
        return f"~{v}" if rng.random() < 0.25 else v

    def build(d: int) -> str:
        if d == 0:
            if rng.random() < 0.12:
                return str(rng.randrange(1 << w))
            v = rng.choice(vs)
            return f"~{v}" if rng.random() < 0.3 else v
        op = rng.choice(["&", "|", "^"])
        a = build(d - 1)
        b = build(0 if rng.random() < 0.5 else d - 1)
        e = f"({a} {op} {b})"
        return f"(~{e})" if rng.random() < 0.2 else e

    return build(depth)


def _rand_arith_bitwise_atom(vs: List[str], rng: random.Random, w: int) -> str:
    """Bitwise atom with arithmetic (+, -, 3*x, 2*x+y, x+1, etc.) nested inside bitwise op."""
    t = len(vs)
    x = rng.choice(vs)
    y = rng.choice(vs)
    z = rng.choice(vs)
    op = rng.choice(["&", "|", "^"])
    c_small = rng.choice([-3, -2, -1, 1, 2, 3])
    pattern = rng.randrange(7)
    if pattern == 0:
        return f"(({x} + {y}) {op} {z})"
    if pattern == 1:
        return f"(({x} - {y}) {op} {z})"
    if pattern == 2:
        return f"(({c_small} * {x}) {op} {y})"
    if pattern == 3:
        return f"(({x} + {c_small}) {op} {y})"
    if pattern == 4:
        return f"(({x} + {y} + {c_small}) {op} ({z} ^ {x}))"
    if pattern == 5:
        return f"(((2 * {x}) + {y}) {op} ({z} & ~{x}))"
    return f"((({x} ^ {y}) + {c_small} * ({x} & {z})) {op} {y})"


def _rand_coeff(rng: random.Random, w: int) -> int:
    """Heavy bias toward high powers of 2 so identically-zero functions occur organically."""
    mod = 1 << w
    mode = rng.randrange(10)
    if mode < 4:
        return (1 << (w - 1)) % mod  # 2^(w-1)
    if mode < 7:
        return (1 << max(0, w - 2)) * rng.choice([1, 3]) % mod
    if mode < 9:
        return (1 << max(0, w - 3)) * rng.choice([1, 2, 3, 5]) % mod
    return rng.randrange(1, mod)


def _gen_random_expr(w: int, t: int, tier: str, rng: random.Random) -> Tuple[str, int]:
    vs = ["x", "y", "z"][:t]
    deg = rng.choice([1, 2, 3, 4])
    n_atoms_pool = rng.randint(2, 4)
    atom_fn = _rand_bitwise_atom if tier == "bitwise_only" else _rand_arith_bitwise_atom
    pool = [atom_fn(vs, rng, w) for _ in range(n_atoms_pool)]

    # 35% chance to build a factored product (e.g. 2^(w-1) * a * (a - 1) or (c1*a + c2*b) * (c3*a + c4))
    # so higher-degree organic zeros occur frequently alongside pure sum-of-monomials!
    if rng.random() < 0.35:
        c = _rand_coeff(rng, w)
        factors = []
        for _ in range(deg):
            a = rng.choice(pool)
            fmode = rng.randrange(4)
            if fmode == 0:
                factors.append(a)
            elif fmode == 1:
                factors.append(f"({a} - {rng.choice([1, 2, 3])})")
            elif fmode == 2:
                b = rng.choice(pool)
                factors.append(f"({a} {rng.choice(['+', '-'])} {b})")
            else:
                factors.append(f"({rng.choice([1, 2, 3])} * {a} + {rng.choice([0, 1, 2])})")
        expr = f"({c} * " + " * ".join(factors) + ")"
        if rng.random() < 0.3:
            c2 = _rand_coeff(rng, w)
            expr = f"({expr} + {c2} * {rng.choice(pool)})"
        return expr, deg

    # Sum of 1..3 monomials of degree up to deg
    n_terms = rng.randint(1, 3)
    terms = []
    for idx in range(n_terms):
        d = deg if idx == 0 else rng.randint(0, deg)
        c = _rand_coeff(rng, w)
        if d == 0:
            terms.append(str(c))
        else:
            facs = [rng.choice(pool) for _ in range(d)]
            terms.append(f"({c} * " + " * ".join(facs) + ")")
    expr = terms[0]
    for tm in terms[1:]:
        expr = f"({expr} {rng.choice(['+', '-'])} {tm})"
    return expr, deg


def build_handcrafted_zeros() -> List[Tuple[str, str, List[str], int, str]]:
    """30 hand-crafted examples that are functionally 0 (mod 2^w) yet formally non-zero polynomials."""
    out: List[Tuple[str, str, List[str], int, str]] = []
    for w in (4, 5, 6):
        p1 = 1 << (w - 1)
        p2 = 1 << (w - 2)
        p3 = 1 << (w - 3)
        # 10 distinct families per width = 30 total across w=4,5,6 and t=2,3!
        fams = [
            (f"hc_w{w}_disjoint_and", f"{p1} * (x & y) * (x & ~y)", ["x", "y"], "bitwise_only"),
            (f"hc_w{w}_x_xm1", f"{p1} * x * (x - 1)", ["x", "y"], "bitwise_only"),
            (f"hc_w{w}_falling4", f"{p3} * x * (x - 1) * (x - 2) * (x - 3)", ["x", "y"], "bitwise_only"),
            (f"hc_w{w}_sq_even", f"{p2} * (x * x - x) * (y * y - y)", ["x", "y"], "bitwise_only"),
            (f"hc_w{w}_cube_even3", f"{p3} * (x * x - x) * (y * y - y) * (z * z - z)", ["x", "y", "z"], "bitwise_only"),
            (f"hc_w{w}_xor_add_parity", f"{p2} * ((x ^ y) - (x + y)) * ((x ^ y) - (x + y))", ["x", "y"], "bitwise_only"),
            (f"hc_w{w}_mul_bit_decomp", "(x & y) * (x | y) + (x & ~y) * (~x & y) - x * y", ["x", "y"], "bitwise_only"),
            (f"hc_w{w}_carry_even", f"{p1} * ((x + y) & z) * (((x + y) & z) - 1)", ["x", "y", "z"], "arith_inside_bitwise"),
            (f"hc_w{w}_3x_even", f"{p1} * ((3 * x) & y) * (((3 * x) & y) - 1)", ["x", "y"], "arith_inside_bitwise"),
            (f"hc_w{w}_sub_or_even", f"{p1} * ((x - y) | z) * (((x - y) | z) - 1)", ["x", "y", "z"], "arith_inside_bitwise"),
        ]
        for cid, expr, vs, tier in fams:
            out.append((cid, expr, vs, w, tier))
    return out


def _gen_mutated_identity(w: int, t: int, tier: str, rng: random.Random) -> Tuple[str, str]:
    """Build a valid polynomial-MBA identity (diff == 0) then mutate 1 coefficient or 1 operator."""
    vs = ["x", "y", "z"][:t]
    x, y = vs[0], vs[1]
    z = vs[2] if t == 3 else vs[0]
    p1 = 1 << (w - 1)
    p2 = 1 << (w - 2)
    a = _rand_bitwise_atom(vs, rng, w) if tier == "bitwise_only" else _rand_arith_bitwise_atom(vs, rng, w)
    b = _rand_bitwise_atom(vs, rng, w) if tier == "bitwise_only" else _rand_arith_bitwise_atom(vs, rng, w)

    # Pick an identity template with explicit coefficient/op slots so we can cleanly mutate 1 slot
    tmpl = rng.randrange(5)
    mut_kind = rng.choice(["coeff", "op"])
    if tmpl == 0:
        # (a & b) * (a | b) + (a & ~b) * (~a & b) - a * b == 0
        if mut_kind == "coeff":
            c = rng.choice([2, 3, -1, p1 + 1])
            return f"({c} * ({a} & {b}) * ({a} | {b}) + ({a} & ~{b}) * (~{a} & {b}) - ({a}) * ({b}))", mut_kind
        op_mut = rng.choice(["|", "^"])
        return f"(({a} {op_mut} {b}) * ({a} | {b}) + ({a} & ~{b}) * (~{a} & {b}) - ({a}) * ({b}))", mut_kind
    if tmpl == 1:
        # p1 * a * (a - 1) == 0
        if mut_kind == "coeff":
            c = (p1 + rng.choice([1, -1, p2])) & ((1 << w) - 1)
            return f"({c} * ({a}) * (({a}) - 1))", mut_kind
        return f"({p1} * ({a}) * (({a}) + 2))", mut_kind
    if tmpl == 2:
        # ((a ^ b) + 2*(a & b)) * z - (a + b) * z == 0
        if mut_kind == "coeff":
            c = rng.choice([1, 3, 4])
            return f"(((({a} ^ {b}) + {c} * ({a} & {b})) * {z}) - (({a} + {b}) * {z}))", mut_kind
        op_mut = rng.choice(["|", "&"])
        return f"(((({a} {op_mut} {b}) + 2 * ({a} & {b})) * {z}) - (({a} + {b}) * {z}))", mut_kind
    if tmpl == 3:
        # (a + b)^2 - a^2 - b^2 - 2*a*b == 0
        if mut_kind == "coeff":
            c = rng.choice([1, 3, -2])
            return f"(({a} + {b}) * ({a} + {b}) - ({a}) * ({a}) - ({b}) * ({b}) - {c} * ({a}) * ({b}))", mut_kind
        return f"(({a} - {b}) * ({a} + {b}) - ({a}) * ({a}) - ({b}) * ({b}) - 2 * ({a}) * ({b}))", mut_kind
    # tmpl == 4: p2 * (a^2 - a) * (b^2 - b) == 0
    if mut_kind == "coeff":
        c = (p2 + rng.choice([1, -1])) & ((1 << w) - 1)
        return f"({c} * (({a}) * ({a}) - ({a})) * (({b}) * ({b}) - ({b})))", mut_kind
    return f"({p2} * (({a}) * ({a}) + ({a})) * (({b}) * ({b}) - ({b})))", mut_kind


def _eval_batch(tasks: List[Tuple[str, str, str, List[str], int, str, int, bool]]) -> List[dict]:
    out = []
    for kind, cid, expr, vs, w, tier, deg, check_both_compress in tasks:
        bf_zero, cex = exhaustive_is_zero(expr, vs, w)
        r = prove_zero_linear_rep(expr, w=w, var_names=vs, dim_cap=2048, state_cap=1024, timeout_s=10.0, enable_minterm_compress=True)
        agree = (r.verdict == "PROVED_EQUAL") == bf_zero if r.verdict in ("PROVED_EQUAL", "REFUTED") else False
        agree_nocomp = True
        if check_both_compress:
            r2 = prove_zero_linear_rep(
                expr,
                w=w,
                var_names=vs,
                dim_cap=2048,
                state_cap=1024,
                timeout_s=10.0,
                check_degree_annihilation=True,
                enable_minterm_compress=False,
            )
            agree_nocomp = (r2.verdict == "PROVED_EQUAL") == bf_zero if r2.verdict in ("PROVED_EQUAL", "REFUTED") else False
        out.append(
            {
                "kind": kind,
                "id": cid,
                "w": w,
                "t": len(vs),
                "tier": tier,
                "deg": deg,
                "bf_zero": bf_zero,
                "lin_verdict": r.verdict,
                "lin_reason": r.reason,
                "max_dim": r.max_dim,
                "max_rows": r.max_howell_rows,
                "ms": round(r.elapsed_ms, 3),
                "agree": agree and agree_nocomp,
                "expr": expr if not (agree and agree_nocomp) else None,
            }
        )
    return out


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--n-random", type=int, default=24000)
    ap.add_argument("--n-mutated", type=int, default=2400)
    ap.add_argument("--seed", type=int, default=20261201)
    ap.add_argument("--workers", type=int, default=2)
    args = ap.parse_args()

    assert 1 <= args.workers <= 2, "DIRECTIVE_03 Sec. 0: max 2 processes for N1"
    t0 = time.perf_counter()
    rng = random.Random(args.seed)

    all_tasks: List[Tuple[str, str, str, List[str], int, str, int, bool]] = []

    # Set B: 30 hand-crafted functionally-zero, formally-nonzero examples (checked with BOTH compress=True & False + annihilation assert)
    for cid, expr, vs, w, tier in build_handcrafted_zeros():
        all_tasks.append(("handcrafted", cid, expr, vs, w, tier, 0, True))

    # Set A: n_random across (w in {4,5,6}) x (t in {2,3}) x (tier in {bitwise_only, arith_inside_bitwise})
    combos = [(w, t, tier) for w in (4, 5, 6) for t in (2, 3) for tier in ("bitwise_only", "arith_inside_bitwise")]
    per_combo = args.n_random // len(combos)
    idx_r = 0
    for w, t, tier in combos:
        vs = ["x", "y", "z"][:t]
        for _ in range(per_combo):
            expr, deg = _gen_random_expr(w, t, tier, rng)
            # Check ~1% without minterm compress too for extra stress
            all_tasks.append(("random", f"rnd_{idx_r}", expr, vs, w, tier, deg, (idx_r % 100 == 0)))
            idx_r += 1

    # Set C: n_mutated across all 12 combos
    per_combo_m = args.n_mutated // len(combos)
    idx_m = 0
    for w, t, tier in combos:
        vs = ["x", "y", "z"][:t]
        for _ in range(per_combo_m):
            expr, mkind = _gen_mutated_identity(w, t, tier, rng)
            all_tasks.append(("mutated", f"mut_{idx_m}_{mkind}", expr, vs, w, tier, 0, (idx_m % 20 == 0)))
            idx_m += 1

    # Chunk tasks for 2 workers
    chunk_sz = 100
    batches = [all_tasks[i : i + chunk_sz] for i in range(0, len(all_tasks), chunk_sz)]

    out_jsonl = ROOT / "explore" / "n1_regular" / "results" / "n1_2_small_width.jsonl"
    out_summary = ROOT / "explore" / "n1_regular" / "results" / "n1_2_small_width_summary.json"
    out_jsonl.parent.mkdir(parents=True, exist_ok=True)

    counts = Counter()
    by_kind = {k: Counter() for k in ("handcrafted", "random", "mutated")}
    by_tier = {k: Counter() for k in ("bitwise_only", "arith_inside_bitwise")}
    by_wt = Counter()
    mismatches = []
    unknowns = []
    max_dims = []

    with out_jsonl.open("w", encoding="utf-8") as fout:
        with mp.Pool(processes=args.workers) as pool:
            for batch_res in pool.imap(_eval_batch, batches):
                for rec in batch_res:
                    fout.write(json.dumps(rec, separators=(",", ":")) + "\n")
                    counts["total"] += 1
                    k = rec["kind"]
                    by_kind[k]["total"] += 1
                    by_tier[rec["tier"]]["total"] += 1
                    by_wt[f"w{rec['w']}_t{rec['t']}"] += 1
                    if rec["bf_zero"]:
                        counts["bf_zero"] += 1
                        by_kind[k]["bf_zero"] += 1
                        by_tier[rec["tier"]]["bf_zero"] += 1
                    else:
                        counts["bf_nonzero"] += 1
                        by_kind[k]["bf_nonzero"] += 1
                    counts[f"lin_{rec['lin_verdict']}"] += 1
                    by_kind[k][f"lin_{rec['lin_verdict']}"] += 1
                    if rec["lin_verdict"] == "UNKNOWN":
                        counts["unknown"] += 1
                        if len(unknowns) < 20:
                            unknowns.append(rec)
                    elif rec["agree"]:
                        counts["agree"] += 1
                        by_kind[k]["agree"] += 1
                        by_tier[rec["tier"]]["agree"] += 1
                    else:
                        counts["disagree"] += 1
                        if len(mismatches) < 20:
                            mismatches.append(rec)
                    max_dims.append(rec["max_dim"])

    elapsed_s = time.perf_counter() - t0
    head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    dirty = bool(subprocess.check_output(["git", "status", "--porcelain", "--untracked-files=no"], cwd=ROOT, text=True).strip())
    max_dims.sort()

    def _q(arr: List[int], q: float) -> int:
        return arr[min(len(arr) - 1, max(0, int(round(q * (len(arr) - 1)))))] if arr else 0

    summary = {
        "stage": "N1-2_small_width_exhaustive",
        "git_head": head,
        "git_dirty": dirty,
        "seed": args.seed,
        "workers": args.workers,
        "elapsed_s": round(elapsed_s, 2),
        "total_cases": counts["total"],
        "disagree_count": counts["disagree"],
        "unknown_count": counts["unknown"],
        "pass_n1_2": (counts["disagree"] == 0 and counts["unknown"] == 0 and by_kind["handcrafted"]["bf_zero"] == by_kind["handcrafted"]["total"]),
        "counts": dict(sorted(counts.items())),
        "by_kind": {k: dict(sorted(v.items())) for k, v in by_kind.items()},
        "by_tier": {k: dict(sorted(v.items())) for k, v in by_tier.items()},
        "by_width_vars": dict(sorted(by_wt.items())),
        "max_dim_dist": {"median": _q(max_dims, 0.5), "p90": _q(max_dims, 0.9), "p99": _q(max_dims, 0.99), "max": max_dims[-1] if max_dims else 0},
        "mismatches": mismatches,
        "unknowns": unknowns,
        "jsonl_path": "explore/n1_regular/results/n1_2_small_width.jsonl",
        "jsonl_sha256": hashlib.sha256(out_jsonl.read_bytes()).hexdigest(),
    }
    out_summary.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(
        f"N1-2 DONE in {elapsed_s:.1f}s: total={counts['total']} "
        f"(random={by_kind['random']['total']} [zeros={by_kind['random']['bf_zero']}], "
        f"handcrafted={by_kind['handcrafted']['total']} [zeros={by_kind['handcrafted']['bf_zero']}], "
        f"mutated={by_kind['mutated']['total']} [zeros={by_kind['mutated']['bf_zero']}]), "
        f"disagree={counts['disagree']}, unknown={counts['unknown']}, pass={summary['pass_n1_2']}"
    )
    return 0 if summary["pass_n1_2"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
