#!/usr/bin/env python3
"""Standalone exhaustive verification of Howell normal form over Z / 2^w Z (DIRECTIVE_03 N1-2).

Directly compares howell_form(A, w) against brute-force enumeration of ALL elements of the
generated R_w-submodule span(A) on small dimensions (w in {2, 3, 4}, d in {2, 3, 4}).
Also verifies all 4 canonical Howell invariants and permutation/row-operation invariance.
"""

from __future__ import annotations

import json
import random
import subprocess
import sys
import time
from collections import deque
from pathlib import Path
from typing import Set, Tuple

import numpy as np

ROOT = Path(__file__).resolve().parent.parent.parent
sys.path.insert(0, str(ROOT))

from explore.n1_regular.linear_rep import HowellSubmodule, howell_form


def brute_force_submodule_elements(rows: np.ndarray, w: int) -> Set[Tuple[int, ...]]:
    """Enumerate EVERY element of span_{Z/2^w Z}(rows) by BFS closure under +row_i."""
    mod = 1 << w
    d = rows.shape[1]
    zero = (0,) * d
    gens = [tuple(int(x) % mod for x in rows[i]) for i in range(rows.shape[0])]
    seen: Set[Tuple[int, ...]] = {zero}
    q: deque[Tuple[int, ...]] = deque([zero])
    while q:
        cur = q.popleft()
        for g in gens:
            nxt = tuple((cur[j] + g[j]) % mod for j in range(d))
            if nxt not in seen:
                seen.add(nxt)
                q.append(nxt)
    return seen


def verify_howell_invariants(H: np.ndarray, w: int) -> None:
    mod = 1 << w
    k, d = H.shape
    prev_col = -1
    piv_cols = []
    piv_exps = []
    for r in range(k):
        nz = np.flatnonzero(H[r])
        assert nz.size > 0, "Zero row in canonical Howell form"
        col = int(nz[0])
        assert col > prev_col, f"Pivot columns not strictly increasing: {prev_col} -> {col}"
        prev_col = col
        pval = int(H[r, col])
        assert pval > 0 and (pval & (pval - 1)) == 0 and pval < mod, f"Pivot {pval} is not 2^e"
        e = pval.bit_length() - 1
        piv_cols.append(col)
        piv_exps.append(e)
        # Entries above pivot in [0, 2^e - 1]
        for up in range(r):
            assert 0 <= int(H[up, col]) < pval, f"Above-pivot entry {H[up, col]} >= {pval}"

    # Howell closure property: for each row r with e > 0, 2^(w-e) * H[r] lies in span of rows > r
    for r in range(k):
        e = piv_exps[r]
        if e > 0:
            ann = (H[r] << np.uint64(w - e)) & np.uint64(mod - 1)
            assert int(ann[piv_cols[r]]) == 0
            below = HowellSubmodule(d, w)
            for r2 in range(r + 1, k):
                below.insert(H[r2])
            assert below.contains(ann), f"Howell closure violated on row {r}"


def main() -> int:
    t0 = time.perf_counter()
    rng = random.Random(20261201)
    total = 0
    edge_cases = [
        # Classic non-field Howell closure trap: [(2, 1)] mod 16 generates (0, 8)
        (4, [[2, 1]]),
        (4, [[2, 1], [0, 8]]),
        (4, [[4, 2, 1], [2, 3, 0]]),
        (4, [[0, 0, 0]]),
        (3, [[2, 2, 1], [4, 0, 2], [6, 2, 3]]),
        (2, [[2, 1], [1, 2]]),
        (4, [[8, 4, 2, 1]]),
    ]

    for w, mat in edge_cases:
        A = np.array(mat, dtype=np.uint64)
        H = howell_form(A, w)
        verify_howell_invariants(H, w)
        sA = brute_force_submodule_elements(A, w)
        sH = brute_force_submodule_elements(H, w)
        assert sA == sH, f"Edge case mismatch w={w} A={mat}"
        total += 1

    # Random matrices over w in {2, 3, 4}, d in {2, 3} (and w in {2, 3}, d = 4 where |span| <= 4096)
    configs = [
        (2, 2, 150),
        (2, 3, 150),
        (2, 4, 100),
        (3, 2, 150),
        (3, 3, 150),
        (3, 4, 80),
        (4, 2, 200),
        (4, 3, 120),
    ]
    max_span_checked = 0
    for w, d, count in configs:
        mod = 1 << w
        for _ in range(count):
            n_rows = rng.randint(1, d + 2)
            A = np.zeros((n_rows, d), dtype=np.uint64)
            for i in range(n_rows):
                for j in range(d):
                    # Bias toward powers of 2 and zero divisors to stress Howell closure!
                    mode = rng.randrange(3)
                    if mode == 0:
                        A[i, j] = rng.randrange(mod)
                    elif mode == 1:
                        A[i, j] = (1 << rng.randrange(w)) * rng.randrange(mod) % mod
                    else:
                        A[i, j] = 0
            H = howell_form(A, w)
            verify_howell_invariants(H, w)

            # Check canonical uniqueness under row shuffling and unimodular/redundant row ops
            perm = list(range(n_rows))
            rng.shuffle(perm)
            B = A[perm].copy()
            if n_rows >= 2:
                B = np.vstack([B, ((B[0] * np.uint64(3) + B[1] * np.uint64(2)) & np.uint64(mod - 1))])
            H2 = howell_form(B, w)
            assert np.array_equal(H, H2), f"Canonical uniqueness failed for w={w}, d={d}"

            # Check exact submodule element set equality against brute-force BFS!
            sA = brute_force_submodule_elements(A, w)
            sH = brute_force_submodule_elements(H, w)
            assert sA == sH, f"Submodule span mismatch! |sA|={len(sA)}, |sH|={len(sH)}"
            if len(sA) > max_span_checked:
                max_span_checked = len(sA)

            # Verify contains() matches exact membership on 32 random probes
            sub = HowellSubmodule(d, w)
            for i in range(n_rows):
                sub.insert(A[i])
            for _p in range(32):
                v = tuple(rng.randrange(mod) for _ in range(d))
                assert sub.contains(np.array(v, dtype=np.uint64)) == (v in sA), f"contains() wrong for {v}"
            total += 1

    head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    dirty = bool(subprocess.check_output(["git", "status", "--porcelain", "--untracked-files=no"], cwd=ROOT, text=True).strip())
    out = {
        "test": "N1-2_howell_exhaustive_submodule_test",
        "git_head": head,
        "git_dirty": dirty,
        "total_matrices_tested": total,
        "discrepancies": 0,
        "max_submodule_cardinality_enumerated": max_span_checked,
        "pass": True,
        "elapsed_s": round(time.perf_counter() - t0, 3),
    }
    out_path = ROOT / "explore" / "n1_regular" / "results" / "n1_2_howell_test.json"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(f"HOWELL EXHAUSTIVE TEST PASSED: {total} matrices, 0 discrepancies, max |span|={max_span_checked}, {out['elapsed_s']}s")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
