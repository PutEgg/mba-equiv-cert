"""Incremental Howell normal form over Z / 2^w Z (1 <= w <= 64).

Self-contained production module for src/joint/ (migrated from explore/n1_regular/linear_rep.py
per DIRECTIVE_04A §2.1 so frozen src/joint/ has zero dependency on explore/).
"""

from __future__ import annotations

from collections import deque
from typing import Dict, List, Sequence, Tuple

import numpy as np

np.seterr(over="ignore", under="ignore")


def _v2_and_odd(x: int) -> Tuple[int, int]:
    """Return (e, odd) such that x == (1 << e) * odd with odd % 2 == 1 (x > 0)."""
    lsb = x & -x
    e = lsb.bit_length() - 1
    return e, x >> e


def _inv_odd_mod_2w(odd: int, w: int) -> int:
    """Multiplicative inverse of an odd integer modulo 2^w via Newton-Hensel lifting."""
    mask = (1 << w) - 1
    inv = 1
    bits = 1
    while bits < w:
        inv = (inv * (2 - odd * inv)) & mask
        bits <<= 1
    return inv


class HowellSubmodule:
    """Incremental Howell basis over (Z / 2^w Z)^d using uint64 vectors (supports 1 <= w <= 64)."""

    def __init__(self, d: int, w: int) -> None:
        assert 1 <= w <= 64
        self.d = d
        self.w = w
        self.mask = (1 << w) - 1
        self.mask_u64 = np.uint64(self.mask)
        # col -> (pivot_exp e, row ndarray[uint64] with row[col] == 1 << e and row[:col] == 0)
        self.pivots: Dict[int, Tuple[int, np.ndarray]] = {}

    def insert(self, vec: np.ndarray) -> None:
        """Insert a row vector into the submodule while preserving exact Howell closure."""
        w = self.w
        mask_u64 = self.mask_u64
        d = self.d
        pivots = self.pivots

        queue: deque[np.ndarray] = deque()
        r0 = np.asarray(vec, dtype=np.uint64)
        if w < 64:
            r0 = r0 & mask_u64
        queue.append(r0.copy())

        while queue:
            r = queue.popleft()
            nz = np.flatnonzero(r)
            if nz.size == 0:
                continue
            start_col = int(nz[0])
            col = start_col
            while col < d:
                val = int(r[col])
                if val == 0:
                    col += 1
                    continue
                e, odd = _v2_and_odd(val)
                existing = pivots.get(col)
                if existing is None:
                    if odd != 1:
                        inv = np.uint64(_inv_odd_mod_2w(odd, w))
                        r[col:] = r[col:] * inv
                        if w < 64:
                            r[col:] &= mask_u64
                    pivots[col] = (e, r)
                    if e > 0:
                        # Howell closure: 2^(w - e) * r zeros out col (and earlier cols)
                        shift = np.uint64(w - e)
                        ann = np.zeros(d, dtype=np.uint64)
                        ann[col + 1 :] = r[col + 1 :] << shift
                        if w < 64:
                            ann[col + 1 :] &= mask_u64
                        if np.any(ann[col + 1 :]):
                            queue.append(ann)
                    break
                pe, prow = existing
                if e < pe:
                    if odd != 1:
                        inv = np.uint64(_inv_odd_mod_2w(odd, w))
                        r[col:] = r[col:] * inv
                        if w < 64:
                            r[col:] &= mask_u64
                    pivots[col] = (e, r)
                    # Reduce old pivot row against new stronger pivot row
                    mult = np.uint64(1 << (pe - e))
                    rem = prow.copy()
                    rem[col:] = rem[col:] - mult * r[col:]
                    if w < 64:
                        rem[col:] &= mask_u64
                    if np.any(rem[col + 1 :]):
                        queue.append(rem)
                    if e > 0:
                        shift = np.uint64(w - e)
                        ann = np.zeros(d, dtype=np.uint64)
                        ann[col + 1 :] = r[col + 1 :] << shift
                        if w < 64:
                            ann[col + 1 :] &= mask_u64
                        if np.any(ann[col + 1 :]):
                            queue.append(ann)
                    break
                else:
                    # Eliminate col using existing pivot (val is divisible by 2^pe)
                    q = np.uint64(val >> pe)
                    r[col:] = r[col:] - q * prow[col:]
                    if w < 64:
                        r[col:] &= mask_u64
                    col += 1

    def canonical_matrix(self) -> np.ndarray:
        """Return the unique canonical Howell normal form matrix (upward-reduced)."""
        if not self.pivots:
            return np.zeros((0, self.d), dtype=np.uint64)
        cols = sorted(self.pivots.keys())
        rows = [self.pivots[c][1].copy() for c in cols]
        exps = [self.pivots[c][0] for c in cols]
        w = self.w
        mask_u64 = self.mask_u64
        # Upward reduction left-to-right so reducing col c does not disturb already-reduced cols < c
        for idx in range(len(cols)):
            c = cols[idx]
            e = exps[idx]
            prow = rows[idx]
            for up in range(idx):
                val = int(rows[up][c])
                q = val >> e
                if q != 0:
                    rows[up][c:] = rows[up][c:] - np.uint64(q) * prow[c:]
                    if w < 64:
                        rows[up][c:] &= mask_u64
        return np.vstack(rows)

    def generator_rows(self) -> List[np.ndarray]:
        """Return current basis rows (already a valid generating set of the exact submodule)."""
        return [self.pivots[c][1] for c in sorted(self.pivots.keys())]

    def contains(self, vec: np.ndarray) -> bool:
        """Exact membership test in the submodule (valid thanks to Howell closure!)."""
        r = np.asarray(vec, dtype=np.uint64).copy()
        w = self.w
        if w < 64:
            r &= self.mask_u64
        for col in range(self.d):
            val = int(r[col])
            if val == 0:
                continue
            existing = self.pivots.get(col)
            if existing is None:
                return False
            pe, prow = existing
            if (val & ((1 << pe) - 1)) != 0:
                return False
            q = np.uint64(val >> pe)
            r[col:] = r[col:] - q * prow[col:]
            if w < 64:
                r[col:] &= self.mask_u64
        return True


def howell_form(rows: Sequence[Sequence[int]] | np.ndarray, w: int) -> np.ndarray:
    """Compute unique canonical Howell normal form of a matrix over Z / 2^w Z."""
    arr = np.asarray(rows, dtype=np.uint64)
    if arr.ndim == 1:
        arr = arr.reshape(1, -1)
    if arr.shape[0] == 0:
        return np.zeros((0, arr.shape[1]), dtype=np.uint64)
    sub = HowellSubmodule(arr.shape[1], w)
    for i in range(arr.shape[0]):
        sub.insert(arr[i])
    return sub.canonical_matrix()
