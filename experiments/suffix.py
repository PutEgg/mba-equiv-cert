#!/usr/bin/env python3
"""Build a minimum set by keeping evaluations of individual atom states.

At a cut, a column (stored here as a tuple) contains the intercept and
the suffix outputs of all local states. Never enumerate joint states.
Run the independent graph-based check only *after* selecting the points.
"""
from argparse import ArgumentParser
from concurrent.futures import ProcessPoolExecutor
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from experiments.characteristic import select, evaluate
from experiments.check_sets import check, separators
from tools.verify_cert_standalone import VerifiedAtom, verify_a6_certificate, verify_atoms_and_derivations

E2 = ROOT / "data/third_party/mba_obfuscator/e2_64.jsonl"
SHA = "0a8b48d96a551c3703b3fa7f6c4765edd3a15b54a3706c339382e43f4ba20d9c"


def packed_select(rows):
    """Pivot indices for word width 64. Unsigned arithmetic wraps in the word ring."""
    import numpy as np
    if not rows:
        return []
    a = np.array(rows, dtype=np.uint64)
    selected = []
    while True:
        # Minimum 2-adic valuation in the whole block, with prior rows/cols cleared.
        per_column = np.bitwise_or.reduce(a, axis=0)
        union = int(np.bitwise_or.reduce(per_column))
        if not union:
            break
        low = union & -union
        j = int(np.argmax(per_column & np.uint64(low)))
        i = int(np.argmax(a[:, j] & np.uint64(low)))
        exp = low.bit_length()-1
        selected.append((i, exp))
        odd = int(a[i, j]) >> exp
        inv = np.uint64(pow(odd, -1, 1 << 64))
        pivot = a[i] * inv
        a[i].fill(0)
        rij = np.flatnonzero(a[:, j])
        if rij.size:
            coeff = a[rij, j] >> np.uint64(exp)
            nz = np.flatnonzero(pivot)
            if 3*nz.size < a.shape[1]:
                a[rij[:, None], nz] -= coeff[:, None]*pivot[nz]
            else:
                a[rij] -= coeff[:, None]*pivot
    return selected


def reduce_rows(samples, width, packed):
    """Retain input witnesses along with their original vectors."""
    rows = list(samples)
    chosen = packed_select(rows) if packed and width == 64 and len(rows) > 48 else select(rows, width)
    return [(rows[i], samples[rows[i]]) for i, _ in chosen]


def suffix(atoms, width, packed=False, witness=None):
    """Return points, raw extensions, maximum number of coordinates and peak rank."""
    if width < 1 or any(a.width != width for a in atoms):
        raise ValueError("Inconsistent widths")
    streams = sorted({s for a in atoms for s in a.streams})
    alphabet = [(tuple((b >> j) & 1 for j in range(len(streams))),
                 tuple(sum(((b >> streams.index(s)) & 1) << k for k, s in enumerate(a.streams))
                       for a in atoms)) for b in range(1 << len(streams))]
    retained = [((1,), (0,)*len(streams))]
    trace = []
    later = None
    extensions = 0
    peak_dim = peak_rank = 1
    for i in reversed(range(width)):
        starts = []
        dim = 1
        for a in atoms:
            starts.append(dim)
            dim += len(a.outs[i])
        peak_dim = max(peak_dim, dim)
        extensions += len(alphabet)*len(retained)
        samples = {}
        for bits, local in alphabet:
            emit = tuple((out >> s) & 1 for a, s in zip(atoms, local, strict=True)
                         for out in a.outs[i])
            if later is None:
                samples.setdefault((1, *emit), bits)
                continue
            dest = tuple(offset+trans[s] for offset, a, s in zip(later, atoms, local, strict=True)
                         for trans in a.nexts[i])
            for tail, assignment in retained:
                vector = (1, *(b + 2*tail[j] for b, j in zip(emit, dest, strict=True)))
                if vector not in samples:
                    samples[vector] = tuple(b + 2*x for b, x in zip(bits, assignment, strict=True))
        if witness is not None:
            tails = {assignment: j for j, (_, assignment) in enumerate(retained)}
        retained = reduce_rows(samples, width, packed)
        if witness is not None:
            trace.append([[sum((v & 1) << b for b, v in enumerate(point)),
                           tails[tuple(v >> 1 for v in point)]] for _, point in retained])
        if not 1 <= len(retained) <= dim:
            raise ValueError("Invalid residual basis")
        peak_rank = max(peak_rank, len(retained))
        later = starts
    # The coefficient space sees just the initial state of each atom.
    root = {(1, *(r[j] for j in later)): p for r, p in retained}
    selected = reduce_rows(root, width, packed)
    if any(row != evaluate(atoms, width, point) for row, point in selected):
        raise ValueError("Bad realizing input")
    if witness is not None:
        idx = {point: j for j, (_, point) in enumerate(retained)}
        witness.update(format="suffix-span-1", width=width, layers=trace[::-1],
                       root=[idx[p] for row, p in selected],
                       separation=separators([row for row, p in selected], width))
    return [point for row, point in selected], extensions, peak_dim, peak_rank


def delayed_atoms(m):
    """Each atom holds input bit j and emits it only in the final column."""
    if m < 1:
        raise ValueError("Need at least one atom")
    width = m+1
    atoms = []
    for j in range(m):
        outs = tuple((0,) if i <= j else ((0, 3) if i == m else (0, 0))
                     for i in range(width))
        nexts = tuple(((0, 0),) if i < j else (((0, 1),) if i == j else ((0, 0), (1, 1)))
                      for i in range(m))
        atoms.append(VerifiedAtom(j, width, (0,), outs, nexts))
    return atoms


def delayed(m):
    atoms = delayed_atoms(m)
    width = m+1
    points, raw, dim, rank = suffix(atoms, width)
    if len(points) != width or raw != m*(m+1)+2 or rank != width or dim != 1+2*m:
        raise ValueError("Failed delayed-bit example")
    rows = [evaluate(atoms, width, p) for p in points]
    separators(rows, width)
    for (x,), row in zip(points, rows, strict=True):
        if any(row[j+1] != ((x >> j) & 1) << m for j in range(m)):
            raise ValueError("Incorrect delayed outputs")
    return atoms, points, raw


def inspect(job):
    row, packed = job
    from src.parser import parse_pair
    from src.joint.a6_cert import prove_a6_certified
    w = row["width"]
    left, right = row["obf"], row["out"]
    a, b, _ = parse_pair(left, right)
    proof = prove_a6_certified(a, b, w=w)
    if proof.verdict != "PROVED_EQUAL":
        return None
    cert = proof.cert_obj
    if not verify_a6_certificate(left, right, w, cert).ok:
        raise ValueError("Unverified atom list")
    pool, _, err = verify_atoms_and_derivations(cert["atoms"], cert["derivations"],
                                               len(cert["var_names"]), w)
    if err:
        raise ValueError(err)
    atoms = [pool[j] for j, _ in cert["potential"]["terms"]]
    pts, raw, dim, rank = suffix(atoms, w, packed)
    k, even = check(pts, atoms, w)
    separators([evaluate(atoms, w, p) for p in pts], w)
    return [raw, dim, rank, k, even]


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--input", type=Path, nargs="+", default=[E2])
    ap.add_argument("--workers", type=int, choices=range(1, 9), default=4)
    ap.add_argument("--output", type=Path)
    ap.add_argument("--packed", action="store_true", help="Use NumPy uint64 for large 64-bit blocks")
    ap.add_argument("--delayed", type=int, help="Run the delayed-bit example only", metavar="M")
    args = ap.parse_args()
    if args.delayed is not None:
        if not 1 <= args.delayed <= 128:
            ap.error("Choose a delayed-bit count between 1 and 128")
        atoms, points, count = delayed(args.delayed)
        print(f"{len(atoms)} atoms, {len(points)} points, {count} extensions")
        return
    if args.output and args.output.exists():
        ap.error("Choose a new output path")
    if args.input == [E2] and sha256(E2.read_bytes()).hexdigest() != SHA:
        raise ValueError("E2 digest mismatch")
    rows = [json.loads(line) for path in args.input for line in path.read_bytes().splitlines()
            if line.strip()]
    with ProcessPoolExecutor(args.workers) as pool:
        jobs = ((row, args.packed) for row in rows)
        results = []
        for count, result in enumerate(pool.map(inspect, jobs, chunksize=2), 1):
            results.append(result)
            if count % 100 == 0:
                print(f"{count}/{len(rows)}", file=sys.stderr, flush=True)
    print(len(rows), "pairs,", sum(x is not None for x in results), "direct proofs")
    if args.output:
        with args.output.open("x", encoding="ascii", newline="\n") as f:
            json.dump(results, f, separators=(",", ":"))
            f.write("\n")


if __name__ == "__main__":
    main()
