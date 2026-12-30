#!/usr/bin/env python3
"""Minimum sets of inputs for all affine combinations of a fixed atom list.

This experiment is separate from the frozen producer and verifiers. Use
--input for 64-bit pairs (by default the bundled E2 files). A non-carry
proof is outside the measurement. Automatic checking of an equality never
relies on an unchecked sample.
"""
import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from tools.verify_cert_standalone import (verify_a6_certificate, verify_atoms_and_derivations,
                                          _proj_table)
from experiments.check_sets import check, separators


def select(rows, w):
    """Indices of original rows and valuations of pivots over Z/(2^w).

    Scale a minimum-valuation pivot by an odd unit. It divides the entire
    remaining matrix. Clear its column, then discard the row and column.
    Clearing its row by column operations cannot change the remaining block.
    A selected row is its original times a unit plus earlier selected rows.
    """
    mod = 1 << w
    mask = mod - 1
    active = [(idx, list(row)) for idx, row in enumerate(rows) if any(row)]
    chosen = []
    while active:
        best = mod
        for k, (_, row) in enumerate(active):
            for j, x in enumerate(row):
                if x and (x & -x) < best:
                    best, r, c = x & -x, k, j
                    if best == 1:
                        break
            if best == 1:
                break
        idx, pivot = active.pop(r)
        exp = best.bit_length() - 1
        chosen.append((idx, exp))
        inv = pow(pivot.pop(c) >> exp, -1, mod)
        pivot = [(x * inv) & mask for x in pivot]
        rest = []
        for idx, row in active:
            q = row.pop(c) >> exp
            if q:
                row = [(a - q*b) & mask for a, b in zip(row, pivot, strict=True)]
            if any(row):
                rest.append((idx, row))
        active = rest
    return chosen


def combine(c, row, w):
    return sum(x*y for x, y in zip(c, row, strict=True)) % (1 << w)


def candidates(atoms, w):
    """Map distinct rows (including intercept) to one realizing assignment.

    Assignments are tuples of words for the sorted union of active streams.
    Emit a zero suffix after each edge of one prefix per reachable state.
    Inactive variables may all be set to zero.
    """
    streams = tuple(sorted({s for atom in atoms for s in atom.streams}))
    project = [_proj_table(a.streams, streams) for a in atoms]
    end = (0,) * len(atoms)
    # Absolute contribution of bits i..w-1 if the suffix is all zero.
    zero = []
    for atom in atoms:
        tail = [None] * w
        for i in reversed(range(w)):
            tail[i] = [((out & 1) << i) +
                       (tail[i+1][atom.nexts[i][q][0]] if i+1 < w else 0)
                       for q, out in enumerate(atom.outs[i])]
        zero.append(tail)
    alphabet = range(1 << len(streams))
    prefixes = {end: ((0,) * len(streams), end)}
    samples = {}
    edges = 0
    for i in range(w):
        after = {}
        for state, (assignment, low) in prefixes.items():
            for a in alphabet:
                edges += 1
                local = [p[a] for p in project]
                outputs = tuple(v | (((atom.outs[i][q] >> s) & 1) << i)
                                for v, atom, q, s in zip(low, atoms, state, local, strict=True))
                if i+1 < w:
                    nxt = tuple(atom.nexts[i][q][s]
                                for atom, q, s in zip(atoms, state, local, strict=True))
                    row = (1, *(v | z[i+1][q]
                                for v, z, q in zip(outputs, zero, nxt, strict=True)))
                else:
                    nxt = end
                    row = (1, *outputs)
                if row not in samples or nxt not in after:
                    vec = tuple(v | (((a >> j) & 1) << i) for j, v in enumerate(assignment))
                    samples.setdefault(row, vec)
                    after.setdefault(nxt, (vec, outputs))
        prefixes = after
    return samples, edges


def evaluate(atoms, w, assignment):
    streams = sorted({s for atom in atoms for s in atom.streams})
    env = dict(zip(streams, assignment, strict=True))
    result = [1]
    for atom in atoms:
        q = word = 0
        for i in range(w):
            a = sum(((env[s] >> i) & 1) << j for j, s in enumerate(atom.streams))
            word |= ((atom.outs[i][q] >> a) & 1) << i
            if i+1 < w:
                q = atom.nexts[i][q][a]
        result.append(word)
    return tuple(result)


def from_proof(left, right, w, cert, *, grouping=False):
    outcome = verify_a6_certificate(left, right, w, cert)
    if not outcome.ok:
        raise ValueError(outcome.error)
    pool, _, error = verify_atoms_and_derivations(cert["atoms"], cert["derivations"],
                                                 len(cert["var_names"]), w)
    if error:
        raise ValueError(error)
    p = cert["potential"]
    terms = p["terms"]
    atoms = [pool[a] for a, _ in terms]
    coeffs = [p["K"], *(c for _, c in terms)]
    samples, edges = candidates(atoms, w)
    rows = list(samples)
    chosen = select(rows, w)
    points = []
    for k, _ in chosen:
        pt = samples[rows[k]]
        if evaluate(atoms, w, pt) != rows[k] or combine(coeffs, rows[k], w):
            raise ValueError("Bad selected input or coefficient mismatch")
        points.append(pt)
    # A nonempty active support with nonzero coefficients supplies a
    # nonzero annihilator. A square matrix can still have nonunit pivots.
    if not chosen or len(chosen) > len(atoms)+1:
        raise ValueError("Dimension bound failed")
    if terms and len(chosen) == len(atoms)+1 and all(e == 0 for _, e in chosen):
        raise ValueError("Nonzero relation against an invertible evaluation matrix")
    k, nonunits = check(points, atoms, w)
    if (k, nonunits) != (len(chosen), sum(e > 0 for _, e in chosen)):
        raise ValueError("Independent matrix check disagrees")
    separators([rows[i] for i, _ in chosen], w)
    result = [len(atoms), edges, len(rows), k, nonunits]
    if grouping and atoms:
        # Preserve term order and input indices. Ignore only atom IDs and
        # display names. Never export digests of the private rows.
        shape = [(a.width, a.streams, a.outs, a.nexts) for a in atoms]
        key = sha256(json.dumps(shape, separators=(",", ":")).encode("ascii")).digest()
        return result, (key, tuple(coeffs))
    return result, None if grouping else points


def inspect(job):
    row, grouping = job
    from src.parser import parse_pair
    from src.joint.a6_cert import prove_a6_certified
    w = row["width"]
    left, right = row["obf"], row["out"]
    a, b, _ = parse_pair(left, right)
    proof = prove_a6_certified(a, b, w=w)
    if proof.verdict != "PROVED_EQUAL":
        return None, None
    data, extra = from_proof(left, right, w, proof.cert_obj, grouping=grouping)
    return data, extra if grouping else None


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--input", type=Path, nargs="+",
                    default=[ROOT / "data/third_party/mba_obfuscator/e2_64.jsonl"])
    ap.add_argument("--workers", type=int, choices=range(1, 9), default=4)
    ap.add_argument("--output", type=Path)
    ap.add_argument("--groups", type=Path, help="Optional grouped indices for observed coefficient reuse")
    args = ap.parse_args()
    if (args.output and args.output.exists()) or (args.groups and args.groups.exists()):
        ap.error("Choose a new output path")
    if args.groups and args.output and args.groups.resolve() == args.output.resolve():
        ap.error("Choose two distinct paths")
    rows = [json.loads(line) for path in args.input for line in path.read_bytes().splitlines()
            if line.strip()]
    with ProcessPoolExecutor(args.workers) as pool:
        reports = list(pool.map(inspect, ((row, bool(args.groups)) for row in rows), chunksize=4))
    results = [data for data, _ in reports]
    if args.groups:
        shapes, queries = {}, {}
        with args.groups.open("x", encoding="ascii", newline="\n") as f:
            f.write("support,column_id\n")
            for _, key in reports:
                if key is None:
                    f.write("0,0\n")
                else:
                    shape = shapes.setdefault(key[0], len(shapes)+1)
                    query = queries.setdefault(key, len(queries)+1)
                    f.write(f"{shape},{query}\n")
    print("pairs:", len(rows), "direct carry:", sum(r is not None for r in results))
    print("minimum set sizes:", sorted(Counter(r[3] for r in results if r).items()))
    if args.output:
        with args.output.open("x", encoding="ascii") as out:
            json.dump(results, out, separators=(",", ":"))
            out.write("\n")


if __name__ == "__main__":
    main()
