#!/usr/bin/env python3
"""Matched CPU-time microbenchmark on all 330 public recursive pairs.

The two paths start with the same decoded, checked atom tables. Each
prepares its own reusable representation once. The test-set path also
independently certifies its selected points. Neither path times the initial
producer, JSON checks, column synthesis or I/O. See docs/REPRODUCIBILITY.md.
"""
import argparse
from concurrent.futures import ProcessPoolExecutor
import csv
from hashlib import sha256
import json
from pathlib import Path
import random
import sys
from time import process_time_ns as timer

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from experiments.characteristic import candidates, evaluate, select, combine
from experiments.check_sets import check, diagonal
from scripts.replay_paper import E2, E2_HASH
from src.parser import parse_pair
from src.joint.a6_cert import prove_a6_certified
from tools.verify_cert_standalone import verify_a6_certificate, verify_atoms_and_derivations, _proj_table

WIDTH = 64
MOD = 1 << WIDTH
BATCH = 4096
REPEATS = 3
CUTOFFS = (1, 4, 16, 64, 256, 1024, 4096)


def decode(row):
    left, right, w = row["obf"], row["out"], row["width"]
    if w != WIDTH:
        raise ValueError("Invalid word width")
    a, b, _ = parse_pair(left, right)
    proof = prove_a6_certified(a, b, w=w)
    cert = proof.cert_obj
    if not cert or not verify_a6_certificate(left, right, w, cert).ok:
        raise ValueError("Need a checked scalar proof")
    pool, _, err = verify_atoms_and_derivations(cert["atoms"], cert["derivations"],
                                               len(cert["var_names"]), w)
    if err:
        raise ValueError(err)
    return [pool[i] for i, _ in cert["potential"]["terms"]]


def direct_prepare(atoms):
    """Reachable graph. Cache all projected transitions and bit patterns."""
    names = tuple(sorted({v for a in atoms for v in a.streams}))
    projections = [_proj_table(a.streams, names) for a in atoms]
    layers = []
    states = {(0,)*len(atoms): 0}
    patterns = {}
    for i in range(WIDTH):
        later = {}
        layer = []
        for s in states:
            edges = {}
            for b in range(1 << len(names)):
                active = tuple(j+1 for j, atom in enumerate(atoms)
                               if (atom.outs[i][s[j]] >> projections[j][b]) & 1)
                idx = patterns.setdefault(active, len(patterns))
                if i+1 < WIDTH:
                    t = tuple(a.nexts[i][s[j]][projections[j][b]] for j, a in enumerate(atoms))
                    dest = later.setdefault(t, len(later))
                else:
                    dest = 0
                edges[idx, dest] = None
            layer.append(tuple(edges))
        layers.append(((1 << (WIDTH-i))-1, layer))
        states = later
    return tuple(patterns), list(reversed(layers))


def direct(graph, coeffs):
    patterns, layers = graph
    weights = [None]*len(patterns)
    suffix = [0]
    for mask, layer in layers:
        here = []
        for edges in layer:
            first = None
            for key, dest in edges:
                value = weights[key]
                if value is None:
                    value = sum(coeffs[j] for j in patterns[key])
                    weights[key] = value
                out = (value + 2*suffix[dest]) & mask
                if first is None:
                    first = out
                elif out != first:
                    return False
            here.append(first)
        suffix = here
    return (coeffs[0]+suffix[0]) % MOD == 0


def points_prepare(atoms):
    samples, _ = candidates(atoms, WIDTH)
    rows = list(samples)
    points = [samples[rows[i]] for i, _ in select(rows, WIDTH)]
    check(points, atoms, WIDTH)
    return [evaluate(atoms, WIDTH, pt) for pt in points]


def via_points(matrix, coeffs):
    return all(combine(coeffs, r, WIDTH) == 0 for r in matrix)


def columns(matrix, idx):
    """Uniform combination of kernel generators, paired with a failing column."""
    exps, q = diagonal(matrix, WIDTH)
    d = len(matrix[0])
    exps.extend([WIDTH]*(d-len(exps)))
    live = [j for j in range(1, d) if any(row[j] for row in matrix)]
    if not live:
        raise ValueError("No active column for a perturbation")
    rng = random.Random(770099+idx)
    workload = []
    for _ in range(BATCH//2):
        coeff = [rng.getrandbits(e) << (WIDTH-e) for e in exps]
        good = tuple(sum(t*s for t, s in zip(row, coeff, strict=True)) % MOD for row in q)
        wrong = list(good)
        j = rng.choice(live)
        wrong[j] = (wrong[j]+1) % MOD
        workload.extend([(good, True), (tuple(wrong), False)])
    return workload


def duration(prepare, atoms):
    start = timer()
    rep = prepare(atoms)
    return rep, timer()-start


def query_times(fn, obj, work):
    result = []
    start = timer()
    for i, (c, expect) in enumerate(work, 1):
        if fn(obj, c) != expect:
            raise ValueError("Wrong query result")
        if i in CUTOFFS:
            result.append(timer()-start)
    return result


def benchmark(job):
    idx, row = job
    atoms = decode(row)
    observations = {"graph": [], "tests": []}
    for rep in range(REPEATS):
        # Alternate construction and query order by pair and repetition.
        choices = [("graph", direct_prepare, direct), ("tests", points_prepare, via_points)]
        if (idx+rep) % 2:
            choices.reverse()
        made = {key: duration(prep, atoms) for key, prep, fn in choices}
        work = columns(made["tests"][0], idx)
        for key, _, fn in choices:
            obj, setup = made[key]
            q = query_times(fn, obj, work)
            observations[key].append([setup]+q)
    distinct = len({coeffs for coeffs, _ in work})
    return [[idx, rep, distinct, *observations["graph"][rep], *observations["tests"][rep]]
            for rep in range(REPEATS)]


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--output", type=Path, required=True, help="New CSV file")
    ap.add_argument("--limit", type=int, help="Only for local smoke testing")
    ap.add_argument("--workers", type=int, default=4, choices=range(1, 9))
    args = ap.parse_args()
    if sha256(E2.read_bytes()).hexdigest() != E2_HASH:
        raise ValueError("Unexpected E2 input")
    rows = [(idx, json.loads(line)) for idx, line in enumerate(E2.read_bytes().splitlines())]
    selected = [(idx, r) for idx, r in rows if r["qid"].startswith("E2:rec:")]
    if len(selected) != 330:
        raise ValueError("Expected all 330 recursive rows")
    names = ["row", "rep", "distinct"]+[f"{key}_{measure}_ns" for key in ("graph", "tests")
                           for measure in ("setup", *CUTOFFS)]
    with args.output.open("x", encoding="ascii", newline="") as out, ProcessPoolExecutor(args.workers) as pool:
        w = csv.writer(out, lineterminator="\n")
        w.writerow(names)
        for k, results in enumerate(pool.map(benchmark, selected[:args.limit]), 1):
            w.writerows(results)
            if k % 10 == 0 or k == 1:
                out.flush()
                print(f"{k} pairs", file=sys.stderr, flush=True)


if __name__ == "__main__":
    main()
