#!/usr/bin/env python3
"""Create or replay a suffix-span witness on a fixed list of bit-serial atoms.

The default atom list is the public split-mask example. --delayed M uses
the paper's delayed bits. --input runs a post-hoc audit on a JSONL corpus.
"""
from argparse import ArgumentParser
from concurrent.futures import ProcessPoolExecutor
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from experiments.local_verify import replay
from experiments.minimum import EXAMPLE, LEFT, RIGHT
from experiments.suffix import delayed_atoms, suffix
from experiments.characteristic import evaluate
from tools.verify_cert_standalone import verify_a6_certificate, verify_atoms_and_derivations


def compact(obj):
    return json.dumps(obj, separators=(",", ":")).encode("ascii") + b"\n"


def bound_atoms(left, right, w, cert):
    result = verify_a6_certificate(left, right, w, cert)
    if not result.ok:
        raise ValueError(f"Invalid original carry certificate: {result.error}")
    pool, _, err = verify_atoms_and_derivations(cert["atoms"], cert["derivations"],
                                               len(cert["var_names"]), w)
    if err:
        raise ValueError(err)
    return [pool[j] for j, _ in cert["potential"]["terms"]]


def build(atoms, width, packed=False):
    proof = {}
    pts, ext, dim, rank = suffix(atoms, width, packed, proof)
    wire = compact(proof)
    words, rows, count = replay(atoms, width, json.loads(wire))
    if words != pts or count != ext or any(row != evaluate(atoms, width, p)
                                          for p, row in zip(words, rows, strict=True)):
        raise ValueError("Reconstructed assignments or evaluations disagree")
    return wire, [len(pts), ext, dim, rank, len(wire)-1]


def audit(row):
    from src.parser import parse_pair
    from src.joint.a6_cert import prove_a6_certified
    left, right, w = row["obf"], row["out"], row["width"]
    a, b, _ = parse_pair(left, right)
    result = prove_a6_certified(a, b, w=w)
    if result.verdict != "PROVED_EQUAL":
        return None
    atoms = bound_atoms(left, right, w, result.cert_obj)
    return build(atoms, w, packed=True)[1]


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--delayed", type=int, metavar="M")
    ap.add_argument("--save", type=Path, help="Write the generated witness to a new file")
    ap.add_argument("--check", type=Path, help="Check a supplied witness instead of constructing it")
    ap.add_argument("--input", type=Path, help="Audit a 64-bit JSONL collection")
    ap.add_argument("--output", type=Path, help="New numerical output file for the corpus audit")
    ap.add_argument("--workers", type=int, choices=range(1, 9), default=4)
    args = ap.parse_args()
    if args.input is not None:
        if args.delayed is not None or args.save or args.check or not args.output or args.output.exists():
            ap.error("A collection requires a fresh --output and no single-example arguments")
        rows = [json.loads(line) for line in args.input.read_bytes().splitlines() if line.strip()]
        if not rows or any(x["width"] != 64 for x in rows):
            ap.error("Expected a nonempty 64-bit collection")
        with ProcessPoolExecutor(args.workers) as pool:
            jobs = [pool.submit(audit, row) for row in rows]
            results = [None]*len(jobs)
            from concurrent.futures import as_completed
            positions = {job: i for i, job in enumerate(jobs)}
            for n, job in enumerate(as_completed(jobs), 1):
                results[positions[job]] = job.result()
                if n % 100 == 0:
                    print(f"{n}/{len(rows)}", file=sys.stderr, flush=True)
        print(len(rows), "pairs,", sum(x is not None for x in results), "local checks")
        with args.output.open("xb") as f:
            f.write(compact(results))
        return
    if args.output or (args.save and args.check):
        ap.error("Use --output only with --input. Choose --save or --check.")
    if args.delayed is None:
        w = 4
        atoms = bound_atoms(LEFT, RIGHT, w, json.loads(EXAMPLE.read_bytes()))
    else:
        if not 1 <= args.delayed <= 128:
            ap.error("Choose a delayed-bit count between 1 and 128")
        w = args.delayed+1
        atoms = delayed_atoms(args.delayed)
    try:
        wire = args.check.read_bytes() if args.check else build(atoms, w)[0]
        points, _, count = replay(atoms, w, json.loads(wire))
        if args.save:
            with args.save.open("xb") as f:
                f.write(wire)
        print(json.dumps(dict(width=w, atoms=len(atoms), minimum=len(points),
                              extensions=count, points=points)))
    except (OSError, ValueError) as err:
        ap.error(str(err))


if __name__ == "__main__":
    main()
