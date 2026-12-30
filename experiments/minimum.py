#!/usr/bin/env python3
"""Select, recheck and query a minimum set for a certified carry expression.

Defaults to the public 4-bit example. Only the optional --points file
is used to transport a proposed set. The original pair, width and proof
are supplied separately. No external packages are needed.
"""
from argparse import ArgumentParser
from pathlib import Path
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from experiments.characteristic import combine, evaluate, from_proof
from experiments.check_sets import check, separators
from tools.verify_cert_standalone import verify_a6_certificate, verify_atoms_and_derivations

EXAMPLE = ROOT / "docs/examples/a6_w4_carry_split.cert.json"
LEFT = "((x+y)&z)+((x+y)&~z)"
RIGHT = "x+y"


def inspect(left, right, width, cert, points=None, columns=()):
    bound = verify_a6_certificate(left, right, width, cert)
    if not bound.ok:
        raise ValueError(f"Input certificate rejected: {bound.error}")
    pool, _, err = verify_atoms_and_derivations(cert["atoms"], cert["derivations"],
                                               len(cert["var_names"]), width)
    if err:
        raise ValueError(err)
    terms = cert["potential"]["terms"]
    atoms = [pool[i] for i, _ in terms]
    streams = sorted({s for atom in atoms for s in atom.streams})
    if points is None:
        _, points = from_proof(left, right, width, cert)
        points = [list(p) for p in points]
    valid = (type(points) is list and 0 < len(points) <= len(atoms)+1 and
             all(type(p) is list and len(p) == len(streams) and
                 all(type(x) is int and 0 <= x < 1 << width for x in p) for p in points))
    if not valid:
        raise ValueError("Expected a nonempty list of in-range word tuples")
    k, even = check(points, atoms, width)
    rows = [list(evaluate(atoms, width, p)) for p in points]
    witness = separators(rows, width)
    original = [cert["potential"]["K"], *(c for _, c in terms)]
    if any(combine(original, r, width) for r in rows):
        raise ValueError("Checked relation does not vanish")
    results = []
    for col in columns:
        if len(col) != len(atoms)+1 or not all(type(x) is int for x in col):
            raise ValueError(f"Expected {len(atoms)+1} integer coefficients including the offset")
        item = {"coefficients": list(col), "vanishes": True}
        for p, row in zip(points, rows, strict=True):
            residue = combine(col, row, width)
            if residue:
                item.update(vanishes=False, assignment=p, value=residue)
                break
        results.append(item)
    return dict(width=width, active_variables=[cert["var_names"][i] for i in streams],
                atom_ids=[i for i, _ in terms], original=original, minimum=k, nonunits=even,
                points=points, rows=rows, separation_matrix=witness, answers=results)


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--obf", default=LEFT)
    ap.add_argument("--out", default=RIGHT)
    ap.add_argument("--width", type=int, default=4)
    ap.add_argument("--cert", type=Path, default=EXAMPLE, help="An A6 certificate in JSON")
    ap.add_argument("--points", type=Path, help="Recheck this JSON array of assignments instead of selecting")
    ap.add_argument("--save", type=Path, help="Write only the points to a new JSON file")
    ap.add_argument("--column", nargs="+", type=int, action="append", default=[],
                    help="Offset followed by one coefficient per active atom, in proof order")
    args = ap.parse_args()
    try:
        points = None
        if args.points is not None:
            points = json.loads(args.points.read_bytes())
            if points is None:
                raise ValueError("Expected an array of points")
        data = inspect(args.obf, args.out, args.width, json.loads(args.cert.read_bytes()),
                       points, args.column)
        if args.save:
            with args.save.open("x", encoding="ascii") as f:
                f.write(json.dumps(data["points"])+"\n")
        print(json.dumps(data, indent=2))
    except (OSError, ValueError) as err:
        ap.error(str(err))


if __name__ == "__main__":
    main()
