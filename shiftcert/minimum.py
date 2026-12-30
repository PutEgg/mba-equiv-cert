"""Minimum input sets for affine relations of fixed, carry-free Boolean/shift words.

The resulting points are actual inputs. No unconstrained arithmetic boundary
is permitted. Each annihilator check uses the separate equality consumer.
"""
import argparse
import json

from experiments.characteristic import select
from experiments.check_sets import decompose, separators
from .cover import Projection, Ring
from .terms import parse, inputs, subterms, evaluate
from .prove import prove


def prepare(words, width):
    if not 1 <= len(words) <= 32:
        raise ValueError("use 1..32 Boolean/shift words")
    trees = [parse(s, width) for s in words]
    if any(t[0] not in ("v", "n", "&", "|", "^", "~", "<<", ">>")
           for root in trees for t in subterms(root)):
        raise ValueError("arithmetic boundaries need not be independent inputs")
    names = inputs(trees)
    if len(names) > 32:
        raise ValueError("too many variables")
    return trees, names


def obtain(words, width):
    trees, names = prepare(words, width)
    proj = Projection(width, Ring(width), set())
    for s in names:
        proj.wire(("v", s))
    supports = proj.rows(trees)
    mask = (1 << width)-1
    assignments = [[(key >> (j*width)) & mask for j in range(len(names))]
                   for key in sorted(supports, key=lambda k: (k.bit_count(), k))]
    rows = [[1]+[evaluate(t, dict(zip(names, x, strict=True)), width) for t in trees]
            for x in assignments]
    picked = select(rows, width)
    return dict(inputs=names, width=width, atoms=words, candidates=len(rows),
                points=[assignments[i] for i, _ in picked],
                valuations=[e for _, e in picked],
                separators=separators([rows[i] for i, _ in picked], width))


def validate(words, width, points, witness):
    """Check arbitrary proposals without computing any support test inputs."""
    trees, names = prepare(words, width)
    m = 1 << width
    if not (type(points) is list and 1 <= len(points) <= len(words)+1
            and all(type(x) is list and len(x) == len(names)
                    and all(type(v) is int and 0 <= v < m for v in x) for x in points)):
        raise ValueError("invalid assignment list")
    matrix = [[1]+[evaluate(t, dict(zip(names, x, strict=True)), width) for t in trees]
              for x in points]
    if not (type(witness) is list and len(witness) == len(words)+1 and
            all(type(row) is list and len(row) == len(points)
                and all(type(z) is int and 0 <= z < m for z in row) for row in witness)):
        raise ValueError("wrong separator shape")
    for i, row in enumerate(matrix):
        for j, col in enumerate(zip(*witness, strict=True)):
            if sum(x*y for x, y in zip(row, col, strict=True)) % m != ((m >> 1) if i == j else 0):
                raise ValueError("separating columns failed")
    exps, _, change = decompose(matrix, width)
    checks = []
    for j, col in enumerate(zip(*change, strict=True)):
        e = exps[j] if j < len(exps) else width
        if e == 0:
            continue
        terms = [f"{(x << (width-e)) % m}*({s})"
                 for x, s in zip(col, ["1", *words], strict=True) if (x << (width-e)) % m]
        lhs = "+".join(terms) or "0"
        data = prove(lhs, "0", width, only="cover")
        if data["status"] != "PROVED":
            raise ValueError("an annihilator column could not be certified")
        checks.append(data["certificate"])
    return checks


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--width", type=int, default=64)
    parser.add_argument("words", nargs="*", default=["x>>13", "(x>>13)&y", "(x>>13)&~y",
                                                     "(x&536870912)>>13"])
    parser.add_argument("--proofs", action="store_true")
    args = parser.parse_args()
    info = obtain(args.words, args.width)
    checks = validate(args.words, args.width, info["points"], info["separators"])
    info["annihilator_checks"] = checks if args.proofs else len(checks)
    print(json.dumps(info, indent=2))
