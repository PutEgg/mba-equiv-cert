"""Actual inputs for affine relations, including noncausal and arithmetic words."""
from argparse import ArgumentParser
import json
from random import Random
from pathlib import Path

from experiments.characteristic import select
from experiments.check_sets import decompose, separators
from tools.verify_minimum import verify
from .terms import Limit, inputs, evaluate, parse, probes
from .precision import prove


def rows(trees, names, width, points):
    out = []
    for point in points:
        env = dict(zip(names, point, strict=True))
        out.append([1]+[evaluate(t, env, width) for t in trees])
    return out


def encode(words, width, points, matrix, diag, proofs, witness=None, mix=None):
    exps, p, q = diag

    def wire(a):
        return [[str(v) for v in row] for row in a]

    if witness is None:
        witness = separators(matrix, width)
    data = dict(format="affine-minimum-1", words=words, width=width, points=wire(points),
                p=wire(p), q=wire(q), exponents=exps, separators=wire(witness), proofs=proofs)
    if mix:
        data["mix"] = wire(mix)
    if not verify(words, width, data):
        raise ValueError("standalone matrix check failed")
    return data


def package(solution, checks):
    """Export a proof from shiftcert.minimum without trusting its construction."""
    words, w, points = (solution[key] for key in ("atoms", "width", "points"))
    trees = [parse(x, w) for x in words]
    matrix = rows(trees, inputs(trees), w, points)
    return encode(words, w, points, matrix, decompose(matrix, w), checks, solution["separators"])


def obligations(words, w, diag):
    exps, _, q = diag
    for j, col in enumerate(zip(*q, strict=True)):
        e = exps[j] if j < len(exps) else w
        if not e:
            continue
        coeffs = [(v << (w-e)) % (1 << w) for v in col]
        yield "+".join(f"{v}*({s})" for v, s in zip(coeffs, ["1", *words], strict=True) if v)


def refine(words, width, *, zero=False, extra=False, eliminate=False, solver=False, advisor=None):
    """Monotonically grow the sampled submodule by genuine counterexamples.

    The default seeds are deterministic. No seed can make acceptance unsound.
    A retained set may shrink even though the submodule strictly increases.
    """
    if not 1 <= len(words) <= 64:
        raise ValueError("supply 1..64 words")
    trees = [parse(x, width) for x in words]
    names = inputs(trees)
    if len(names) > 32:
        raise ValueError("at most 32 input words")
    points = [(0,)*len(names)]
    if not zero:
        points = list(dict.fromkeys(tuple(p[x] for x in names) for p in probes(trees, width)))
    if extra or eliminate:
        gen = Random(20261230)
        points.extend(tuple(gen.getrandbits(width) for _ in names) for _ in range(2*len(words)+16))
        points = list(dict.fromkeys(points))
    if eliminate:
        from .relations import Proposal, relations
        proposal = Proposal(words, width, solver)
        mask = (1 << width)-1
        for high, rest in ((mask, 0), (0, mask), (mask >> ((width+1)//2), 0)):
            points.extend(tuple(high if i == j else rest for i in range(len(names)))
                          for j in range(len(names)))
        points = list(dict.fromkeys(points))
    seeds = len(points)
    volume, cache = [], {}
    while True:
        a = rows(trees, names, width, points)
        indices = [i for i, _ in select(a, width)]
        points = [points[i] for i in indices]
        matrix = [a[i] for i in indices]
        diag = decompose(matrix, width)
        logsize = sum(width-e for e in diag[0])
        if volume and volume[-1] >= logsize:
            raise ValueError("refinement did not grow")
        volume.append(logsize)
        if eliminate:
            for reduced in (True, False):
                cols, mix = relations(words, width, diag, reduce=reduced)
                checks, blocked = [], False
                for column in cols:
                    result = proposal.column(column)
                    if advisor is not None and result["status"] == "UNKNOWN":
                        supplied = advisor(words, width, column)
                        if supplied:
                            result = dict(status="PROVED", certificate=supplied)
                    if result["status"] == "PROVED":
                        checks.append(result["certificate"])
                    elif result["status"] == "REFUTED":
                        env = result["assignment"]
                        points.append(tuple(int(env.get(x, "0")) for x in names))
                        break
                    else:
                        blocked = True
                else:
                    stats = dict(seeds=seeds, refinements=len(volume)-1, logsize=volume,
                                 calls=len(proposal.cache), solver_calls=proposal.solver_calls)
                    if not blocked:
                        cert = encode(words, width, points, matrix, diag, checks, mix=mix)
                        return dict(status="PROVED", minimum=len(points), certificate=cert, **stats)
                    continue
                break
            else:
                return dict(status="UNKNOWN", **stats)
            continue
        checks, blocked = [], False
        for lhs in obligations(words, width, diag):
            if lhs not in cache:
                if len(lhs) > 32768:
                    blocked = True
                    continue
                cache[lhs] = prove(lhs, "0", width)
            result = cache[lhs]
            if result["status"] == "PROVED":
                checks.append(result["certificate"])
            elif result["status"] == "REFUTED":
                env = result["assignment"]
                points.append(tuple(int(env.get(x, "0")) for x in names))
                break
            else:
                blocked = True
        else:
            stats = dict(seeds=seeds, refinements=len(volume)-1, logsize=volume, calls=len(cache))
            if blocked:
                return dict(status="UNKNOWN", **stats)
            cert = encode(words, width, points, matrix, diag, checks)
            return dict(status="PROVED", minimum=len(points), certificate=cert, **stats)


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--width", type=int, required=True)
    ap.add_argument("--cert", type=Path)
    ap.add_argument("--eliminate", action="store_true", help="try short relations and low-digit elimination")
    ap.add_argument("--solver", action="store_true", help="with --eliminate, seek additional Bitwuzla models")
    ap.add_argument("--extra", action="store_true", help="add independent bit probes")
    ap.add_argument("--zero", action="store_true", help="start with only the zero assignment")
    ap.add_argument("words", nargs="+")
    args = ap.parse_args()
    try:
        result = refine(args.words, args.width, zero=args.zero, extra=args.extra,
                        eliminate=args.eliminate, solver=args.solver)
    except (Limit, RecursionError):
        result = dict(status="UNKNOWN")
    if args.cert and result["status"] == "PROVED":
        with args.cert.open("x", encoding="ascii") as fp:
            json.dump(result.pop("certificate"), fp, separators=(",", ":"))
            fp.write("\n")
        result["certificate_file"] = str(args.cert)
    print(json.dumps(result, separators=(",", ":")))


if __name__ == "__main__":
    main()
