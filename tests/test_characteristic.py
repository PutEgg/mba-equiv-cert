"""Exhaustive checks on small instances, including nonunit pivots."""
from itertools import combinations, product
import random
import pytest
from experiments.check_sets import check, separators
from experiments.characteristic import candidates, select, evaluate, combine, from_proof
from experiments.suffix import delayed, suffix
from tools.verify_cert_standalone import VerifiedAtom


def test_nonunit_selection():
    # Mod 4, these last two points look identical mod 2 but are needed.
    rows = [(1, 0, 0), (1, 2, 0), (1, 0, 2), (1, 2, 2)]
    assert [e for _, e in select(rows, 2)] == [0, 1, 1]
    assert select([(0, 0)], 3) == []
    # The early even rows cannot just be accepted in order.
    assert select([(4,), (2,), (1,)], 3) == [(2, 0)]


def make_atom(rng, idx, w):
    return VerifiedAtom(
        idx, w, (0,),
        tuple(tuple(rng.randrange(4) for _ in range(2)) for _ in range(w)),
        tuple(tuple(tuple(rng.randrange(2) for _ in range(2)) for _ in range(2))
              for _ in range(w-1)))


def test_complete_and_minimum():
    # Independent truth table over *every* assignment, coefficient vector
    # (including intercept) and smaller candidate set. No field-rank oracle.
    rng = random.Random(70717)
    for w in (1, 2, 3):
        for _ in range(20):
            atoms = [make_atom(rng, j, w) for j in range(2)]
            words = range(1 << w)
            actual = {evaluate(atoms, w, (x,)) for x in words}
            samples, _ = candidates(atoms, w)
            assert all(evaluate(atoms, w, a) == row for row, a in samples.items())
            reduced = [list(samples)[k] for k, _ in select(samples, w)]
            points = [samples[row] for row in reduced]
            assert check(points, atoms, w)[0] == len(reduced)
            other, raw, dim, rank = suffix(atoms, w)
            assert check(other, atoms, w)[0] == len(reduced)
            assert rank <= dim == 5 and raw <= 2*w*dim
            sep = list(zip(*separators(reduced, w), strict=True))
            for j, column in enumerate(sep):
                assert all(combine(column, r, w) in (0, 1 << (w-1)) for r in actual)
                assert [combine(column, r, w) for r in reduced] == [
                    int(i == j) << (w-1) for i in range(len(reduced))]
            for j in range(len(points)):
                with pytest.raises(ValueError):
                    check(points[:j]+points[j+1:], atoms, w)
            with pytest.raises(ValueError):
                check(points+points[:1], atoms, w)
            kill = {row: sum(1 << j for j, c in enumerate(product(words, repeat=3))
                             if combine(c, row, w)) for row in actual}

            def covered(rows):
                result = 0
                for r in rows:
                    result |= kill[r]
                return result

            full = covered(actual)
            assert full == covered(reduced)
            assert all(covered(s) != full for s in combinations(actual, len(reduced)-1))


def test_fixed_atoms_arbitrary_coefficients():
    from src.parser import parse_pair
    from src.joint.a6_cert import prove_a6_certified
    for w in (2, 4, 16, 64):
        for a in sorted({1, 2, 3, (1 << w)-1, (1 << (w-1)) + 1}):
            left = f"{a}*(((x+y)&z)+((x+y)&~z))"
            right = f"{a}*x+{a}*y"
            x, y, _ = parse_pair(left, right)
            cert = prove_a6_certified(x, y, w=w).cert_obj
            p = cert["potential"]
            assert [len(qs) for qs in p["layers"]] == [1]+[2]*(w-1)
            assert [set(us) for us in p["U"]] == [{0}] + [
                {0, a % (1 << (w-i))} for i in range(1, w)]
            (m, edges, _, k, nonunits), pts = from_proof(left, right, w, cert)
            assert (m, edges, k, nonunits) == (4, 8*(2*w-1), 4, 0)
            assert len(pts) == 4


def test_transport_and_query():
    import json
    from experiments.minimum import LEFT, RIGHT, EXAMPLE, inspect
    cert = json.loads(EXAMPLE.read_bytes())
    good = [0, -1, -1, 1, 1]
    bad = [0, -1, -1, 1, 0]
    selected = inspect(LEFT, RIGHT, 4, cert)
    assert selected["minimum"] == 4
    assert selected["active_variables"] == ["x", "y", "z"]
    # A different complete set, chosen by hand.
    t = [[0, 0, 0], [1, 0, 0], [0, 1, 0], [1, 0, 1]]
    out = inspect(LEFT, RIGHT, 4, cert, t, [good, bad])
    valid, invalid = out["answers"]
    assert valid["vanishes"] and not invalid["vanishes"]
    assert invalid["assignment"] == [1, 0, 0] and invalid["value"] == 15
    for wrong in ([], t[:-1], [*t, t[0]], [[True, 0, 0]]+t[1:], [[16, 0, 0]]+t[1:]):
        with pytest.raises(ValueError):
            inspect(LEFT, RIGHT, 4, cert, wrong)
    with pytest.raises(ValueError):
        inspect(LEFT, "x-y", 4, cert, t)
    with pytest.raises(ValueError):
        inspect(LEFT, RIGHT, 4, cert, t, [[0]])


def test_delayed_bits_and_intercept():
    for m in range(1, 10):
        atoms, points, count = delayed(m)
        assert count == m*(m+1)+2
        assert check(points, atoms, m+1) == (m+1, m)
        rows, edges = candidates(atoms, m+1)
        assert edges == (1 << (m+2))-2 and len(rows) == 1 << m
    assert suffix([], 8) == ([()], 8, 1, 1)
    atoms, points, count = delayed(63)
    assert (len(atoms), len(points), count) == (63, 64, 4034)


def test_packed_reduction():
    from experiments.suffix import packed_select
    rng = random.Random(34341)
    for n in range(1, 17):
        rows = [[(rng.getrandbits(64) << rng.randrange(64)) % (1 << 64)
                 for _ in range(n)] for _ in range(3*n)]
        rows += [rows[0], [0]*n]
        one = select(rows, 64)
        two = packed_select(rows)
        assert [v for _, v in one] == [v for _, v in two]
        # Check that the original selected rows suffice for the entire family.
        from experiments.check_sets import diagonal, matrix_product
        e, q = diagonal([rows[i] for i, _ in two], 64)
        e += [64]*(n-len(e))
        assert all(all(x % (1 << v) == 0 for x, v in zip(row, e, strict=True))
                   for row in matrix_product(rows, q, 64))
    atoms, _, raw = delayed(63)
    points, extensions, _, _ = suffix(atoms, 64, packed=True)
    assert len(points) == 64 and extensions == raw
