"""Test inclusion, root projection and global lower bound independently."""
from copy import deepcopy
from itertools import product
import json
import random

import pytest

from experiments.characteristic import evaluate, select
from experiments.local import build, bound_atoms, EXAMPLE, LEFT, RIGHT
from experiments.local_verify import replay, echelon, reduce_to_zero
from experiments.suffix import delayed_atoms
from tools.verify_cert_standalone import VerifiedAtom


def test_local_membership():
    # Exercise torsion and an annihilator over Z/8. No generator has
    # a unit coordinate. Compare membership to every linear combination.
    rows = [[4, 2, 0], [2, 2, 4], [6, 4, 4]]
    b = echelon(rows, 7)
    expected = {tuple(sum(a*x for a, x in zip(c, col, strict=True)) % 8
                      for col in zip(*rows, strict=True)) for c in product(range(8), repeat=3)}
    for v in product(range(8), repeat=3):
        if v in expected:
            reduce_to_zero(v, b, 7)
        else:
            with pytest.raises(ValueError):
                reduce_to_zero(v, b, 7)


def test_local_mutations():
    atoms = bound_atoms(LEFT, RIGHT, 4, json.loads(EXAMPLE.read_bytes()))
    proof = json.loads(build(atoms, 4)[0])
    assert replay(atoms, 4, proof)[0] == [(0, 0, 0), (1, 0, 0), (0, 1, 0), (1, 0, 1)]

    def rejected(p):
        with pytest.raises(ValueError):
            replay(atoms, 4, p)

    for field, value in [("format", "invalid"), ("layers", []), ("width", 8),
                         ("root", []), ("root", [0, 0]), ("root", [False]),
                         ("root", [-1]), ("separation", [[1]])]:
        rejected({**proof, field: value})
    # Every single dropped generator or bit flip in the lower bound fails.
    for i, layer in enumerate(proof["layers"]):
        for j in range(len(layer)):
            bad = deepcopy(proof)
            bad["layers"][i].pop(j)
            rejected(bad)
    for i, row in enumerate(proof["separation"]):
        for j in range(len(row)):
            for b in range(4):
                bad = deepcopy(proof)
                bad["separation"][i][j] ^= 1 << b
                rejected(bad)
    for tag in ([True, 0], [0, False], [-1, 0], [8, 0], [0, 1], [0], None):
        bad = deepcopy(proof)
        bad["layers"][-1][0] = tag
        rejected(bad)
    # Keep an internally correct diagonal minor for three tests. It must
    # still fail coverage, independent of the separation identity.
    smaller = deepcopy(proof)
    smaller["root"].pop()
    for row in smaller["separation"]:
        row.pop()
    with pytest.raises(ValueError, match="span"):
        replay(atoms, 4, smaller)
    rejected({**proof, "unexpected": None})
    with pytest.raises(ValueError):
        replay(atoms[::-1], 4, proof)


def test_local_random_tables():
    # Non-contiguous streams, reversed local order, unused duplicate states.
    rng = random.Random(27251)
    for w in range(1, 5):
        for _ in range(12):
            atoms = []
            for j, streams in enumerate(((9,), (9, 2), (2,), ())):
                letters = 1 << len(streams)
                sizes = [rng.randrange(1, 4) for _ in range(w)]
                outs = tuple(tuple(rng.getrandbits(letters) for q in range(s)) for s in sizes)
                edges = tuple(tuple(tuple(rng.randrange(sizes[i+1]) for _ in range(letters))
                                    for q in range(s)) for i, s in enumerate(sizes[:-1]))
                atoms.append(VerifiedAtom(j, w, streams, outs, edges))
            proof = json.loads(build(atoms, w)[0])
            points, rows, _ = replay(atoms, w, proof)
            all_rows = {evaluate(atoms, w, p) for p in product(range(1 << w), repeat=2)}
            assert set(rows) <= all_rows
            assert len(points) == len(select(list(all_rows), w))
            basis = echelon(rows, (1 << w)-1)
            for row in all_rows:
                reduce_to_zero(row, basis, (1 << w)-1)


def test_large_product_and_empty_support():
    w = 64
    wire, stats = build([], w)
    assert replay([], w, json.loads(wire)) == ([()], [(1,)], 64)
    atoms = delayed_atoms(63)
    wire, stats = build(atoms, w)
    assert stats[:4] == [64, 4034, 127, 64]
    points, rows, ext = replay(atoms, w, json.loads(wire))
    assert ext == 4034 and len(points) == 64
    assert all(row == (1, *(((x >> j) & 1) << 63 for j in range(63)))
               for (x,), row in zip(points, rows, strict=True))
