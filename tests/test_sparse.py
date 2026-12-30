"""Check both affine feasibility witnesses against small exhaustive oracles."""
from itertools import product
import random

import pytest
from experiments.sparse import centered, decide
from experiments.synthesis import search


def oracle(columns, n, mod):
    return {tuple(sum(coeffs[j]*columns[j][i] for j in range(len(columns))) % mod
                  for i in range(n)) for coeffs in product(range(mod), repeat=len(columns))}


def test_all_two_by_two_mod_four():
    words = list(product(range(4), repeat=2))
    for columns in product(words, repeat=2):
        possible = oracle(columns, 2, 4)
        for goal in words:
            assert decide(columns, goal, 2)[0] == (goal in possible)


def test_sparse_oracle():
    rng = random.Random(5571)
    for w in range(1, 5):
        mod = 1 << w
        for k in range(3):
            for n in range(1, 6):
                for _ in range(12):
                    columns = [tuple(rng.randrange(mod) for _ in range(n)) for _ in range(k)]
                    possible = oracle(columns, n, mod)
                    target = tuple(rng.randrange(mod) for _ in range(n))
                    assert decide(columns, target, w)[0] == (target in possible)
                    assert decide(columns, rng.choice(sorted(possible)), w)[0]
    for x in (-1, 4, False):
        with pytest.raises(ValueError):
            decide([], [x], 2)
    # One test, unrestricted intercept, no nonconstant columns.
    assert centered([()], [11], 4) == ([], [0])
    assert decide([], [0], 4) == (True, [])


def test_source_only():
    # The grammar includes the inputs x,y,z. One term cannot suffice.
    data, result = search((0, "((x+y)&z)+((x+y)&~z)", 4))
    assert data[6] == 2 and result
    zero, result = search((0, "x-x+2", 4))
    assert zero[6] == 0 and result == "2"
    unsolved, result = search((0, "x+y+z", 4))
    assert unsolved[6] == -1 and result is None
