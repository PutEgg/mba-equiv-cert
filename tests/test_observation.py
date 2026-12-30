"""Check the one-observation statement against all submodules in tiny examples."""
from itertools import product

import pytest

from experiments.programs.observation import character, check_extension, separates
from tools.verify_diagram_set import generators


def span(matrix, w):
    vectors = {tuple(0 for _ in matrix[0])}
    for row in matrix:
        vectors = {tuple((x+t*y) % (1 << w) for x, y in zip(v, row, strict=True))
                   for v in vectors for t in range(1 << w)}
    return vectors


@pytest.mark.parametrize("w", [1, 2, 3])
def test_character_and_single_observation(w):
    values = range(1 << w)
    old = [[1, x] for x in values]
    for function in (product(values, repeat=len(old)) if w <= 2 else product([0, 1], repeat=len(old))):
        rows = [r+[f] for r, f in zip(old, function, strict=True)]
        chosen, size = generators(old, w)
        k = len(chosen)
        b = [rows[j] for j in chosen]
        before = span(b, w)
        after = span(rows, w)
        target, logs = generators(rows, w)
        assert len(target) in (k, k+1) and len(after) == 2**logs
        assert before == after or any(span(b+[r], w) == after for r in rows)
        theta = character(b, w)
        if any(separates(theta, r, w) for r in rows):
            assert len(after) == (1 << (size+w))
            assert len(target) == k+1
            r = next(r for r in rows if separates(theta, r, w))
            check_extension(b, r, w, size)
            with pytest.raises(ValueError):
                check_extension(b, b[0], w, size)


def test_even_residual_is_not_a_proof_of_completeness():
    b = [[1, 0, 0], [1, 1, 0]]
    t = [1, 2, 2]
    assert not separates(character(b, 2), t, 2)
    assert tuple(t) not in span(b, 2)
    assert len(generators(b+[t], 2)[0]) == 3
