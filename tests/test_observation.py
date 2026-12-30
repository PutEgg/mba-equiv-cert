"""Check the one-observation statement against all submodules in tiny examples."""
from itertools import product

import pytest

from experiments.programs.incremental import certificate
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
        assert (len(target) == k) == (before == after)
        for m in (b, b if before == after else next(b+[r] for r in rows if span(b+[r], w) == after)):
            h, vector = certificate(m, w, size, 1)
            # The single incremental equation must characterize the exact
            # fibers, including values not attained by the observation.
            assert len(span(m,w)) == (1 << (size+h))
            assert span(m,w) == {v for v in product(values, repeat=3)
                                 if not sum(x*y for x,y in zip(v, vector, strict=True)) % (1 << w)}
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


def test_nonfree_projection_and_growth_without_an_extra_point():
    # M = R x 2R. Two selected rows have new readings 0,1.
    # The kernel of projection already has two values on these lifts.
    b = [[1, 0, 0], [1, 2, 1]]
    assert len(span(b, 3)) == 64
    assert len(span([v[:-1] for v in b], 3)) == 32
    for extension in [b, b+[[1, 4, 0]], b+[[1, 4, 1]]]:
        h, c = certificate(extension, 3, 5)
        real = span(extension, 3)
        assert {x for x in product(range(8), repeat=3)
                if x[1] % 2 == 0 and sum(v*k for v,k in zip(x,c,strict=True)) % 8 == 0} == real
        assert 1 << (5+h) == len(real)


def test_signed_shift_word_fiber_widths():
    for width in range(2,7):
        for shift in range(width):
            for x in range(1 << width):
                unsigned = x >> shift
                signed = (x if x < (1 << (width-1)) else x-(1 << width)) >> shift
                delta = (signed % (1 << width))-unsigned
                assert delta == ((1 << width)-(1 << (width-shift)) if x >= 1 << (width-1) else 0)
                assert delta % 2 == 0
