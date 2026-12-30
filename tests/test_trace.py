"""Check prefix constraints against every possible row on tiny word rings."""
from itertools import combinations, product

import pytest

from experiments.programs.audit_barrel import example
from experiments.programs.field import contexts, properties, rank
from experiments.programs.trace_proof import columns, codimension, render
from experiments.programs.diagram_sets import diagram
from tools.verify_diagram_set import generators


def explicit(rows, w):
    d, m = len(rows[0]), 1 << w
    span = set()
    for q in product(range(m), repeat=len(rows)):
        span.add(tuple(sum(q[i]*r[j] for i, r in enumerate(rows)) % m for j in range(d)))
    return span


def induced(eqns, d, w):
    return {x for x in product(range(1 << w), repeat=d)
            if all(sum(a*b for a, b in zip(x, q, strict=True)) % (1 << e) == 0 for e, q in eqns)}


def test_higher_input_bits_can_control_a_lower_output_bit():
    # y = x >> 1 for even x. Projecting to y's parity still requires x's second bit.
    p = dict(widths=[2, 2], ops=[], ret=[2, "%a1"])
    r = [[1, 0, 0], [1, 2, 1]]
    rules = columns(r, 2, p)
    assert rules[-1][0] == 2 and rules[-1][1][-1] == 2
    assert induced(rules, 3, 2) == explicit(r, 2)
    assert (1, 0, 1) not in induced(rules, 3, 2)


@pytest.mark.parametrize("w,n", [(1, 3), (2, 2)])
def test_actual_rows_vs_all_triangular_solutions(w, n):
    p = dict(widths=[w]*n, ops=[], ret=[w, "%a0"])
    universe = [[1, *x] for x in product(range(1 << w), repeat=n)]
    for size in (1, 2, 3):
        for basis in combinations(universe, size):
            true = explicit(basis, w)
            cs = columns(basis, w, p)
            assert induced(cs, 1+n, w) == true
            assert 1 << (w*(n+1)-codimension(cs)) == len(true)
            assert 1 << generators(basis, w)[1] == len(true)


def test_guarded_assertions_bound_to_supplied_program():
    p = example(3, "lshr", ["exact"])
    c = diagram(p, {})
    code, name, _ = render(p, c["points"])
    assert "BitVec.ult x1 3#3" in code and "BitVec.shiftLeft t0" in code and name in code
    with pytest.raises(ValueError):
        render(p, [["1", "1"]])
    with pytest.raises(ValueError):
        render(p, [c["points"][0], c["points"][0]])


def test_cross_width_block_boundary_and_ranking():
    from collections import Counter
    stats = Counter()
    instructions = ["entry:", "%sum = add i8 %a, %b", "next:", "%m = zext i4 %c to i8",
                    "%x = lshr i8 %sum, %m", "%k = shl i8 %x, %b", "ret i8 %k"]
    [(index, root, body)] = contexts(instructions, stats)
    assert (index, root) == (1, "%k")
    assert body.params == [("%sum", 8), ("%c", 4), ("%b", 8)]
    assert properties(body) == dict(dependencies=2, shifts=2, coordinates=2)
    entries = [dict(pair="p", kind="whole", project="x", id="0", track="passes"),
               dict(pair="p", kind="whole", project="y", id="1", track="direct"),
               dict(pair="q", kind="whole", project="y", id="2", track="direct")]
    assert [r["decision"] for r in rank(entries, {"q"}, "literal")] == ["duplicate", "keep", "prior"]
