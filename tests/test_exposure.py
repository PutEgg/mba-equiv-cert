"""Whole-body controls and attainable hits. The interval uses M/2M."""
from copy import deepcopy
from itertools import product

import pytest

pytest.importorskip("z3")

from experiments.check_sets import separators
from experiments.programs.bodies import change, select, site
from experiments.programs.cfg import parse
from experiments.programs.defined_cfg import lower
from experiments.programs.exposure import certify, discover, orthogonal, packed, statement
from experiments.programs.ir import functions
from experiments.programs.roundtrip import emit
from experiments.programs.typed import LLVM
from experiments.programs.cfg import crosscheck


def test_small_nonunit():
    mat = [[1, 0], [1, 2]]
    c = separators(mat, 2)
    assert [packed(x, c, 2) for x in mat] == [1, 2]
    assert [v[1] % 2 for v in mat] == [0, 0]
    assert orthogonal([1, 2], 2) == []
    assert orthogonal([3, 3], 2) == [3]
    for k in range(1, 4):
        for vs in product(range(1 << k), repeat=3):
            null = orthogonal(vs, k)
            assert 1 << len(null) == sum(all((v & t).bit_count() % 2 == 0 for v in vs)
                                         for t in range(1 << k))


def test_failure_colors_and_rejection():
    p = dict(widths=[2, 2], ops=[["lshr", 2, ["%a0", "%a1"], [], 0]], ret=[2, "%t0"])
    q = deepcopy(p)
    q["ops"][0][0] = "ashr"
    base = [[str(i), str(j)] for i, j in product(range(2), repeat=2)]
    proposal = discover(p, q, base)
    lo, hi, hits, eqs = certify(p, q, base, proposal, 8)
    assert (lo, hi, hits) == (0, 2, 0)
    assert list(map(len, eqs)) == [0, 2]
    assert "sshiftRight" in statement(p, q, eqs)[1]
    assert site(p, q) == 0
    with pytest.raises(ValueError):
        certify(p, q, base, proposal[::-1], 8)
    with pytest.raises(ValueError):
        certify(p, q, base, [base, [["1", "1"]]], 8)
    with pytest.raises(ValueError):
        certify(p, q, base, [base, proposal[1]*2], 8)
    with pytest.raises(ValueError):
        certify(p, q, base, proposal, 7)


def test_one_control_per_name_and_query():
    def rec(id, name, pair, stage="early"):
        return dict(id=id, function=name, pair=pair, stage=stage, blocks=2)
    sample = [rec("4", "x", "z", "optimized"), rec("2", "y", "a"), rec("1", "x", "a"),
              rec("3", "z", "b")]
    assert [x["decision"] for x in select(sample, {"b"})] == ["keep", "duplicate", "prior", "symbol"]


def test_control_preserves_flags_and_multiplicity():
    text = """define i32 @shift(i32 %x, i32 %n) {
entry:
  %a = lshr exact i32 %x, %n
  %b = lshr i32 %a, %n
  %v = call i32 @llvm.umax.i32(i32 %b, i32 7)
  %c = call i32 @llvm.bswap.i32(i32 %v)
  ret i32 %c
}
"""
    body = functions(text)["shift"]
    original = parse(body)
    src, tgt, mutant, width = change(body, original)
    assert width == 32 and tgt == src.replace("lshr exact", "ashr exact", 1)
    assert "declare i32 @llvm.umax.i32(i32, i32)" in tgt
    assert "declare i32 @llvm.bswap.i32(i32)" in tgt
    p, q = lower(original), lower(mutant)
    assert site(p, q) >= 0
    assert site(q, p) == -1
    assert "declare i32 @llvm.bswap.i32(i32)" in emit(q)
    try:
        reader = LLVM()
    except OSError:
        return
    for data, flow in ((src, original), (tgt, mutant)):
        with reader.read(data.encode()) as module:
            crosscheck(reader, module, "roundtrip", flow)
