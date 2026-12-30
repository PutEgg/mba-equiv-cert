"""The LLVM bridge is deliberately narrower than arbitrary LLVM IR."""
from collections import Counter
import sys
import pytest

from experiments.programs.ir import Skip, Inst, functions, slices, complete, clone, parse_op
from experiments.programs.lower import lower, concrete, combined_width
from experiments.programs.audit import large_widths, lowering

SOURCE = """define i32 @piece(i32 %x, i32 %y) {
entry:
  %t = add i32 %x, %y
  %u = lshr i32 %t, 8
  %v = and i32 %u, 255
  ret i32 %v
}
"""


def test_complete_and_cone():
    f = functions(SOURCE)["piece"]
    a = complete(f)
    assert concrete(a, [0xFF, 1]) == (1, [])
    idx, root, cone, removed = next(slices(f[2], Counter()))
    assert (idx, root, removed) == (0, "%v", 0)
    b = complete(functions(clone(cone, "extracted"))["extracted"])
    assert a.canonical() == b.canonical()
    assert lower(a, 32) == ("(((x0+x1)>>8)&255)", [])


@pytest.mark.parametrize("instr", ["lshr i32 %x, 32", "lshr i32 %x, -1", "ashr exact i8 %x, 8",
                                   "shl i32 %x, %y", "xor nsw i32 %x, 1", "mul i32 poison, %y",
                                   "call i32 @other(i32 %x)", "fadd float %x, %y", "udiv i32 %x, 2"])
def test_unknown_ir(instr):
    with pytest.raises(Skip):
        parse_op(instr)


def test_flags_are_not_assumed():
    raw = SOURCE.replace("add i32", "add nuw nsw i32").replace("lshr i32", "lshr exact i32")
    f = functions(raw)["piece"]
    a = complete(f)
    assert lower(a, 32)[0] == lower(complete(functions(SOURCE)["piece"]), 32)[0]
    assert len(lower(a, 32)[1]) == 3
    assert concrete(a, [2**32-1, 2]) == (0, [True, False, True])
    _, _, cone, removed = next(slices(f[2], Counter()))
    assert removed == 3 and not lower(cone, 32)[1]
    wide = complete(functions(SOURCE.replace("i32", "i64").replace("add i64", "mul nuw i64"))["piece"])
    with pytest.raises(Skip):
        combined_width(wide, wide)


def test_slices_stop_at_block_edges_and_nonarithmetic_values():
    body = ["entry:", "%p = mul i32 %a, 2", "br label %next", "next:",
            "%q = load i32, ptr %addr", "%s = add i32 %p, %q", "%t = lshr i32 %s, 3",
            "ret i32 %t"]
    stats = Counter()
    idx, root, cone, removed = next(slices(body, stats))
    assert (idx, root) == (1, "%t")
    assert cone.params == [("%p", 32), ("%q", 32)]
    assert stats["root_single"] == 1
    with pytest.raises(Skip):
        complete((("", 0), "define i32 @f(i32 %a)", body))


def test_selection_counts_duplicates_without_querying_a_solver():
    if sys.platform == "win32":
        pytest.skip("Linux orchestration uses resource limits")
    from experiments.programs.extract import select
    group = [dict(kind=kind, project="a", id=str(i), pair=p, left_lshr=0, right_lshr=0)
             for i, (kind, p) in enumerate([("slice", "a"), ("whole", "a"), ("slice", "b")])]
    assert [t["decision"] for t in select(group, {"b"})] == ["duplicate", "keep", "prior"]


def test_word_translation_and_guard_truth_tables():
    assert lowering() == 67320
    assert large_widths() == 13832
