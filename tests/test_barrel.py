"""Full-domain variable shift verification and the whole-body split."""
from copy import deepcopy
import json
from pathlib import Path
import shutil
import subprocess

import pytest

from experiments.programs.audit_barrel import example, probe, OP, FLAGS
from experiments.programs.barrel import check_order
from experiments.programs.ir import complete, functions, Skip
from experiments.programs.runtime import read, wire
from experiments.programs.whole import crosscheck, rank
from experiments.programs.whole_counts import count_plan, signed_variant
from tools.verify_barrel import verify

ROOT = Path(__file__).resolve().parents[1]


def replay(rows):
    text = "".join(json.dumps(row)+"\n" for row, _ in rows)
    for row, expected in rows:
        assert verify(**row) == bool(expected)
    if shutil.which("node"):
        c = subprocess.run(["node", str(ROOT/"tools/verify_barrel.mjs")], input=text,
                           text=True, capture_output=True, timeout=120, check=True)
        assert c.stdout.splitlines() == ["VERIFIED" if ok else "REJECTED" for _, ok in rows]


def proof(p, n=0):
    return dict(split=n, order=[[i, j] for i, w in enumerate(p["widths"]) for j in range(w)])


def test_full_domain_and_surviving_high_bits():
    a = example(8, "lshr")
    b = example(8, "ashr")
    # The return may differ *only* for high-bit inputs, hidden by a small test set.
    good = proof(a, 3)
    bad_order = deepcopy(good)
    bad_order["order"][0] = bad_order["order"][-1]
    broken = [bad_order, dict(good, split=7), dict(good, split=True), dict(good, split=-1),
              dict(good, extra=0), dict(good, order=good["order"][:-1])]
    rows = [(dict(left=a, right=a, proof=good), True),
            (dict(left=a, right=b, proof=good), False),
            (dict(left=a, right=b, proof=dict(point=["128", "1"])), True)]
    for point in (["128", "0"], ["128", "8"], ["256", "1"], ["0", "0"], ["0128", "1"],
                  ["1"], ["128", 1], ["128", "1", "0"]):
        rows.append((dict(left=a, right=b, proof=dict(point=point)), False))
    rows += [(dict(left=a, right=a, proof=t), False) for t in broken]
    replay(rows)


def test_empty_domain_and_invalid_target():
    p = example(4, "lshr")
    dead = deepcopy(p)
    dead["ops"][0][2][1] = "4"
    flag = example(4, "lshr", ["exact"])
    bogus = example(4, "lshr", ["nuw"])
    alias = deepcopy(p)
    alias["ops"][0][2][1] = "%t0"
    rows = [(dict(left=x, right=y, proof=proof(x, 4)), False)
            for x, y in ((dead, dead), (p, dead), (p, flag), (flag, flag),
                         (p, bogus), (alias, alias))]
    rows += [(dict(left=p, right=p, proof=proof(p, 6)), True)]
    replay(rows)


def test_rotate_and_mask():
    p = example(5, "fshr")
    q = deepcopy(p)
    q["ops"][0][2] = ["%a0", "%a0", "%a2"]
    mask = example(8, "lshr")
    mask["ops"].insert(0, ["and", 8, ["%a0", "127"], [], 0])
    mask["ops"][1][2][0] = "%t0"
    mask["ret"][1] = "%t1"
    signed = deepcopy(mask)
    signed["ops"][1][0] = "ashr"
    rows = [(dict(left=p, right=p, proof=proof(p, 2)), True),
            (dict(left=p, right=q, proof=proof(p)), False),
            (dict(left=p, right=q, proof=dict(point=["1", "0", "5"])), True),
            (dict(left=signed, right=mask, proof=proof(mask, 2)), True)]
    replay(rows)


def test_two_counts_and_source_domain():
    code = """define i8 @f(i8 %x, i8 %a, i8 %b) {
entry:
  %m = lshr i8 %x, %a
  %n = shl i8 %x, %b
  %r = xor i8 %m, %n
  ret i8 %r
}
"""
    raw = functions(code)["f"]
    with pytest.raises(Skip):
        complete(raw)
    v = complete(raw, runtime=True)
    assert count_plan(v)["mode"] == "general"
    p = wire(v)
    replay([(dict(left=p, right=p, proof=proof(p)), True)])
    q = wire(signed_variant(v, 0))
    _, _, _, witness = check_order(p, q, proof(p)["order"], 2)
    assert witness
    replay([(dict(left=p, right=q, proof=dict(point=witness)), True)])


def test_derived_legal_values():
    p = example(8, "lshr")
    assert count_plan(read(p))["mode"] == "direct"
    p["ops"].insert(0, ["sub", 8, ["8", "%a1"], [], 0])
    p["ops"][1][2][1] = "%t0"
    p["ret"][1] = "%t1"
    r = count_plan(read(p))
    # Raw count 8 is outside this bounded split but legal in the complete proof.
    assert (r["mode"], r["counts"], r["domain"]) == ("derived", 7, 254)
    replay([(dict(left=p, right=p, proof=proof(p)), True)])


def test_readers_and_ranking():
    p = read(example(4, "shl", ["nuw"]))
    term = dict(inputs=[4, 4], ops=[("shl", 4, [("x", 0, 4), ("x", 1, 4)], ["nuw"])],
                result=("v", 0, 4))
    crosscheck(p, term)
    term["ops"][0][2][0] = ("x", 1, 4)
    with pytest.raises(ValueError):
        crosscheck(p, term)
    entries = [dict(pair="p", id="0", track="retained"), dict(pair="p", id="1", track="direct"),
               dict(pair="q", id="2", track="direct")]
    assert [r["decision"] for r in rank(entries, {"q"})] == ["duplicate", "keep", "prior"]


@pytest.mark.parametrize("n", [2, 3])
def test_small_values(n):
    for op in OP:
        for marks in [[], *[[m] for m in FLAGS.get(op, ())]]:
            for row, expected in probe(example(n, op, marks)):
                assert verify(**row) == expected


def test_damaged_type_or_flag():
    p = example(4, "mul")
    rows = []
    for index, bad in [(0, "unknown"), (1, True), (1, 3), (2, ["%a1"]),
                       (3, ["nsw", "nsw"]), (3, ["exact"]), (4, 4)]:
        q = deepcopy(p)
        q["ops"][0][index] = bad
        rows.append((dict(left=q, right=q, proof=proof(p)), False))
    replay(rows)
