"""Post-hoc replay for the one SAT timeout on the earlier acyclic corpus."""
from argparse import ArgumentParser
import csv
from pathlib import Path

from .post_e import index
from .whole_lean import full_statement, check
from .word_replay import verify

HINT = """  have scale (x : BitVec 64) : x * 8#64 = BitVec.shiftLeft x 3 := by
    change x * 8#64 = x <<< 3
    rw [BitVec.shiftLeft_eq_mul_twoPow]
    rfl
  dsimp only
  rw [BitVec.mul_comm 8#64 x1, BitVec.sub_eq_add_neg 8#64 x3, BitVec.add_mul,
    BitVec.neg_mul, ← BitVec.sub_eq_add_neg, show (8#64 * 8#64) = 64#64 from rfl,
    scale x1, scale x3]
  exact fun h => ⟨rfl, h⟩"""


def run(opts):
    out = opts.output.resolve()
    out.mkdir(exist_ok=False)
    selected = index(opts.selection/"terms.jsonl")
    (uid,) = [u for u in selected if u.startswith("729496f1")]
    original = full_statement(selected[uid])
    check(original == (opts.selection/"typed"/("Check"+uid+".lean")).read_text("utf8"), "goal changed")
    proof = original.split("  bv_decide", 1)[0]+HINT+"\n"+original[original.index("#print axioms "):]
    row = verify((out, 90, "paths", uid, original, proof, 0, 0, ""))
    with (out/"proofs.csv").open("x", encoding="ascii", newline="") as fp:
        table = csv.DictWriter(fp, fieldnames=list(row), lineterminator="\n")
        table.writeheader()
        table.writerow(row)
    check(row["kernel"], "unproved")


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("selection", type=Path)
    ap.add_argument("output", type=Path)
    run(ap.parse_args())
