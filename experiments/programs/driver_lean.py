"""Check all new natural-width statements in the address-retained Clang follow-up."""
from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import csv
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess

from .driver import read
from .typed import algebraic, check, statement
from .typed_followup import exhaustive, linear


def sources(t):
    s = statement(t)
    if len(t["lhs"]["inputs"]) == 1 and t["lhs"]["inputs"][0] <= 16:
        yield "finite", exhaustive(t, s)
    if any(z[0] == "sub" and "nsw" in z[3] for z in t["rhs"]["ops"]):
        base = s.split("  bv_decide (config", 1)[0]
        proof = ("  dsimp only\n  simp only [BitVec.mul_comm, MBA.Range.highHalves,\n"
                 "    MBA.Range.productDifference, eq_self, true_and, and_true]\n"
                 "  all_goals ac_rfl\n")
        yield "difference", "import Difference\n"+base+proof+s[s.rindex("#print axioms "):]
    if t["flags"] and t["lhs"]["inputs"] == [32] and any(
            op == "lshr" for op, _, _, _ in t["lhs"]["ops"]):
        yield "linear", linear(t, s)
    yield "direct", s
    yield "algebraic", algebraic(t)


def prove(job):
    goal, out = job
    original = statement(goal)
    prefix = original[original.index("theorem whole_"):original.index("  bv_decide (config")]
    for strategy, code in sources(goal):
        check(prefix in code, "changed statement")
        stem = "Goal_"+goal["id"]+"_"+strategy
        (out/(stem+".lean")).write_text(code, encoding="utf8")
        try:
            p = subprocess.run(["lean", "-j1", stem+".lean"], cwd=out, text=True, capture_output=True,
                               timeout=90)
            text = p.stdout+p.stderr
            ok = (not p.returncode and goal["id"] in text and "sorryAx" not in text and
                  "declaration uses 'sorry'" not in text)
        except subprocess.TimeoutExpired:
            text, ok = "timeout", False
        (out/(stem+".log")).write_text(text, encoding="utf8")
        if ok:
            break
    return dict(id=goal["id"], flags=goal["flags"], strategy=strategy, ok=int(ok),
                native=int("._native." in text), sha256=sha256(code.encode()).hexdigest())


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("original", type=Path, help="First typed audit folder")
    ap.add_argument("retained", type=Path, help="Clang driver --retain folder")
    ap.add_argument("out", type=Path)
    ap.add_argument("--jobs", type=int, default=3)
    args = ap.parse_args()
    prev = {r["id"]: r for r in read(args.original/"terms.jsonl")}
    goals = {r["id"]: r for r in read(args.retained/"terms.jsonl")}
    records = read(args.retained/"comparison.jsonl")
    changed = []
    for r in records:
        if r["status"] != "admitted":
            continue
        k = r["id"]
        old = statement(prev[k])
        check((args.original/("Check"+k+".lean")).read_text("utf8") == old, "old goal changed")
        check(int(statement(goals[k]) == old) == r["original_goal"], "goal tracking")
        if not r["original_goal"]:
            changed.append(goals[k])
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    if changed:
        os.environ["LEAN_PATH"] = str(out)
        for name in ("Range", "Difference"):
            (out/(name+".lean")).write_bytes((Path(__file__).resolve().parents[2]/"formal"/(name+".lean")).read_bytes())
            subprocess.run(["lean", "-o", name+".olean", name+".lean"], cwd=out, check=True)
    with ThreadPoolExecutor(args.jobs) as pool:
        rows = list(pool.map(prove, ((g, out) for g in changed)))
    with (out/"additional.csv").open("x", encoding="ascii", newline="") as fp:
        writer = csv.DictWriter(fp, fieldnames=["id", "flags", "strategy", "ok", "native", "sha256"],
                                lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)
    print("Unchanged", len(goals)-len(changed), "new",
          Counter((r["strategy"], r["ok"], r["native"]) for r in rows))


if __name__ == "__main__":
    main()
