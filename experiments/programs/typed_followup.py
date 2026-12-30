"""Post-B proof strategies on unchanged statements. The primary audit is preserved."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
from pathlib import Path
import subprocess

from .extract import lines
from .typed import statement, check


def exhaustive(task, source):
    # Single input of at most sixteen bits. Reduce the quantified goal to
    # all entries of a list with a checked proof of coverage.
    width, = task["lhs"]["inputs"]
    check(width <= 16, "domain too large")
    k = source.index("theorem whole_")
    prefix, goal = source[:k], source[k:source.index("  bv_decide (config")]
    name = "ok_"+task["id"]
    body = goal.split(" :\n", 1)[1].rsplit(" := by", 1)[0]
    i = body.index("\n    (")
    code = (f"def {name} (x0 : BitVec {width}) : Bool :=\n"+body[:i]+"\n    decide ("
            +body[i+5:]+")\n"
            +f"theorem all_{name} : ((List.range (2^{width})).all\n"
            +f"    (fun j => {name} (BitVec.ofNat {width} j))) = true := by native_decide\n")
    proof = (f"  have h := List.all_eq_true.mp all_{name} x0.toNat (List.mem_range.mpr x0.isLt)\n"
             f"  have hx : BitVec.ofNat {width} x0.toNat = x0 := by simp\n"
             f"  rw [hx] at h\n  unfold {name} at h\n  exact of_decide_eq_true h\n")
    return prefix+code+goal+proof+source[source.rindex("#print axioms "):]


def linear(task, source):
    proof = ("  dsimp only\n"
             "  apply And.intro\n"
             "  · simp [BitVec.and_comm, ← BitVec.mul_assoc]\n"
             "    apply congrArg (BitVec.setWidth _)\n"
             "    apply congrArg (fun a : BitVec 32 => BitVec.ushiftRight a _)\n"
             "    ac_rfl\n"
             "  · bv_decide (config := { timeout := 15, acNf := true })\n")
    return source.split("  bv_decide (config", 1)[0]+proof+source[source.rindex("#print axioms "):]


def attempt(args):
    task, prev, folder = args
    name = "Check"+task["id"]
    original = statement(task)
    check(original == (prev/(name+".lean")).read_text("utf8"), "statement changed")
    strategy = exhaustive if len(task["lhs"]["inputs"]) == 1 and task["lhs"]["inputs"][0] <= 16 else linear
    code = strategy(task, original)
    check(original[original.index("theorem whole_"):original.index("  bv_decide (config")] in code,
          "new statement")
    (folder/(name+".lean")).write_text(code, encoding="utf8")
    result = dict(id=task["id"], flags=task["flags"], sha256=sha256(code.encode()).hexdigest(),
                  strategy=strategy.__name__)
    try:
        p = subprocess.run(["lean", "-j1", name+".lean"], cwd=folder, text=True, capture_output=True,
                           timeout=120)
        diag = p.stdout+p.stderr
        ok = (not p.returncode and task["id"] in diag and "sorryAx" not in diag and
              "declaration uses 'sorry'" not in diag)
        result.update(ok=int(ok), native=int("._native." in diag))
    except subprocess.TimeoutExpired:
        diag = "120-second timeout"
        result.update(ok=0, native=0)
    (folder/(name+".log")).write_text(diag, encoding="utf8")
    return result


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("direct", type=Path)
    ap.add_argument("retry", type=Path)
    ap.add_argument("out", type=Path)
    ap.add_argument("--jobs", type=int, default=3)
    args = ap.parse_args()
    args.out.mkdir(parents=True, exist_ok=False)
    records = list(map(json.loads, (args.direct/"terms.jsonl").read_text().splitlines()))
    failed = {row["id"] for row in map(json.loads, (args.retry/"lean.jsonl").read_text().splitlines())
              if not row["ok"]}
    tasks = [r for r in records if r["id"] in failed]
    check(len(tasks) == len(failed), "missing task")
    with ThreadPoolExecutor(args.jobs) as pool:
        answers = list(pool.map(attempt, ((r, args.direct, args.out) for r in tasks)))
    lines(args.out/"lean.jsonl", answers)
    print(Counter((r["strategy"], r["ok"], r["native"]) for r in answers))


if __name__ == "__main__":
    main()
