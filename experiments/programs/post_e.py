"""Assisted replays after E. Preserve the frozen outcomes and the exact typed outputs."""
from argparse import ArgumentParser
import csv
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys
import time

from .barrel import check_order
from .extract import fingerprint, lines
from .lower import lower
from .runtime import read as decode
from .run import ROOT, dumps
from .typed import check, statement
from .whole import crosscheck
from .whole_lean import run as check_max


def read(path):
    return list(map(json.loads, path.read_text("utf8").splitlines()))


def index(path):
    return {q["id"]: q for q in read(path)}


def wire(data):
    def ref(z):
        kind, v, _ = z
        return {"x": "%a", "v": "%t", "k": ""}[kind]+str(v)

    ops = []
    predicates = {"eq", "ne", "ult", "ugt", "ule", "uge", "slt", "sgt", "sle", "sge"}
    for name, n, args, fs in data["ops"]:
        if name in predicates:
            name = "cmp_"+name
        change = name in ("trunc", "sext", "zext") or name.startswith("cmp_")
        w, dest = (args[0][2], n) if change else (n, 0)
        ops.append([name, w, list(map(ref, args)), fs, dest])
    result = dict(widths=data["inputs"], ret=[data["result"][2], ref(data["result"])], ops=ops)
    crosscheck(decode(result), data)
    return result


def recover_values(e, out):
    todo = [q for q in read(e/"projection/precision.jsonl") if q["n"] == 0 and q["status"] != 1]
    cases, goals = index(e/"literal/inputs.jsonl"), index(e/"literal/terms.jsonl")
    rows = []
    for q in todo:
        start = time.perf_counter_ns()
        uid = q["id"]
        a, b = [wire(goals[uid][k]) for k in ("lhs", "rhs")]
        ns = a["widths"]
        check(all(lower(decode(graph), cases[uid]["width"])[0] == cases[uid][side]
                  for graph, side in ((a, "left"), (b, "right"))), "typed projection")
        if uid.startswith("0163105c"):
            order = [[i, j] for j in range(max(ns)) for i, w in enumerate(ns) if j < w]
        elif uid.startswith("33c55dd4"):
            order = [[i, j] for i, w in reversed(list(enumerate(ns))) for j in range(w)]
        else:
            raise ValueError("unexpected case")
        size, live, unsafe, diff = check_order(a, b, order, 0)
        check(live and not unsafe and diff is None, "typed proof")
        msg = dict(left=a, right=b, proof=dict(order=order, split=0))
        row = dict(id=uid, method="typed", nodes=size, hash=fingerprint(msg),
                   us=(time.perf_counter_ns()-start)//1000)
        data = (dumps(msg)+"\n").encode()
        (out/(uid+".jsonl")).write_bytes(data)
        for lang, cmd in (("python", [sys.executable, "-O", "-B", str(ROOT/"tools/verify_barrel.py")]),
                          ("node", ["node", str(ROOT/"tools/verify_barrel.mjs")])):
            result = subprocess.run(cmd, input=data, capture_output=True, check=True, timeout=60)
            check(result.stdout == b"VERIFIED\n", "typed replay in "+lang)
        rows.append(row)
        print(uid[:8], size, row["us"], "checked", flush=True)
    return rows


def conditional(task, earlier):
    """There is exactly one flag on the target and no source condition.

    Its result feeds one select, is used only on its true arm, and has no
    other uses. Prove the flag for every choice of that arm. Keep the
    equality of concrete returns unconditional.
    """
    check(earlier == statement(task), "source goal changed")
    data = task["rhs"]
    flagged = [(i, op) for i, op in enumerate(data["ops"]) if op[3]]
    check(len(flagged) == task["flags"] == 1, "unexpected flags")
    i, _ = flagged[0]
    uses = [(j, k) for j, op in enumerate(data["ops"])
            for k, (t, idx, _) in enumerate(op[2]) if t == "v" and idx == i]
    check(len(uses) == 1 and data["result"][:2] != ["v", i], "nonlocal use")
    j, arm = uses[0]
    op, _, refs, _ = data["ops"][j]
    (kind, pos, bits) = refs[0]
    check(op == "select" and arm == 1 and kind == "v" and bits == 1, "guarded branch")
    body, after = earlier.split(" := by\n", 1)
    start, guard = body.rsplit(" ∧\n    ", 1)
    check(" ∧\n" not in start and guard.startswith("("), "one flag")
    return start+f" ∧\n    (b{pos} = 1#1 → {guard}) := by\n"+after


def rounding(task, earlier):
    check(earlier == statement(task), "source goal changed")
    goal = earlier.split(" := by\n")[0]
    tactic = """  dsimp only
  refine ⟨?_, MBA.Range.halfProduct x1 x0, MBA.Range.roundedHalfProduct x1 x0 _ (by decide)⟩
  rw [BitVec.mul_comm]"""
    return "import Rounding\n"+goal+" := by\n"+tactic+"\n"+earlier[earlier.rindex("#print axioms "):]


def run_lean(e, out):
    tasks = index(e/"literal/terms.jsonl")
    directory = e/"typed"
    failed = {r["id"] for r in read(directory/"second/lean.jsonl") if not r["ok"]}
    amended = []
    checks = []
    for uid, goal in tasks.items():
        old = (directory/("Check"+uid+".lean")).read_text("utf8")
        hasmax = any(op[0] in ("smax", "umax") for k in ("lhs", "rhs") for op in goal[k]["ops"])
        check((old != statement(goal)) == hasmax, "unexpected translation difference")
        if hasmax:
            check(uid in failed, "unexpected affected case")
            amended.append(goal)
        elif uid in failed:
            if uid.startswith("0ccd2786"):
                checks.append((uid, "rounding", rounding(goal, old)))
            else:
                checks.append((uid, "selected", conditional(goal, old)))
    check(len(amended) == 9 and len(checks) == 3, "post-hoc selection")
    lines(out/"max-terms.jsonl", amended)
    from argparse import Namespace
    check_max(Namespace(terms=out/"max-terms.jsonl", output=out/"max", jobs=4, runtime=False))
    results = index(out/"max/lean.jsonl")
    results.update(index(out/"max/second/lean.jsonl"))
    rows = []
    for uid, r in results.items():
        check(r["ok"], "corrected goal remains unresolved")
        rows.append(dict(id=uid, method="max", native=r["native"], hash=r["sha256"]))
    os.environ["LEAN_PATH"] = str(out)
    for mod in ("Range", "Rounding"):
        (out/(mod+".lean")).write_bytes((ROOT/"formal"/(mod+".lean")).read_bytes())
        subprocess.run(["lean", "-o", mod+".olean", mod+".lean"], cwd=out, check=True)
    for uid, tag, lean in checks:
        name = "Check"+uid+".lean"
        (out/name).write_text(lean, "utf8")
        p = subprocess.run(["lean", "-j1", name], cwd=out, text=True, capture_output=True, timeout=90)
        log = p.stdout+p.stderr
        (out/(name+".log")).write_text(log, "utf8")
        if p.returncode or uid not in log or "sorryAx" in log:
            raise ValueError(log[:700])
        rows.append(dict(id=uid, method=tag, native=int("._native." in log),
                         hash=sha256(lean.encode()).hexdigest()))
        print(uid[:8], tag, "checked")
    return rows


def table(path, rows):
    with path.open("x", encoding="ascii", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=list(rows[0]), lineterminator="\n")
        writer.writeheader()
        writer.writerows(sorted(rows, key=lambda t: t["id"]))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("selection", type=Path)
    parser.add_argument("output", type=Path)
    a = parser.parse_args()
    o = a.output.resolve()
    o.mkdir(exist_ok=False, parents=True)
    sys.setrecursionlimit(10000)
    table(o/"values.csv", recover_values(a.selection, o))
    table(o/"typed.csv", run_lean(a.selection, o))
