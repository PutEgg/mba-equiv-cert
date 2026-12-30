"""A second, source-defined endpoint for typed count comparisons.

Find a concrete proposal with Z3. Lean checks either the counterexample,
the empty domain, or the concrete live point AND the universal implication.
This endpoint keeps all modeled guards in the source precondition.
"""
from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import csv
from hashlib import sha256
import json
from pathlib import Path
import resource
import subprocess
import time

import z3 as z

from .run import dumps
from .runtime import read
from .runtime_z3 import interpret
from .trace_proof import typed
from .trace_search import collect
from .typed import check, lean_body
from .whole_lean import conjunction
from tools.verify_diagram_set import widths
from tools.verify_barrel import constant, execute, Diagram, numeral


def choose(a, b):
    xs = [z.BitVec("a"+str(i), n) for i, n in enumerate(a["widths"])]
    v, g = interpret(read(a), xs)
    u, h = interpret(read(b), xs)
    live, valid = z.Not(z.Or(*g)), z.Not(z.Or(*h))

    def query(goal):
        s = z.SolverFor("QF_BV")
        s.set(timeout=5000)
        s.add(live, goal)
        status = s.check()
        if status == z.sat:
            model = s.model()
            return status, [str(model.eval(t, model_completion=True).as_long()) for t in xs]
        return status, None

    state, seed = query(True)
    if state == z.unsat:
        return "empty", None
    if state != z.sat:
        return "unknown", None
    _, point = query(z.And(valid, v != u))
    if point:
        return "difference", point
    _, point = query(z.Not(valid))
    return ("loss", point) if point else ("equal", seed)


def validate_point(p, point):
    ns, _ = widths(p)
    xs = [constant(w, numeral(x, w)) for x, w in zip(point, ns, strict=True)]
    d = Diagram([])
    v, a, b = execute(d, p, xs)
    d.ite.cache_clear()
    del d.ite
    return v, bool(a and b)


def statement(src, dest, kind, point):
    ns, _ = widths(src)
    check(ns == dest["widths"] and src["ret"][0] == dest["ret"][0], "incompatible signatures")
    test = point if point is not None else ["0"]*len(ns)
    l, ok = validate_point(src, test)
    r, target = validate_point(dest, test)
    if kind != "empty":
        check(ok, "invalid source point")
    if kind == "difference":
        check(target and l != r, "incorrect value witness")
    if kind == "loss":
        check(not target, "incorrect loss witness")
    ls, rs = [], []
    left, v, g = lean_body(typed(src), "s", counts=ls)
    right, w, h = lean_body(typed(dest), "t", counts=rs)
    a = conjunction(ls+g)
    b = conjunction(rs+h)
    key = sha256(dumps([src, dest, kind, point]).encode()).hexdigest()
    name = "comparison_"+key
    code = ["import Std", "import Std.Tactic.BVDecide", "set_option maxHeartbeats 12000000",
            "set_option maxRecDepth 8192"]
    values = [f"    let x{i} : BitVec {n} := {x}#{n}"
              for i, (x, n) in enumerate(zip(test, ns, strict=True))]
    if kind in ("equal", "difference", "loss"):
        goal = f"({a})"
        if kind == "difference":
            goal += f" ∧ ({b}) ∧ ({v} ≠ {w})"
        if kind == "loss":
            goal += f" ∧ ¬({b})"
        code.extend([f"theorem live_{key} :", *values, *left,
                     *(right if kind != "equal" else []), f"    {goal} := by",
                     "  decide +kernel", f"#print axioms live_{key}"])
    if kind in ("empty", "equal"):
        params = " ".join(f"(x{i} : BitVec {n})" for i, n in enumerate(ns))
        goal = "False" if kind == "empty" else f"({b}) ∧ ({v} = {w})"
        code.extend([f"theorem {name} {params} :", *left, *right,
                     f"    ({a}) → {goal} := by",
                     "  bv_decide (config := { timeout := 20, acNf := true })",
                     f"#print axioms {name}"])
    else:
        check(kind in ("difference", "loss"), "unknown assertion")
    return "\n".join(code+[""]), key


def attempt(job):
    group, item, folder = job
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    a, b = item["left"], item["right"]
    t = time.perf_counter_ns()
    kind, point = choose(a, b)
    row = dict(group=group, id=item["id"], claim=kind, status="unknown", lean="",
               native=0, us=(time.perf_counter_ns()-t)//1000, replay_us=0)
    if kind == "unknown":
        return row
    script, key = statement(a, b, kind, point)
    file = folder/("compare_"+item["id"]+".lean")
    file.write_text(script, encoding="utf8")
    row["lean"] = sha256(script.encode()).hexdigest()
    t = time.perf_counter_ns()
    try:
        proc = subprocess.run(["lean", "-j1", file.name], cwd=folder, text=True, capture_output=True,
                              timeout=75)
        log = proc.stdout+proc.stderr
        success = (proc.returncode == 0 and "sorryAx" not in log and "'sorry'" not in log and
                   (kind == "empty" or "live_"+key in log) and
                   (kind in ("difference", "loss") or "comparison_"+key in log))
        row.update(status=kind if success else "unproved", native=int("._native." in log))
    except subprocess.TimeoutExpired:
        row.update(status="timeout")
        log = "75-second process timeout"
    row["replay_us"] = (time.perf_counter_ns()-t)//1000
    file.with_suffix(".log").write_text(log, encoding="utf8")
    print(group, row["id"][:8], kind, row["status"], flush=True)
    return row


def run(args):
    folder = args.output.resolve()
    folder.mkdir(exist_ok=False, parents=True)
    jobs = [(tag, item, folder) for tag, item in collect(args.inputs)]
    with ProcessPoolExecutor(args.jobs) as pool:
        data = list(pool.map(attempt, jobs))
    print(Counter((r["group"], r["status"]) for r in data))
    with (folder/"defined.csv").open("x", encoding="ascii", newline="") as f:
        keys = list(data[0]) if data else ["group", "id", "status"]
        out = csv.DictWriter(f, fieldnames=keys, lineterminator="\n")
        out.writeheader()
        out.writerows(data)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("inputs", nargs="+", help="group=path/to/inputs.jsonl")
    parser.add_argument("--jobs", type=int, default=3)
    run(parser.parse_args())
