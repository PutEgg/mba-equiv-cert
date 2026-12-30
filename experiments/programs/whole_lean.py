"""Typed E audit. All legal source inputs, including derived count values."""
from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess

from .extract import lines
from .typed import audit, check, lean_body, statement
from .run import ROOT


def conjunction(prop):
    return " ∧\n    ".join(f"({c})" for c in prop) if prop else "True"


def full_statement(task):
    name = "whole_"+task["id"]
    params = " ".join(f"(x{i} : BitVec {w})" for i, w in enumerate(task["lhs"]["inputs"]))
    source, target = [], []
    pre, a, ga = lean_body(task["lhs"], "a", counts=source)
    post, b, gb = lean_body(task["rhs"], "b", counts=target)
    check(len(ga)+len(gb) == task["flags"] and source, "trivial or incomplete shift goal")
    checks = [f"{a} = {b}", *ga, *gb, *target]
    return "\n".join(["import Std", "import Std.Tactic.BVDecide",
                      "set_option maxHeartbeats 8000000", "set_option maxRecDepth 8192",
                      f"theorem {name} {params} :", *pre, *post,
                      "    ("+conjunction(source)+") →",
                      "    "+conjunction(checks)+" := by",
                      "  bv_decide (config := { timeout := 15, acNf := true })",
                      f"#print axioms {name}", ""])


def dynamic(task, folder):
    # The implication is universal. A nonempty domain is checked separately
    # in the two barrel consumers and a separate symbolic query.
    name = "Check"+task["id"]
    code = full_statement(task)
    (folder/(name+".lean")).write_text(code, encoding="utf8")
    result = dict(id=task["id"], flags=task["flags"], sha256=sha256(code.encode()).hexdigest())
    try:
        p = subprocess.run(["lean", "-j1", name+".lean"], cwd=folder, text=True, capture_output=True,
                           timeout=60)
        log = p.stdout+p.stderr
        ok = not p.returncode and task["id"] in log and "sorryAx" not in log and "'sorry'" not in log
        result.update(ok=int(ok), native=int("._native." in log))
    except subprocess.TimeoutExpired:
        result.update(ok=0, native=0)
        log = "60-second timeout"
    (folder/(name+".log")).write_text(log, encoding="utf8")
    return result


def run(args):
    folder = args.output.resolve()
    folder.mkdir(exist_ok=False, parents=True)
    tasks = list(map(json.loads, args.terms.read_text().splitlines()))
    lines(folder/"terms.jsonl", tasks)
    with ThreadPoolExecutor(args.jobs) as pool:
        if args.runtime:
            rows = list(pool.map(lambda t: dynamic(t, folder), tasks))
        else:
            rows = list(pool.map(audit, ((t, folder, False) for t in tasks)))
    lines(folder/"lean.jsonl", rows)
    print("first", len(rows), Counter((r["ok"], r["native"]) for r in rows), flush=True)
    if args.runtime:
        return
    first = {r["id"]: r for r in rows}
    path = folder/"second"
    path.mkdir()
    pending = [t for t in tasks if not first[t["id"]]["ok"]]
    for task in pending:
        old = (folder/("Check"+task["id"]+".lean")).read_text("utf8")
        check(old == statement(task), "goal changed")
    if pending:
        (path/"Range.lean").write_bytes((ROOT/"formal/Range.lean").read_bytes())
        subprocess.run(["lean", "-o", "Range.olean", "Range.lean"], cwd=path, check=True)
        os.environ["LEAN_PATH"] = str(path)
    with ThreadPoolExecutor(args.jobs) as pool:
        rows = list(pool.map(audit, ((t, path, True) for t in pending)))
    lines(path/"lean.jsonl", rows)
    print("retry", len(rows), Counter((r["ok"], r["native"]) for r in rows), flush=True)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("terms", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--runtime", action="store_true")
    run(parser.parse_args())
