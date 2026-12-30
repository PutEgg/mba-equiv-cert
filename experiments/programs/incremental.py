"""One-coordinate extension over Z/(2^w). Retrospective word-valued experiment.

The source basis and its log cardinality are verified upstream. The
universal check for the extension is a single scalar congruence. Candidates
and their separator and size checks are reconstructed from actual inputs.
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

from experiments.check_sets import separators
from .observation import order
from .post_e import read
from .run import dumps
from .runtime import read as body
from .runtime_z3 import interpret
from .trace_proof import at, fit, linear, typed, widths
from .typed import check, lean_body
from .use_trace import zero_substitution
from .whole_lean import conjunction


def certificate(matrix, w, old, source=None):
    """Find a single equation sufficient for membership, given the projection.

    old = log2 |M|. A known old coordinate can serve as an initial prediction.
    No guessed equation is trusted, even when fit() succeeds.
    """
    size = order(matrix, w)
    h = size-old
    check(0 <= h <= w, "impossible size of projection fiber")
    separators(matrix, w)
    modulus = 1 << w
    init = [0]*(len(matrix[0])-1)
    if source is not None:
        init[source] = -(1 << h)
    vals = [(-((1 << h)*r[-1]+sum(x*y for x, y in zip(r[:-1], init, strict=True)))) % modulus
            for r in matrix]
    if any(vals):
        fit_rows = [v[:-1] for v in matrix]
        def cost(a):
            return sum(min(b, modulus-b).bit_length()+2 for b in a if b)
        choices = []
        for rev in (False, True):
            found = fit(fit_rows, vals, w, rev)
            choices.append([(x+y) % modulus for x, y in zip(init, found, strict=True)])
        init = min(choices, key=cost)
    col = [v % modulus for v in init+[(1 << h)]]
    check(all(sum(x*y for x, y in zip(v, col, strict=True)) % modulus == 0 for v in matrix),
          "invalid predicted column")
    return h, col


def appended(t):
    a, b, j = t["left"], t["right"], t["site"]
    zero_substitution(a, b, j)
    _, n, refs, _, _ = a["ops"][j]
    # Only add the arithmetic result. This does not evaluate the target suffix.
    p = dict(a, ops=a["ops"]+[["ashr", n, refs[:], [], 0]])
    return p, 1+len(p["widths"])+j


def query(p, ns, w, column):
    xs = [z.BitVec("v"+str(i), n) for i, n in enumerate(ns)]
    values = xs.copy()
    _, bad = interpret(body(p), xs, history=values)
    eq = z.BitVecVal(column[0], w)
    for x, c in zip(values, column[1:], strict=True):
        if c:
            eq = eq+z.ZeroExt(w-x.size(), x)*c
    check(column[-1] != 0, "vacuous column")
    s = z.SolverFor("QF_BV")
    s.set(timeout=5000)
    s.add(z.Not(z.Or(*bad)), eq != 0)
    state = s.check()
    if state != z.sat:
        # Includes timeouts. Success depends only on proof replay below.
        return None
    model = s.model()
    # Prefer an equation failure of low valuation. Each legal input that
    # violates the current column necessarily enlarges the fiber.
    h = w
    while True:
        d = model.eval(eq, model_completion=True).as_long()
        e = (d & -d).bit_length()-1
        check(0 <= e < h, "valuation did not decrease")
        if not e:
            break
        h = e
        s.add(z.Extract(e-1, 0, eq) != 0)
        if s.check() != z.sat:
            break
        model = s.model()
    return [str(model.eval(v, model_completion=True).as_long()) for v in xs]


def obligation(p, col):
    ns, w = widths(p)
    data = typed(p)
    counts = []
    lines, _, guards = lean_body(data, "s", counts=counts)
    terms = [("", w), *(("x"+str(i), n) for i, n in enumerate(ns)),
             *(("s"+str(i), u[1]) for i, u in enumerate(data["ops"]))]
    common = min((x & -x) for x in col if x)
    goal = linear(w+1-common.bit_length(), [x//common for x in col], terms)
    name = "fiber_"+sha256(dumps([p, col]).encode()).hexdigest()
    args = " ".join(f"(x{i} : BitVec {n})" for i, n in enumerate(ns))
    script = ["import Std", "import Std.Tactic.BVDecide", "set_option maxHeartbeats 12000000",
              "set_option maxRecDepth 8192", f"theorem {name} {args} :", *lines,
              f"    ({conjunction(counts+guards)}) → ({goal}) := by",
              "  bv_decide (config := { timeout := 20, acNf := true })",
              f"#print axioms {name}", ""]
    return name, "\n".join(script)


def replay(p, col, out):
    name, stmt = obligation(p, col)
    path = out/(name+".lean")
    path.write_bytes(stmt.encode())
    try:
        r = subprocess.run(["lean", "-j1", path.name], cwd=out, capture_output=True, text=True, timeout=75)
        log = r.stdout+r.stderr
        ok = r.returncode == 0 and name in log and "error:" not in log and "sorry" not in log
    except subprocess.TimeoutExpired:
        ok, log = False, "process timeout"
    path.with_suffix(".log").write_text(log, encoding="utf8")
    return dict(status="verified" if ok else "unproved", native=int("._native." in log),
                lean=sha256(stmt.encode()).hexdigest())


def grow(p, site, points, size):
    ns, w = widths(p)
    base = [at(p, v) for v in points]
    check(order([x[:-1] for x in base], w) == size, "wrong source size")
    first, col = certificate(base, w, size, site)
    h, extra, changes = first, [], 0
    while h < w:
        proposal = query(p, ns, w, col)
        if proposal is None:
            break
        new, col = certificate(base+[at(p, proposal)], w, size, site)
        check(new > h, "no strict growth")
        # Submodules between the lifted basis and M x R form a chain.
        # The strongest extra point so far suffices on its own.
        extra = [proposal]
        changes += 1
        h = new
    check(h < w, "unreachable for an even coordinate difference")
    return first, h, col, extra, changes


def work(job):
    record, t, path, out = job
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    uid = t["id"]
    payload = path.read_bytes()
    check(sha256(payload).hexdigest() == record["payload"], "different source points")
    points = json.loads(payload)
    check(len(points) == int(record["k"]), "basis length")
    p, j = appended(t)
    _, w = widths(p)
    size = int(record["log_card"])
    start = time.perf_counter_ns()
    first, final, col, extra, calls = grow(p, j, points, size)
    check(first <= final < w and bool(extra) == (first < final), "wrong extension")
    proof = (dumps(extra)+"\n").encode()
    (out/(uid+".json")).write_bytes(proof)
    t0 = time.perf_counter_ns()
    result = replay(p, col, out)
    end = time.perf_counter_ns()
    print(uid[:8], result["status"], first, final, calls, flush=True)
    return dict(id=uid, payload=record["payload"], proof=sha256(proof).hexdigest(),
                k=len(points), new=len(points)+len(extra), w=w, n=p["ops"][-1][1],
                log_card=size, first=first, final=final, changes=calls,
                terms=sum(c != 0 for c in col), us=(t0-start)//1000, replay_us=(end-t0)//1000,
                **result)


def run(args):
    d = args.selection
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=False)
    def table(path):
        with path.open(encoding="ascii") as f:
            return list(csv.DictReader(f))
    direct = d/"refinement"
    records = {r["id"]: (r, direct) for r in table(direct/"refine.csv") if r["group"] == "control"}
    if args.repair:
        for r in table(args.repair/"refine.csv"):
            check(records[r["id"]][0]["status"] == "unproved" and r["status"] == "verified",
                  "different population for repair")
            records[r["id"]] = r, args.repair
    checks = {}
    if (d/"minima/diagram.csv").exists():
        checks = {r["id"]: r for r in table(d/"minima/diagram.csv") if r["status"] == "accepted"}
    jobs = []
    for case in read(d/"sign/inputs.jsonl"):
        uid = case["id"]
        row, directory = records[uid]
        if row["status"] != "verified" and args.verified_only:
            continue
        if row["status"] != "verified":
            check(all(checks[uid][k] == row[k] for k in ("k", "log_card")), "no source minimum")
        jobs.append((row, case, directory/uid/"points.json", out))
    if not jobs:
        print("No certified bases")
        return
    with ProcessPoolExecutor(args.jobs) as pool:
        values = list(pool.map(work, jobs))
    with (out/"incremental.csv").open("x", encoding="ascii", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=list(values[0]), lineterminator="\n")
        writer.writeheader()
        writer.writerows(values)
    print(Counter((r["status"], r["first"] != r["final"], r["final"] > 0) for r in values))


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("selection", type=Path)
    ap.add_argument("output", type=Path)
    ap.add_argument("--repair", type=Path)
    ap.add_argument("--verified-only", action="store_true")
    ap.add_argument("--jobs", type=int, default=4)
    run(ap.parse_args())
