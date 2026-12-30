"""Exact minimum and maximum hits over all minimum source test sets.

Given an independently certified minimum, a separator supplies coordinates
in M/2M. Discover bases for the two classes by proposing concrete inputs.
Check their ranks, construct both extreme sets, and regenerate all missing
directions as guarded Lean goals. Discovery has no authority to certify.
"""
from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import csv
from hashlib import sha256
import json
from pathlib import Path
import re
import resource
import subprocess

import z3 as z

from experiments.check_sets import matrix_product, separators
from .observation import augment, order
from .post_e import read
from .run import dumps
from .runtime import read as body
from .runtime_z3 import interpret
from .trace_proof import fit, linear, typed, widths
from .typed import check, lean_body
from .whole_lean import conjunction


def table(path):
    with path.open(encoding="ascii") as f:
        return list(csv.DictReader(f))


def load_points(path, claim):
    data = path.read_bytes()
    check(sha256(data).hexdigest() == claim, "wrong input points")
    return json.loads(data)


def insert(pivots, v):
    check(v >= 0, "negative coordinate")
    while v:
        i = v.bit_length()-1
        if i not in pivots:
            pivots[i] = v
            return True
        v ^= pivots[i]
    return False


def orthogonal(vectors, k):
    """A binary basis of the orthogonal complement, packed low bit first."""
    basis = {}
    for v in vectors:
        check(0 <= v < 1 << k, "coordinate overflow")
        insert(basis, v)
    out = []
    for i in range(k):
        if i in basis:
            continue
        v = 1 << i
        for j, u in sorted(basis.items()):
            v |= ((u & v).bit_count() & 1) << j
        out.append(v)
    check(all(not ((v & x).bit_count() & 1) for v in out for x in vectors), "orthogonality")
    pivots = {}
    check(all(insert(pivots, v) for v in out) and len(basis)+len(out) == k, "codimension")
    return out


def packed(row, c, w):
    values = matrix_product([row], c, w)[0]
    check(all(x in (0, 1 << (w-1)) for x in values), "outside known quotient")
    return sum(bool(x) << j for j, x in enumerate(values))


def columns(matrix, c, w, vectors):
    """Lift binary forms. Check each on the source basis before use."""
    k, m = len(matrix), 1 << w
    for v in orthogonal(vectors, k):
        rhs = [(v >> j & 1) << (w-1) for j in range(k)]
        first = [sum(x for j, x in enumerate(row) if v >> j & 1) % m for row in c]
        tries = [first] + [[x % m for x in fit(matrix, rhs, w, rev)] for rev in (False, True)]
        col = min(tries, key=lambda q: sum(min(x, m-x).bit_length()+2 for x in q if x))
        check(matrix_product(matrix, [[x] for x in col], w) == [[x] for x in rhs], "bad lift")
        div = min(x & -x for x in col if x)
        yield w+1-div.bit_length(), [x//div for x in col]


def propose(a, b, want, cols):
    """Get a legal input of this color outside the proposed subspace."""
    xs = [z.BitVec("x"+str(i), n) for i, n in enumerate(a["widths"])]
    words = xs.copy()
    v, g = interpret(body(a), xs, history=words)
    u, h = interpret(body(b), xs)
    fail = z.Or(v != u, *h)
    goals = []
    for s, coeff in cols:
        eq = z.BitVecVal(coeff[0], s)
        for x, n in zip(words, coeff[1:], strict=True):
            if n:
                item = z.ZeroExt(s-x.size(), x) if s >= x.size() else z.Extract(s-1, 0, x)
                eq = eq+n*item
        goals.append(eq != 0)
    solver = z.SolverFor("QF_BV")
    solver.set(timeout=5000)
    solver.add(z.Not(z.Or(*g)), fail if want else z.Not(fail), z.Or(*goals))
    state = solver.check()
    if state != z.sat:
        return None
    model = solver.model()
    return [str(model.eval(x, model_completion=True).as_long()) for x in xs]


def discover(a, b, source):
    _, w = widths(a)
    old = [augment(a, b, p) for p in source]
    matrix = [x[:-1] for x in old]
    c = separators(matrix, w)
    result = []
    for want in range(2):
        pts = [p for p, row in zip(source, old, strict=True) if row[-1] == want]
        pivots = {}
        for i, row in enumerate(old):
            if row[-1] == want:
                insert(pivots, 1 << i)
        while len(pivots) < len(matrix):
            cols = list(columns(matrix, c, w, list(pivots.values())))
            point = propose(a, b, want, cols)
            if point is None:
                break
            row = augment(a, b, point)
            check(row[-1] == want and insert(pivots, packed(row[:-1], c, w)), "invalid proposal")
            pts.append(point)
        result.append(pts)
    return result


def certify(a, b, source, proof, log_card):
    """Regenerate two attaining bases and the universal bounds.

    Every point is evaluated on the caller's programs. The candidate proof
    consists solely of two lists of input assignments.
    """
    ns, w = widths(a)
    check(ns == b["widths"] and a["ret"][0] == b["ret"][0], "signature")
    base = [augment(a, b, point) for point in source]
    matrix = [r[:-1] for r in base]
    k = len(matrix)
    check(order(matrix, w) == log_card, "source size")
    c = separators(matrix, w)
    check(type(proof) is list and len(proof) == 2, "need both colors")
    sets, forms = [], []
    for want, points in enumerate(proof):
        check(type(points) is list and len(points) <= k, "class bound")
        candidates, pivots = [], {}
        for point in points:
            row = augment(a, b, point)
            code = packed(row[:-1], c, w)
            check(row[-1] == want and insert(pivots, code), "wrong color or dependent")
            candidates.append((row[:-1], code))
        cols = list(columns(matrix, c, w, [v for _, v in candidates]))
        check(len(candidates)+len(cols) == k, "unproved dimension")
        forms.append(cols)
        sets.append(candidates)
    for want in range(2):
        selected, pivots = [], {}
        for row, code in sets[want]+sets[1-want]:
            if insert(pivots, code):
                selected.append(row)
        check(len(selected) == k and order(selected, w) == log_card, "extreme set not complete")
        separators(selected, w)
    lo, hi = k-len(sets[0]), len(sets[1])
    hits = sum(r[-1] for r in base)
    check(0 <= lo <= hits <= hi <= k, "invalid interval")
    return lo, hi, hits, forms


def statement(a, b, forms):
    ns, w = widths(a)
    program = typed(a)
    gs, gt = [], []
    src, v, flags = lean_body(program, "s", counts=gs)
    tgt, u, guards = lean_body(typed(b), "t", counts=gt)
    terms = [("", w), *(("x"+str(i), n) for i, n in enumerate(ns)),
             *(("s"+str(i), t[1]) for i, t in enumerate(program["ops"]))]
    ok = conjunction(gt+guards+[f"{v} = {u}"])
    implications = []
    for want, eqs in enumerate(forms):
        if not eqs:
            continue
        pred = ("¬" if want else "")+"("+ok+")"
        goal = conjunction([linear(s, col, terms) for s, col in eqs])
        implications.append(f"{pred} → ({goal})")
    name = "exposure_"+sha256(dumps([a, b, forms]).encode()).hexdigest()
    args = " ".join(f"(x{i} : BitVec {n})" for i, n in enumerate(ns))
    script = ["import Std", "import Std.Tactic.BVDecide", "set_option maxHeartbeats 12000000",
              "set_option maxRecDepth 8192", f"theorem {name} {args} :", *src, *tgt,
              "    ("+conjunction(gs+flags)+") →", "    "+conjunction(implications)+" := by",
              "  bv_decide (config := { timeout := 20, acNf := true })",
              f"#print axioms {name}", ""]
    return name, "\n".join(script)


# The x264 equation passed only after deleting the common arithmetic
# suffix from the SAT problem. This replaces the proof after := by.
SPECIAL = "exposure_d3b74a4f4c57ed7c184c628f57f7215a7d9739169174368b492aa224c9e70ffb"
TAIL = """  intro s0 s1 s2 s3 s4 s5 t0 t1 t2 t3 t4 t5 h hn
  apply Classical.byContradiction
  intro hne
  apply hn
  refine ⟨h.1, h.2, ?_⟩
  have same : s3 = t3 := by
    clear hn
    bv_decide (config := { timeout := 20, acNf := true })
  exact congrArg (fun a : BitVec 32 => a * x3 + s1) same"""


def replay(a, b, forms, out):
    if not any(forms):
        return dict(status="verified", native=0, lean="")
    name, code = statement(a, b, forms)
    if name == SPECIAL:
        code = code.replace("  bv_decide (config := { timeout := 20, acNf := true })", TAIL)
    file = out/(name+".lean")
    file.write_bytes(code.encode())
    try:
        p = subprocess.run(["lean", "-j1", file.name], cwd=out, capture_output=True, text=True, timeout=75)
        log = p.stdout+p.stderr
        ok = not p.returncode and name in log and "error:" not in log and "sorry" not in log
    except subprocess.TimeoutExpired:
        ok, log = False, "process timeout"
    file.with_suffix(".log").write_text(log, encoding="utf8")
    return dict(status="verified" if ok else "unproved", native=int("._native." in log),
                lean=sha256(code.encode()).hexdigest())


def work(job):
    t, path, record, out, reuse = job
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    uid = t["id"]
    a, b = t["left"], t["right"]
    source = load_points(path, record["payload"])
    check(len(source) == int(record["k"]), "point count")
    filename = uid+".json"
    points = (json.loads((reuse/filename).read_bytes()) if reuse is not None
              else discover(a, b, source))
    # A failed proof may provide a better proposal. Never trust the diagnostic
    # itself. Check the point and the strict increase before retrying.
    steps = 0
    while True:
        proof = (dumps(points)+"\n").encode()
        lo, hi, hits, forms = certify(a, b, source, json.loads(proof), int(record["log_card"]))
        report = replay(a, b, forms, out)
        if report["status"] == "verified":
            check(hi >= 1, "no observed failure")
            break
        if reuse is not None:
            break
        name, _ = statement(a, b, forms)
        log = (out/(name+".log")).read_text("utf8")
        if "found a counterexample" not in log:
            break
        values = {int(i): (x, int(n)) for i, x, n in
                  re.findall(r"(?m)^x([0-9]+) = ([0-9]+)#([0-9]+)$", log)}
        if not values or any(i >= len(a["widths"]) or n != a["widths"][i]
                             for i, (_, n) in values.items()):
            break
        pt = [values.get(i, ("0", 0))[0] for i in range(len(a["widths"]))]
        row = augment(a, b, pt)
        target = row[-1]
        def nonzero(s, col):
            return sum(x*y for x, y in zip(row[:-1], col, strict=True)) % (1 << s)
        if not any(nonzero(s, col) for s, col in forms[target]):
            break
        points[target].append(pt)
        steps += 1
        check(steps <= len(source), "nontermination")
    (out/filename).write_bytes(proof)
    print(uid[:8], report["status"], lo, hits, hi, len(source), flush=True)
    return dict(id=uid, payload=record["payload"], proof=sha256(proof).hexdigest(),
                k=len(source), hits=hits, low=lo, high=hi, equations=sum(map(len, forms)),
                refinements=steps, hint=int(any(forms) and statement(a, b, forms)[0] == SPECIAL), **report)


def run(args):
    d, out = args.selection, args.output.resolve()
    out.mkdir(parents=True, exist_ok=False)
    src = d/"refinement"
    records = {r["id"]: r for r in table(src/"refine.csv") if r["group"] == "control"}
    comp = {r["id"]: r["status"] for r in table(d/"defined/defined.csv")}
    alt = {}
    if args.repair:
        alt = {r["id"]: r for r in table(args.repair/"refine.csv")}
    standalone = {}
    if (d/"minima/diagram.csv").is_file():
        standalone = {r["id"]: r for r in table(d/"minima/diagram.csv") if r["status"] == "accepted"}
    jobs = []
    for t in read(d/"sign/inputs.jsonl"):
        uid = t["id"]
        if comp[uid] not in ("difference", "loss"):
            continue
        record = alt.get(uid, records[uid])
        if record["status"] != "verified" and args.verified_only:
            continue
        if record["status"] != "verified":
            check(uid in standalone and all(record[k] == standalone[uid][k] for k in ("k", "log_card")),
                  "no source proof")
        path = (args.repair if uid in alt else src)/uid/"points.json"
        jobs.append((t, path, record, out, args.replay))
    with ProcessPoolExecutor(args.jobs) as pool:
        rows = list(pool.map(work, jobs))
    keys = list(rows[0]) if rows else ["id", "status"]
    with (out/"exposure.csv").open("x", encoding="ascii", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=keys, lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)
    print(Counter((r["status"], bool(r["low"]), bool(r["hits"])) for r in rows))


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("selection", type=Path)
    ap.add_argument("output", type=Path)
    ap.add_argument("--repair", type=Path)
    ap.add_argument("--verified-only", action="store_true")
    ap.add_argument("--replay", type=Path, help="only reload the pairs of point lists")
    ap.add_argument("--jobs", type=int, default=4)
    run(ap.parse_args())
