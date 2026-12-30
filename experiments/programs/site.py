"""Post-F. A distinction at the changed site can disappear before the return."""
from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import csv
from hashlib import sha256
import json
from pathlib import Path
import resource
import subprocess

import z3 as z

from .defined import validate_point
from .kernel import audit, digest
from .post_e import read
from .run import dumps
from .runtime import read as body
from .runtime_z3 import interpret
from .trace_proof import at, typed
from .typed import lean_body, check
from .use_trace import zero_substitution
from .whole_lean import conjunction


def local(task, points):
    a, b = task["left"], task["right"]
    site = task["site"]
    zero_substitution(a, b, site)
    n = a["ops"][site][1]
    witness = outside = lost = 0
    for point in points:
        x = at(a, point)[1:]
        v, live = validate_point(a, point)
        w, valid = validate_point(b, point)
        check(live, "invalid trace point")
        ref = a["ops"][site][2]
        def lookup(k):
            if not k.startswith("%"):
                return int(k)
            return x[int(k[2:])+(0 if k[1] == "a" else len(a["widths"]))]
        word, count = map(lookup, ref)
        differs = word >= 1 << (n-1) and count != 0
        witness += differs
        outside += valid and v != w
        lost += not valid
        check(differs or (valid and v == w), "a site equality failed to propagate")
    return dict(site_hits=witness, return_hits=outside, lost=lost)


def propose(a, site):
    xs = [z.BitVec("v"+str(i), n) for i, n in enumerate(a["widths"])]
    vals = []
    _, bad = interpret(body(a), xs, history=vals)
    refs = a["ops"][site][2]

    def lookup(v):
        if v.startswith("%"):
            return (vals if v[1] == "t" else xs)[int(v[2:])]
        return z.BitVecVal(int(v), a["ops"][site][1])

    v, k = map(lookup, refs)
    for tag, condition in (("diverge", z.And(v < 0, k != 0)), ("coupled", v < 0)):
        s = z.SolverFor("QF_BV")
        s.set(timeout=5000)
        s.add(z.Not(z.Or(*bad)), condition)
        reply = s.check()
        check(reply != z.unknown, "site proposal timeout")
        if reply == z.sat:
            m = s.model()
            return tag, [m.eval(t, model_completion=True).as_long() for t in xs]
    return "nonnegative", None


def script(a, site, tag, witness):
    data = typed(a)
    counts = []
    lines, _, marks = lean_body(data, "s", counts=counts)
    guard = conjunction(counts+marks)
    op, n, refs, _ = data["ops"][site]
    check(op == "lshr", "wrong operand")

    def ref(t):
        kind, i, w = t
        return f"{i}#{w}" if kind == "k" else ("x" if kind == "x" else "s")+str(i)

    v, k = map(ref, refs)
    high = f"BitVec.msb {v} = true"
    active = f"{high} ∧ {k} ≠ 0#{n}"
    key = digest(dumps([a, site, tag, witness]))
    proof = ["import Std", "import Std.Tactic.BVDecide",
             "set_option maxHeartbeats 12000000", "set_option maxRecDepth 8192"]
    if witness is not None:
        values = [f"    let x{i} : BitVec {w} := {v0}#{w}"
                  for i, (v0, w) in enumerate(zip(witness, data["inputs"], strict=True))]
        expected = active if tag == "diverge" else high
        proof.extend([f"theorem point_{key} :", *values, *lines, f"    ({guard}) ∧ ({expected}) := by",
                      "  decide +kernel", f"#print axioms point_{key}"])
    if tag != "diverge":
        params = " ".join(f"(x{i} : BitVec {w})" for i, w in enumerate(data["inputs"]))
        excluded = high if tag == "nonnegative" else active
        proof.extend([f"theorem universal_{key} {params} :", *lines, f"    ({guard}) → ¬ ({excluded}) := by",
                      "  bv_decide (config := { timeout := 20, acNf := true })",
                      f"#print axioms universal_{key}"])
    return "\n".join(proof+[""]), key


def run(job):
    task, folder, directory, base = job
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    uid = task["id"]
    payload = (directory/uid/"points.json").read_bytes()
    check(base["payload"] == sha256(payload).hexdigest(), "different points")
    info = local(task, json.loads(payload))
    a, site = task["left"], task["site"]
    tag, witness = propose(a, site)
    text, key = script(a, site, tag, witness)
    f = folder/("site_"+uid+".lean")
    f.write_bytes(text.encode())
    try:
        p = subprocess.run(["lean", "-j1", f.name], cwd=folder, text=True, capture_output=True, timeout=75)
        log = p.stdout+p.stderr
        ok = (p.returncode == 0 and "sorry" not in log and "error:" not in log and
              (witness is None or audit("point_"+key, log) is not None) and
              (tag == "diverge" or "universal_"+key in log))
    except subprocess.TimeoutExpired:
        ok, log = False, "process timeout"
    f.with_suffix(".log").write_text(log, encoding="utf8")
    return dict(id=uid, method=tag if ok else "unproved", payload=base["payload"], proof=digest(text),
                native=int("._native." in log), **info)


def main(args):
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=False)
    d = args.selection/"refinement"
    with (d/"refine.csv").open(encoding="ascii") as fp:
        bases = {r["id"]: r for r in csv.DictReader(fp)}
    amended = {}
    if args.repair:
        with (args.repair/"refine.csv").open(encoding="ascii") as fp:
            for r in csv.DictReader(fp):
                check(bases[r["id"]]["status"] == "unproved" and r["status"] == "verified", "repair scope")
                bases[r["id"]] = r
                amended[r["id"]] = args.repair
    jobs = [(t, out, amended.get(t["id"], d), bases[t["id"]]) for t in read(args.selection/"sign/inputs.jsonl")]
    with ProcessPoolExecutor(args.jobs) as pool:
        rows = list(pool.map(run, jobs))
    print(Counter((r["method"], bool(r["site_hits"]), bool(r["return_hits"]), bool(r["lost"]))
                  for r in rows))
    with (out/"site.csv").open("x", encoding="ascii", newline="") as fp:
        table = csv.DictWriter(fp, fieldnames=list(rows[0]), lineterminator="\n")
        table.writeheader()
        table.writerows(rows)


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("selection", type=Path)
    ap.add_argument("output", type=Path)
    ap.add_argument("--repair", type=Path)
    ap.add_argument("--jobs", type=int, default=4)
    main(ap.parse_args())
