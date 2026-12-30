"""Wave E. Complete count splits and typed symbolic cross-checks."""
from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import json
from pathlib import Path
import resource
import signal
import subprocess
import sys
import time

from .extract import fingerprint, lines, test_translation
from .ir import Skip
from .lower import lower, combined_width, concrete
from .run import ROOT
from .runtime import read
from .runtime_check import alarm, check, instantiate, solve
from .whole_counts import count_plan, signed_variant, increment_variant


def instantiate_checked(body, w, j, k):
    if j >= 0:
        return instantiate(body, w, j, k)
    v, g = lower(body, w)
    test_translation(body, v, g, w)
    return v, [e for _, e in g]


def domain(r):
    return [k for k in range(r["bound"]) if r["domain"] >> k & 1]


def prepare(r):
    a, b = read(r["left"]), read(r["right"])
    plan = count_plan(a)
    check(plan == {k: r[k] for k in plan}, "wrong parameter or domain")
    check(r["pair"] == fingerprint(r["parameter"], r["left"], r["right"]), "wrong pair")
    check(a.signature() == b.signature(), "changed signature")
    if r["track"] == "inventory":
        check(b == signed_variant(a, r["site"]), "wrong signed control")
    else:
        check(r["parameter"] >= 0, "expected a runtime count")
    return a, b


def validate_point(r, a, b, point, kind, k, index):
    j = r["parameter"]
    if j >= 0:
        point[j] = k
    v1, g1 = concrete(a, point)
    v2, g2 = concrete(b, point)
    if kind == "value":
        check(v1 != v2, "typed value witness")
    elif kind == "mutant":
        alt = increment_variant(a, r["site"], j, k)
        check(v1 != concrete(alt, point)[0], "typed mutant witness")
    elif kind == "guard":
        check((g1+g2)[index], "typed guard witness")
    else:
        raise ValueError(kind)


def single(r):
    signal.signal(signal.SIGALRM, alarm)
    resource.setrlimit(resource.RLIMIT_AS, (4 << 30, 4 << 30))
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    d, log, msgs = dict(id=r["id"], reason="", mutant_reason=""), [], {}
    a, b = prepare(r)
    j, ks = r["parameter"], domain(r)
    check(len(ks) == r["counts"] > 0, "empty split")
    stages = ["value", "guard"]
    if r["track"] != "inventory":
        stages.append("mutant")
    try:
        w = combined_width(a, b)
        data = []
        for k in ks:
            x, g = instantiate_checked(a, w, j, k)
            y, h = instantiate_checked(b, w, j, k)
            check(len(g)+len(h) == r["flags"], "wrong flag count")
            z = ""
            if "mutant" in stages and not d["mutant_reason"]:
                try:
                    alt = increment_variant(a, r["site"], j, k)
                    z, _ = instantiate_checked(alt, w, j, k)
                except Skip as e:
                    d["mutant_reason"] = str(e)
            data.append((x, y, g+h, z))
    except Skip as e:
        d["reason"] = str(e)
        for kind in stages:
            d[kind] = d[kind+"_us"] = 0
    else:
        for kind in stages:
            if kind == "mutant" and d["mutant_reason"]:
                d[kind] = d[kind+"_us"] = 0
            else:
                d[kind], d[kind+"_us"] = solve(r, w, data, kind, log, msgs)
        for t in log:
            t["k"] = ks[t["k"]]
            if t["status"] == -1:
                point = json.loads(msgs[t["proof"]])["assignment"]
                xs = [int(point.get("x"+str(i), 0)) for i in range(len(a.params))]
                validate_point(r, a, b, xs, t["kind"], t["k"], t["n"])
    d["joint"] = int(d["value"] == 1 and d["guard"] == 1)
    return d, log, msgs


def symbolic(r):
    import z3 as z
    from .runtime_z3 import interpret

    resource.setrlimit(resource.RLIMIT_AS, (4 << 30, 4 << 30))
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    a, b = prepare(r)
    xs = [z.BitVec("x"+str(i), n) for i, (_, n) in enumerate(a.params)]
    j = r["parameter"]
    invalid = []
    left, source_bad = interpret(a, xs, invalid=invalid)
    right, target_bad = interpret(b, xs)
    legal = z.Not(z.Or(*invalid))
    if j >= 0:
        if r["bound"] < 1 << xs[j].size():
            legal = z.And(legal, z.ULT(xs[j], r["bound"]))
        # Confirm the enumerated mask equals the symbolic domain.
        explicit = z.Or(*(xs[j] == k for k in domain(r)))
        s = z.SolverFor("QF_BV")
        s.set(timeout=10000)
        s.add(legal != explicit)
        check(s.check() == z.unsat, "domain cross-check failed")
    tests = {"value": left != right, "guard": z.Or(*source_bad, *target_bad)}
    if r["track"] != "inventory":
        tests["mutant"] = left != interpret(a, xs, True)[0]
    out = dict(id=r["id"])
    for t, prop in tests.items():
        s = z.SolverFor("QF_BV")
        s.set(timeout=10000)
        s.add(legal, prop)
        start = time.perf_counter_ns()
        status = s.check()
        out[t+"_us"] = (time.perf_counter_ns()-start)//1000
        out[t] = 1 if status == z.unsat else -1 if status == z.sat else 2
        if status == z.sat:
            out[t+"_point"] = [s.model().eval(x, model_completion=True).as_long() for x in xs]
    return out


def replay(messages):
    digests = list(messages)
    for cmd in ([sys.executable, "-B", "-O", str(ROOT/"tools/verify_precision.py"), "--jsonl"],
                ["node", str(ROOT/"tools/verify_precision.mjs"), "--jsonl"]):
        for i in range(0, len(digests), 180):
            sample = [messages[d] for d in digests[i:i+180]]
            p = subprocess.run(cmd, text=True, input="\n".join(sample)+"\n", timeout=300,
                               check=True, capture_output=True)
            check(p.stdout.splitlines() == ["VERIFIED"]*len(sample), "replay failed")


def run(args):
    path = args.output
    path.mkdir(parents=True, exist_ok=False)
    cases = list(map(json.loads, args.inputs.read_text().splitlines()))
    rows, log, messages = [], [], {}
    with ProcessPoolExecutor(max_workers=args.jobs) as pool:
        for d, sub, proofs in pool.map(single, cases):
            rows.append(d)
            log.extend(sub)
            messages.update(proofs)
    replay(messages)
    lines(path/"checks.jsonl", log)
    lines(path/"status.jsonl", rows)
    print("pairs", len(rows), "split tasks", len(log), "distinct objects", len(messages))
    print(Counter((r["value"], r["guard"], r.get("mutant"), r["reason"]) for r in rows))
    with ProcessPoolExecutor(max_workers=args.jobs) as pool:
        external = list(pool.map(symbolic, cases))
    lines(path/"z3.jsonl", external)
    print("symbolic", Counter((r["value"], r["guard"], r.get("mutant")) for r in external))
    for a, b in zip(rows, external, strict=True):
        check(a["id"] == b["id"], "misalignment")
        for k in ("value", "mutant", "guard"):
            if a.get(k) in (-1, 1) and b[k] == -a[k]:
                raise ValueError(("contradiction", a["id"], k))


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("inputs", type=Path)
    ap.add_argument("output", type=Path)
    ap.add_argument("--jobs", type=int, default=4)
    run(ap.parse_args())
