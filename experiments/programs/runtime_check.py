"""Case splits over the legal values of a single runtime count."""
from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from dataclasses import replace
import json
from pathlib import Path
import random
import resource
import signal
import subprocess
import sys
import time

from .extract import fingerprint, lines
from .ir import Body, Skip, lit, need
from .lower import concrete, lower, combined_width
from .runtime import read, SHIFTS, FUNNEL, symbol, parameter
from .run import ROOT, dumps, STATUS
from shiftcert.terms import evaluate, parse
from shiftcert.precision import prove

LIMIT = 10.15


def check(ok, reason):
    if not ok:
        raise ValueError(reason)


def specialize(body, j, k):
    """Substitute the parameter globally. Fold only provably constant shift counts."""
    param = body.params[j][0]
    constants, steps = {param: str(k)}, []

    def subst(x):
        return str(k) if x == param else x

    for name, z in body.ops:
        args = [subst(x) for x in z.args]
        if z.op in SHIFTS+FUNNEL:
            c = constants.get(args[-1], args[-1])
            need(not c.startswith("%"), "dependent")
            if z.op in SHIFTS:
                need(lit(c, z.w) < z.w, "overshift")
            args[-1] = c
        step = replace(z, args=tuple(args))
        steps.append((name, step))
        folded = tuple(constants.get(x, x) for x in args)
        if all(not v.startswith("%") for v in folded):
            temp = Body([], [(name, replace(z, args=folded))], (z.result, name))
            constants[name] = str(concrete(temp, [])[0])
    n, v = body.ret
    return Body(body.params, steps, (n, subst(v)))


def alter(a, k):
    for i, (name, z) in enumerate(a.ops):
        if symbol(z) and z.op == "lshr":
            new = replace(z, args=(z.args[0], str((k+1) % z.w)))
            return Body(a.params, [*a.ops[:i], (name, new), *a.ops[i+1:]], a.ret)
    raise ValueError("missing mutation site")


def instantiate(body, w, j, k):
    instance = specialize(body, j, k)
    value, guards = lower(instance, w)
    try:
        expr = parse(value, w)
        conditions = [parse(x, w) for _, x in guards]
    except (ValueError, RecursionError) as e:
        raise Skip("parser") from e
    rng = random.Random(10213+k)
    points = [[x]*len(body.params) for x in (0, 1, (1 << w)-1, 1 << (w-1))]
    points += [[rng.getrandbits(w) for _ in body.params] for _ in range(4)]
    for p in points:
        p[j] = k
        direct = concrete(body, p)
        check(concrete(instance, p) == direct, "specialization mismatch")
        env = {"x"+str(i): v for i, v in enumerate(p)}
        check(evaluate(expr, env, w) == direct[0], "lowering mismatch")
        check([bool(evaluate(t, env, w)) for t in conditions] == direct[1], "guard mismatch")
    return value, [x for _, x in guards]


def queries(r):
    a, b, j = read(r["left"]), read(r["right"]), r["parameter"]
    check(parameter(a) == j and a.params[j][1] == r["counts"] and a.signature() == b.signature(),
          "count coordinates")
    check(r["pair"] == fingerprint(j, r["left"], r["right"]), "wrong pair")
    w = combined_width(a, b)
    data = []
    for k in range(r["counts"]):
        x, g = instantiate(a, w, j, k)
        y, h = instantiate(b, w, j, k)
        z, _ = instantiate(alter(a, k), w, j, k)
        check(len(g)+len(h) == r["flags"], "guard number")
        data.append((x, y, g+h, z))
    return w, data


def alarm(*_):
    raise TimeoutError


def solve(row, w, data, kind, log, messages):
    start = time.perf_counter_ns()
    local = {}
    status = 1
    counts = len(data)
    try:
        signal.setitimer(signal.ITIMER_REAL, LIMIT)
        for k, (x, y, guards, z) in enumerate(data):
            tasks = [(x, y)] if kind == "value" else [(x, z)] if kind == "mutant" else [(g, "0") for g in guards]
            for n, (a, b) in enumerate(tasks):
                if (a, b) not in local:
                    result = prove(a, b, w)
                    s = STATUS[result["status"]]
                    digest = rule = ""
                    if s:
                        part = "certificate" if s == 1 else "assignment"
                        m = dict(left=a, right=b, width=w, **{part: result[part]})
                        digest = fingerprint(m)
                        rule = result[part]["rule"] if s == 1 else "point"
                        messages[digest] = dumps(m)
                    local[a, b] = s, rule, digest
                s, rule, digest = local[a, b]
                log.append(dict(id=row["id"], kind=kind, k=k, n=n, query=fingerprint(w, a, b),
                                status=s, rule=rule, proof=digest))
                status = min(status, s)
                if s == -1:
                    break
            if status == -1:
                break
    except TimeoutError:
        status = 2
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
    if status == 1:
        number = counts*(row["flags"] if kind == "guard" else 1)
        check(sum(r["kind"] == kind for r in log) == number, "incomplete split")
    return status, (time.perf_counter_ns()-start)//1000


def single(r):
    signal.signal(signal.SIGALRM, alarm)
    resource.setrlimit(resource.RLIMIT_AS, (4 << 30, 4 << 30))
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    d, log, msgs = dict(id=r["id"], reason=""), [], {}
    try:
        w, data = queries(r)
    except Skip as e:
        d.update(reason=str(e), value=0, guard=0, mutant=0, value_us=0, guard_us=0, mutant_us=0)
    else:
        for kind in ("value", "guard", "mutant"):
            d[kind], d[kind+"_us"] = solve(r, w, data, kind, log, msgs)
    d["joint"] = int(d["value"] == 1 and d["guard"] == 1)
    return d, log, msgs


def run(args):
    path = args.output
    path.mkdir(parents=True, exist_ok=False)
    inputs = list(map(json.loads, args.inputs.read_text().splitlines()))
    rows, log, messages = [], [], {}
    with ProcessPoolExecutor(max_workers=args.jobs) as pool:
        for d, sub, proofs in pool.map(single, inputs):
            rows.append(d)
            log.extend(sub)
            messages.update(proofs)
    digests = list(messages)
    for cmd in ([sys.executable, "-B", "-O", str(ROOT/"tools/verify_precision.py"), "--jsonl"],
                ["node", str(ROOT/"tools/verify_precision.mjs"), "--jsonl"]):
        for i in range(0, len(digests), 200):
            sample = [messages[d] for d in digests[i:i+200]]
            p = subprocess.run(cmd, text=True, input="\n".join(sample)+"\n", timeout=180,
                               check=True, capture_output=True)
            check(p.stdout.splitlines() == ["VERIFIED"]*len(sample), "replay disagreement")
    lines(path/"checks.jsonl", log)
    lines(path/"status.jsonl", rows)
    print("pairs", len(rows), "split tasks", len(log), "distinct checked objects", len(messages))
    for label in ("reason", "value", "guard", "joint", "mutant"):
        print(label, Counter(r[label] for r in rows))


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("inputs", type=Path)
    ap.add_argument("output", type=Path)
    ap.add_argument("--jobs", type=int, default=4)
    run(ap.parse_args())
