"""Find legal traces by counterexample refinement. Rebuild coverage in Lean."""
from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import csv
from hashlib import sha256
import json
from pathlib import Path
import resource
import signal
import sys
import time

import z3 as z

from tools.verify_diagram_set import generators
from .barrel import points
from .run import dumps
from .runtime import read
from .runtime_check import alarm, check
from .runtime_z3 import interpret
from .trace_proof import at, columns, replay, widths


def neighbours(point, ns):
    """Explore around one valid assignment without assuming its constraints."""
    base = list(map(int, point))
    seen = {tuple(base)}
    for i, n in enumerate(ns):
        mask = (1 << n)-1
        for new in (0, 1, 2, 3, 15, 63, mask, mask >> 1, 1 << (n-1), 0xaaaaaaaaaaaaaaaa, base[i]+1):
            q = base.copy()
            q[i] = new & mask
            if tuple(q) not in seen:
                seen.add(tuple(q))
                yield list(map(str, q))
        for j, m in enumerate(ns):
            if i == j or m != n:
                continue
            for diff in (1, 3, 1 << (n-2 if n > 1 else 0)):
                q = base.copy()
                q[i] = (base[i]+diff) & mask
                q[j] = (base[j]-diff) & mask
                if tuple(q) not in seen:
                    seen.add(tuple(q))
                    yield list(map(str, q))


def varying(p, rows):
    ns = p["widths"]
    positions = {"%a"+str(i): i+1 for i in range(len(ns))}
    count, variable, logical, first = 0, 0, 0, -1
    for i, (op, _, xs, _, _) in enumerate(p["ops"]):
        if op in ("lshr", "ashr", "shl", "fshl", "fshr") and xs[-1].startswith("%"):
            col = positions[xs[-1]]
            count += 1
            varies = int(len({r[col] for r in rows}) > 1)
            variable += varies
            if op == "lshr":
                if first < 0:
                    first = varies
                logical += varies
        positions["%t"+str(i)] = 1+len(ns)+i
    return dict(sites=count, varying=variable, logical=logical, first=first)


def seek(p, log):
    ns, w = widths(p)
    body = read(p)
    xs = [z.BitVec("a"+str(i), n) for i, n in enumerate(ns)]
    trace = xs.copy()
    _, bad = interpret(body, xs, history=trace)
    good = z.Not(z.Or(*bad))

    def resize(t, s):
        if t.size() > s:
            return z.Extract(s-1, 0, t)
        return z.ZeroExt(s-t.size(), t)

    def uncovered(s, q):
        expr = z.BitVecVal(q[0], s)
        for digit, x in zip(q[1:], trace, strict=True):
            if digit:
                expr = expr+digit*resize(x, s)
        return expr != 0

    pool = []
    # These inexpensive constant assignments are only proposals.
    for test in points(ns):
        try:
            pool.append(at(p, test))
        except ValueError:
            continue
    def explore(test):
        for other in neighbours(test, ns):
            try:
                pool.append(at(p, other))
            except ValueError:
                continue
    if pool:
        explore(pool[0][1:1+len(ns)])
    old = -1
    while True:
        subset, size = generators(pool, w)
        check(size > old, "counterexample failed to grow the span")
        old = size
        b = [pool[i] for i in subset]
        log.update(k=len(b), log_card=size, rank=generators(b, 1)[1])
        if b:
            needed = columns(b, w, p)
            if not needed:
                break
        s = z.SolverFor("QF_BV")
        s.set(timeout=5000)
        s.add(good)
        if b:
            s.add(z.Or(*(uncovered(n, c) for n, c in needed)))
        result = s.check()
        log["calls"] += 1
        if result == z.unsat:
            if not b:
                log["status"] = "empty"
                return None
            break
        if result != z.sat:
            # An inconclusive proposal can still be proved by Lean. Keep the
            # discovery failure separate. Never use it to assert coverage.
            log["inconclusive"] = 1
            if b:
                break
            log["status"] = "unknown"
            return None
        witness = s.model()
        proposed = [str(witness.eval(x, model_completion=True).as_long()) for x in xs]
        pool = b+[at(p, proposed)]
        log["added"] += 1
        if log["added"] <= 2:
            explore(proposed)
    log.update(varying(p, b))
    return [[str(v) for v in r[1:len(ns)+1]] for r in b]


def solve(job):
    p, group, uid, folder = job
    signal.signal(signal.SIGALRM, alarm)
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    sys.setrecursionlimit(10000)
    log = dict(group=group, id=uid, status="miss", added=0, calls=0, k=0, rank=0, log_card=0,
               sites=0, varying=0, logical=0, first=-1, inconclusive=0,
               equations=0, payload="", lean="", native=0, us=0, replay_us=0)
    start = time.perf_counter_ns()
    candidate = None
    old = resource.getrlimit(resource.RLIMIT_AS)
    try:
        resource.setrlimit(resource.RLIMIT_AS, (4 << 30, old[1]))
        signal.setitimer(signal.ITIMER_REAL, 45)
        candidate = seek(p, log)
    except TimeoutError:
        log.update(status="timeout")
    except (MemoryError, z.Z3Exception):
        log.update(status="resource")
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
        resource.setrlimit(resource.RLIMIT_AS, old)
    log["us"] = (time.perf_counter_ns()-start)//1000
    if candidate:
        key = folder/uid
        key.mkdir()
        payload = (dumps(candidate)+"\n").encode()
        (key/"points.json").write_bytes(payload)
        (key/"program.json").write_text(dumps(p)+"\n", encoding="ascii")
        log["payload"] = sha256(payload).hexdigest()
        start = time.perf_counter_ns()
        log.update(replay(p, candidate, key))
        log["replay_us"] = (time.perf_counter_ns()-start)//1000
    print(group, uid[:8], log["status"], log["k"], log["rank"], log["equations"],
          log["added"], log["us"], log["replay_us"], flush=True)
    return log


def collect(inputs):
    for s in inputs:
        tag, path = s.split("=", 1)
        for r in map(json.loads, Path(path).read_text().splitlines()):
            yield tag, r


def run(args):
    folder = args.output.resolve()
    folder.mkdir(exist_ok=False, parents=True)
    jobs = [(r["left"], tag, r["id"], folder) for tag, r in collect(args.inputs)]
    with ProcessPoolExecutor(args.jobs) as pool:
        data = list(pool.map(solve, jobs))
    print(Counter((z_["group"], z_["status"]) for z_ in data))
    with (folder/"refine.csv").open("x", encoding="ascii", newline="") as f:
        keys = list(data[0]) if data else ["group", "id", "status"]
        writer = csv.DictWriter(f, fieldnames=keys, lineterminator="\n")
        writer.writeheader()
        writer.writerows(data)


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("output", type=Path)
    ap.add_argument("inputs", nargs="+", help="one or more group=path/to/inputs.jsonl")
    ap.add_argument("--jobs", type=int, default=3)
    run(ap.parse_args())
