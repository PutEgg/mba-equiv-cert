"""Budgeted re-evaluation. Work from the saved protocol input file, with no labels."""
import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import gzip
import hashlib
import json
from pathlib import Path
import resource
import subprocess
import sys
import time
from .run import dumps, tasks, STATUS, LIMIT, ROOT


def child(method):
    cap = 4 << 30
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    resource.setrlimit(resource.RLIMIT_AS, (cap, cap))
    if method == "precision":
        from shiftcert.precision import prove
    else:
        from shiftcert.extended import prove
    query = json.load(sys.stdin)
    t = time.perf_counter_ns()
    ans = prove(*query)
    print(dumps(dict(us=(time.perf_counter_ns()-t)//1000, **ans)))


def solve(job):
    method, q = job
    qid, n, kind, width, left, right = q
    r = dict(id=qid, n=n, kind=kind, method=method, us=0)
    try:
        result = subprocess.run([sys.executable, "-B", "-m", "experiments.programs.extend",
                                 "--child", method],
                                cwd=ROOT, input=dumps([left, right, width]).encode(),
                                check=True, capture_output=True, timeout=LIMIT+.15)
        item = json.loads(result.stdout)
        r.update(status=STATUS[item["status"]], us=item["us"])
        if r["status"] == 1:
            proof = item["certificate"]
            encoded = dumps(proof).encode()
            r.update(rule=proof["rule"], size=len(encoded), digest=hashlib.sha256(encoded).hexdigest(),
                     links=len(proof.get("links", [])), mode=proof.get("mode", ""))
            if method == "precision":
                r["active"] = sum(int(x).bit_count() for x in proof.get("active", {}).values())
                r["precision"] = proof.get("precision", 0)
            return r, {"certificate": proof}
        if r["status"] == -1:
            return r, {"assignment": item["assignment"]}
        r.update(limits=item.get("limits", []))
    except subprocess.TimeoutExpired:
        r.update(status=2)
    except subprocess.CalledProcessError as exc:
        r.update(status=3, note=exc.stderr.decode(errors="replace")[-300:])
    except (ValueError, OSError, ArithmeticError, LookupError, TypeError) as exc:
        r.update(status=3, note=repr(exc)[:300])
    return r, None


def name(r):
    return r["id"]+"_"+str(r["n"])+"_"+r["method"]+".json.gz"


def replay(queries, records, evidence):
    expected = {(i, n): (w, a, b) for i, n, _, w, a, b in queries}
    final = [r for r in records if r["status"] in (1, -1)]
    for start in range(0, len(final), 100):
        batch = final[start:start+100]
        group = []
        for r in batch:
            w, a, b = expected[r["id"], r["n"]]
            key = "certificate" if r["status"] == 1 else "assignment"
            obj = json.loads(gzip.decompress((evidence/name(r)).read_bytes()))
            if set(obj) != {key}:
                raise ValueError("wrong evidence type")
            if key == "certificate":
                digest = hashlib.sha256(dumps(obj[key]).encode()).hexdigest()
                if digest != r["digest"]:
                    raise ValueError("corrupt stored certificate")
            group.append(dumps(dict(left=a, right=b, width=w, **obj)))
        tool = "verify_precision" if batch[0]["method"] == "precision" else "verify_words"
        for label, cmd in [("python", [sys.executable, "-B", "-O", str(ROOT/"tools"/(tool+".py"))]),
                           ("js", ["node", str(ROOT/"tools"/(tool+".mjs"))])]:
            proc = subprocess.run(cmd+["--jsonl"], input="\n".join(group)+"\n", capture_output=True,
                                  text=True, check=True, timeout=240)
            for r, msg in zip(batch, proc.stdout.splitlines(), strict=True):
                r[label] = int(msg == "VERIFIED")
                if not r[label]:
                    r["status"] = 4


def main():
    if len(sys.argv) == 3 and sys.argv[1] == "--child" and sys.argv[2] in ("extended", "precision"):
        child(sys.argv[2])
        return
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("inputs", type=Path)
    ap.add_argument("output", type=Path)
    ap.add_argument("--jobs", type=int, default=6)
    ap.add_argument("--precision", action="store_true", help="Post-B portfolio")
    opts = ap.parse_args()
    method = "precision" if opts.precision else "extended"
    data = list(tasks(opts.inputs))
    if not data or len({(r[0], r[1]) for r in data}) != len(data):
        raise ValueError("empty or duplicate tasks")
    ev = opts.output/"evidence"
    ev.mkdir(parents=True, exist_ok=True)
    rows = []
    begin = time.monotonic()
    with (opts.output/(method+".partial")).open("x") as fp, ProcessPoolExecutor(opts.jobs) as pool:
        for rec, item in pool.map(solve, ((method, q) for q in data)):
            if item is not None:
                packed = gzip.compress(dumps(item).encode(), mtime=0, compresslevel=4)
                (ev/name(rec)).write_bytes(packed)
            rows.append(rec)
            print(dumps(rec), file=fp, flush=True)
            if len(rows) % 160 == 0:
                print(method, len(rows), "of", len(data), flush=True)
    replay(list(tasks(opts.inputs)), rows, ev)
    with (opts.output/(method+".jsonl")).open("x") as fp:
        for r in rows:
            print(dumps(r), file=fp)
    print(method, round(time.monotonic()-begin, 2),
          Counter(("mutant" if r["n"] < 0 else "value" if not r["n"] else "flag", r["status"])
                  for r in rows), Counter(r.get("rule") for r in rows), flush=True)


if __name__ == "__main__":
    main()
