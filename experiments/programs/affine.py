"""Exploratory minimum-set experiment on every source-side lshr case."""
from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import csv
import json
from pathlib import Path
import resource
import signal
from statistics import median
import subprocess

from .extract import fingerprint
from .run import ROOT, dumps
from .dictionaries import pretty
from shiftcert.terms import Limit, parse, inputs, subterms
from shiftcert.sampling import refine


def handle_timeout(*_):
    raise TimeoutError


def one(row):
    wave, uid, w, text, zero, extra, eliminate = row
    cap = 4 << 30
    resource.setrlimit(resource.RLIMIT_AS, (cap, cap))
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    t = parse(text, w)
    terms = {u for u in subterms(t) if u[0] not in ("n", "v")}
    words = inputs([t])+sorted(pretty(u) for u in terms)
    d = dict(wave=wave, id=uid, width=w, dictionary=fingerprint(w, words), atoms=len(words),
             arithmetic=int(any(u[0] in ("+", "-", "*", "neg", "**") for u in terms)))
    if not 1 <= len(words) <= (64 if extra or eliminate else 32):
        return d | dict(status="size"), None
    signal.signal(signal.SIGALRM, handle_timeout)
    try:
        signal.setitimer(signal.ITIMER_REAL, 10.15)
        a = refine(words, w, zero=zero, extra=extra, eliminate=eliminate, solver=eliminate)
    except (Limit, RecursionError, MemoryError):
        return d | dict(status="limit"), None
    except TimeoutError:
        return d | dict(status="timeout"), None
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
    d.update(seeds=a["seeds"], refinements=a["refinements"], calls=a["calls"],
             first=a["logsize"][0], last=a["logsize"][-1])
    if eliminate:
        d.update(solver=a["solver_calls"])
    if a["status"] == "UNKNOWN":
        return d | dict(status="unknown"), None
    c = a["certificate"]
    d.update(status="proved", minimum=len(c["points"]), binary=c["exponents"].count(0),
             checks=len(c["proofs"]), witness=fingerprint(c))
    if eliminate:
        d.update(mix=int("mix" in c),
                 gate=sum(x["format"] == "gate-elimination-1" for x in c["proofs"]),
                 parity=sum(x.get("parity", False) for x in c["proofs"]),
                 divided=sum(x["format"] == "divisible-column-1" for x in c["proofs"]))
    return d, dumps(dict(words=words, width=w, certificate=c))


def experiment(paths, target, jobs, zero, extra, eliminate, labels="ABC"):
    items = [(wave, r["id"], r["width"], r["left"], zero, extra, eliminate)
             for wave, path in zip(labels, paths, strict=True)
             for r in map(json.loads, path.read_text("utf8").splitlines()) if r["left_lshr"]]
    data = []
    messages = []
    with ProcessPoolExecutor(max_workers=jobs) as workers:
        for d, msg in workers.map(one, items):
            data.append(d)
            if msg:
                messages.append(msg)
            if len(data) % 100 == 0:
                print(len(data), Counter(r["status"] for r in data), flush=True)
    for i in range(0, len(messages), 30):
        batch = messages[i:i+30]
        cmd = ["node", str(ROOT/"tools"/"verify_minimum.mjs"), "--jsonl"]
        p = subprocess.run(cmd, input="\n".join(batch)+"\n", text=True,
                           capture_output=True, timeout=180, check=True)
        if p.stdout.splitlines() != ["VERIFIED"]*len(batch):
            raise ValueError("second minimum-set checker rejected evidence")
    with target.open("x", encoding="ascii", newline="") as out:
        keys = ["wave", "id", "width", "status", "dictionary", "atoms", "arithmetic", "seeds",
                "refinements", "calls", "first", "last", "minimum", "binary", "checks", "witness"]
        if eliminate:
            keys.extend(["solver", "mix", "gate", "parity", "divided"])
        writer = csv.DictWriter(out, fieldnames=keys, lineterminator="\n")
        writer.writeheader()
        writer.writerows(data)
    print(Counter((r["wave"], r["status"]) for r in data))
    unique = {r["dictionary"]: r for r in data if r["status"] == "proved"}
    print("Distinct", len(unique), "observations", len(data), "proved", len(messages))
    if not unique:
        return
    print("Binary rank too small", sum(r["minimum"] > r["binary"] for r in unique.values()))
    print("Refinements necessary", sum(r["refinements"] > 0 for r in unique.values()))
    for k in ("atoms", "arithmetic", "seeds", "refinements", "minimum", "binary", "checks"):
        col = [r[k] for r in unique.values()]
        print(k, min(col), median(col), max(col), sum(col))


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("files", nargs="+", type=Path)
    ap.add_argument("--labels", default="ABC")
    ap.add_argument("output", type=Path)
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--eliminate", action="store_true")
    ap.add_argument("--extra", action="store_true")
    ap.add_argument("--zero", action="store_true")
    args = ap.parse_args()
    experiment(args.files, args.output, args.jobs, args.zero, args.extra, args.eliminate, args.labels)
