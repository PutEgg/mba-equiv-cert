"""Post hoc hints for D. Primary observations and denominators stay fixed."""
from argparse import ArgumentParser
from collections import Counter
import csv
import json
from pathlib import Path
import subprocess
import sys

from .extract import fingerprint
from .run import ROOT, dumps, tasks
from .dictionaries import pretty
from shiftcert.terms import inputs, parse, subterms
from shiftcert.sampling import refine
from shiftcert.relations import affine
from shiftcert.substitution import proposal, by_number

# Indices in the preorder of distinct terms. The checker validates each match.
MATCHES = {"89cc61b600": (24, 7, True), "9b4150f586": (6, 20, False), "e3dec729d4": (4, 23, False)}
B = 1 << 32
POINTS = {"57114bceb5": (1, B-1, 0, 1, B, 0, 0, 0),
          "96321981e3": (1, B-1, 1, B-1, 1, B-1, 1, B)}
# One-based indices in the sorted source dictionary.
CUTS = {"cc3b62e7eb": 13, "e5dfde803f": 8}


def require(ok):
    if not ok:
        raise ValueError("unverified follow-up")


def replay(tool, messages):
    data = "".join(dumps(x)+"\n" for x in messages)
    for cmd in ([sys.executable, "-B", "-O", str(ROOT/"tools"/(tool+".py")), "--jsonl"],
                ["node", str(ROOT/"tools"/(tool+".mjs")), "--jsonl"]):
        out = subprocess.run(cmd, input=data, text=True, capture_output=True, timeout=180, check=True)
        require(out.stdout.splitlines() == ["VERIFIED"]*len(messages))


def follow(path, precision, full, output):
    unknown = {(r["id"], r["n"]) for r in map(json.loads, precision.read_text().splitlines())
               if r["status"] in (0, 2, 3, 4)}
    rows, equal, points, sets = [], [], [], []
    for uid, n, kind, w, a, b in tasks(path):
        if (uid, n) not in unknown:
            continue
        key = uid[:10]
        if n == -1:
            point = {"x"+str(i): str(x) for i, x in enumerate(POINTS[key])}
            msg = dict(left=a, right=b, width=w, assignment=point)
            rule = "point"
            points.append(msg)
        else:
            c = (by_number(a, b, w, *MATCHES[key]) if key in MATCHES else proposal(a, b, w))
            require(c)
            rule = c["rule"]
            msg = dict(left=a, right=b, width=w, certificate=c)
            equal.append(msg)
        rows.append(dict(id=uid, n=n, rule=rule, digest=fingerprint(msg)))
    require(unknown == {(r["id"], r["n"]) for r in rows})
    replay("verify_residual", equal)
    replay("verify_precision", points)
    cases = {d["id"]: d for d in map(json.loads, path.read_text().splitlines())}
    with full.open(encoding="ascii", newline="") as f:
        for r in csv.DictReader(f):
            if r["status"] == "proved":
                continue
            uid = r["id"]
            w = cases[uid]["width"]
            t = parse(cases[uid]["left"], w)
            words = inputs([t])+sorted(pretty(u) for u in subterms(t) if u[0] not in ("n", "v"))
            require(fingerprint(w, words) == r["dictionary"])
            atom = parse(words[CUTS[uid[:10]]-1], w)

            def advise(names, width, column):
                return proposal(affine(names, column), "0", width, atom)

            result = refine(words, w, eliminate=True, advisor=advise)
            require(result["status"] == "PROVED")
            cert = result["certificate"]
            msg = dict(words=words, width=w, certificate=cert)
            sets.append(msg)
            rows.append(dict(id=uid, n=-2, rule="minimum", digest=fingerprint(msg),
                             minimum=len(cert["points"]), binary=cert["exponents"].count(0)))
    replay("verify_minimum", sets)
    with output.open("x", encoding="ascii", newline="") as out:
        writer = csv.DictWriter(out, fieldnames=["id", "n", "rule", "digest", "minimum", "binary"],
                                lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)
    print(Counter(r["rule"] for r in rows))


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    for label in ("inputs", "precision", "full", "output"):
        p.add_argument(label, type=Path)
    opts = p.parse_args()
    follow(opts.inputs, opts.precision, opts.full, opts.output)
