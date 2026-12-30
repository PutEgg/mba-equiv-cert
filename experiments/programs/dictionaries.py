"""Exploratory source dictionaries from the three primary program holdouts."""
from argparse import ArgumentParser
from collections import Counter
import csv
import json
from pathlib import Path
from statistics import median
import subprocess

from .extract import fingerprint
from .run import ROOT, dumps
from shiftcert.terms import Limit, parse, inputs, subterms, evaluate
from shiftcert.minimum import obtain, validate
from shiftcert.sampling import package

LOGIC = {"n", "v", "<<", ">>", "&", "^", "|", "~"}


def pretty(t):
    if t[0] in ("n", "v"):
        return str(t[1])
    if t[0] == "neg":
        return "(-"+pretty(t[1])+")"
    if t[0] == "~":
        return "(~"+pretty(t[1])+")"
    return "("+pretty(t[1])+t[0]+pretty(t[2])+")"


def dictionary(text, w):
    raw = parse(text, w)
    eligible = {t for t in subterms(raw)
                if t[0] not in ("n", "v") and all(s[0] in LOGIC for s in subterms(t))
                and inputs([t])}
    if not any(t[0] == ">>" for t in eligible):
        return []
    return inputs(eligible)+sorted(pretty(t) for t in eligible)


def rank_mod_two(rows):
    pivots = {}
    for row in rows:
        v = sum((x & 1) << i for i, x in enumerate(row))
        while v and v.bit_length() in pivots:
            v ^= pivots[v.bit_length()]
        if v:
            pivots[v.bit_length()] = v
    return len(pivots)


def measure(wave, path, messages):
    for r in map(json.loads, path.read_text().splitlines()):
        if not r["left_lshr"]:
            continue
        w = r["width"]
        d = dict(wave=wave, id=r["id"], width=w)
        if r["kind"] != "slice":
            yield d | dict(status="whole")
            continue
        if r["source_ashr"]:
            yield d | dict(status="arithmetic_shift")
            continue
        words = dictionary(r["left"], w)
        if not words:
            yield d | dict(status="no_dictionary")
            continue
        d.update(dictionary=fingerprint(w, words), atoms=len(words))
        if len(words) > 32:
            yield d | dict(status="size")
            continue
        d["negative"] = 0
        try:
            try:
                solution = obtain(words, w)
            except Limit:
                # Diagnostic run after a term explosion. Preserve the original miss.
                d["negative"] = 1
                solution = obtain(words, w, negative=True)
            points = solution["points"]
            checks = validate(words, w, points, solution["separators"])
        except (Limit, RecursionError, ValueError):
            yield d | dict(status="unknown")
            continue
        rows = []
        for point in points:
            env = dict(zip(solution["inputs"], point, strict=True))
            rows.append([1]+[evaluate(parse(x, w), env, w) for x in words])
        rank = rank_mod_two(rows)
        if rank != solution["valuations"].count(0):
            raise ValueError("binary rank mismatch")
        cert = package(solution, checks)
        messages.append(dumps(dict(words=words, width=w, certificate=cert)))
        yield d | dict(status="proved", candidates=solution["candidates"], minimum=len(points),
                       binary=rank, checks=len(checks), witness=fingerprint(cert))


def experiment(paths, target):
    messages = []
    data = [r for label, path in zip("ABC", paths, strict=True) for r in measure(label, path, messages)]
    for i in range(0, len(messages), 150):
        lines = messages[i:i+150]
        p = subprocess.run(["node", str(ROOT/"tools/verify_minimum.mjs"), "--jsonl"],
                           text=True, input="\n".join(lines)+"\n", capture_output=True,
                           timeout=120, check=True)
        if p.stdout.splitlines() != ["VERIFIED"]*len(lines):
            raise ValueError("rejected minimum-set evidence")
    with target.open("x", encoding="ascii", newline="") as out:
        writer = csv.DictWriter(out, fieldnames=["wave", "id", "width", "status", "dictionary",
                                "atoms", "negative", "candidates", "minimum", "binary", "checks", "witness"],
                                lineterminator="\n")
        writer.writeheader()
        writer.writerows(data)
    print(Counter((r["wave"], r["status"]) for r in data))
    unique = {r["dictionary"]: r for r in data if r["status"] == "proved"}
    print("Distinct dictionaries", len(unique), "certificates", len(messages),
          "annihilators including repeats", sum(r.get("checks", 0) for r in data))
    print("Binary rank too small", sum(r["minimum"] > r["binary"] for r in unique.values()))
    for k in ("atoms", "candidates", "minimum", "binary", "checks"):
        col = [r[k] for r in unique.values()]
        print(k, min(col), median(col), max(col), sum(col))


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("files", nargs=3, type=Path)
    ap.add_argument("output", type=Path)
    args = ap.parse_args()
    experiment(args.files, args.output)
