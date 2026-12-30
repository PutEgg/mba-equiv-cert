"""Small independent finite-model check of the affine point certificates."""
from copy import deepcopy
from collections import Counter
from itertools import product
import json
from random import Random
import subprocess

from .run import ROOT, dumps
from shiftcert.terms import evaluate, parse, inputs
from shiftcert.sampling import refine
from tools.verify_minimum import verify


def require(b, msg):
    if not b:
        raise ValueError(msg)


def check_all(words, width, certificate):
    """Enumerate assignments and coefficients, without row reduction."""
    m = 1 << width
    trees = [parse(x, width) for x in words]
    names = inputs(trees)
    pts = {tuple(map(int, p)) for p in certificate["points"]}
    table = {}
    for v in product(range(m), repeat=len(names)):
        env = dict(zip(names, v, strict=True))
        table[v] = [1]+[evaluate(t, env, width) for t in trees]
    sample = [table[p] for p in pts]
    parity = set()
    n = 0
    for c in product(range(m), repeat=len(words)+1):
        n += 1
        def good(row):
            return sum(x*y for x, y in zip(row, c, strict=True)) % m == 0
        if all(map(good, sample)):
            require(all(map(good, table.values())), "missed relation")
            parity.add(tuple(v % 2 for v in c))
    # A diagonal nonzero pivot forces an even coefficient. A zero column is free.
    require(len(parity) == 2**(len(words)+1-len(pts)), "minimum cardinality mismatch")
    return len(table), n


def attacks(c):
    w = c["width"]
    for field in ("separators", "p", "q", "mix"):
        if field not in c:
            continue
        z = deepcopy(c)
        z[field][0] = ["0"]*len(z[field][0])
        yield z
    for field, value in [("width", w+1), ("width", True), ("words", ["0"]), ("exponents", [w]),
                         ("extra", 0), ("points", [[str(1 << w)]]), ("format", "")]:
        yield {**c, field: value}
    if len(c["points"]) > 1:
        yield {**c, "points": [c["points"][0]]*len(c["points"])}
    if c["proofs"]:
        yield {**c, "proofs": c["proofs"][:-1]}
        for bad in (dict(format="gate-elimination-1", parity=1),
                    dict(format="divisible-column-1", proof={})):
            yield {**c, "proofs": [bad, *c["proofs"][1:]]}


def audit(n=320):
    rng = Random(63957)
    stats = Counter()
    queue, expected = [], []

    def submit(words, w, c, ok):
        require(verify(words, w, c) == ok, "unexpected Python outcome")
        queue.append(dumps(dict(words=words, width=w, certificate=c)))
        expected.append("VERIFIED" if ok else "REJECTED")

    for i in range(n):
        w = 1+i%4
        def expr(depth):
            if not depth:
                return rng.choice(["x", "y", str(rng.randrange(1 << w)), "x"])
            op = rng.choice(["+", "-", "*", "&", "|", "^", "<<", ">>", "~", "neg", "**"])
            a = expr(depth-1)
            if op in ("~", "neg"):
                return "("+("~" if op == "~" else "-")+a+")"
            if op in ("<<", ">>", "**"):
                b = str(rng.randrange(min((1 << w) if op != "**" else 5, w+2)))
            else:
                b = expr(depth-1)
            return "("+a+op+b+")"

        words = [expr(2) for _ in range(min(4, 12//w-1))]
        if i%3 == 0:
            words[-1] = f"({words[0]}>>1)"
        if i%5 == 0:
            words[-1] = f"(2*{words[0]})"
        if i%7 == 0:
            words[0] = "(x*y)"
        a = refine(words, w, eliminate=True)
        require(a["status"] == "PROVED", "bounded experiment unknown")
        c = a["certificate"]
        values, coeffs = check_all(words, w, c)
        stats.update(instances=1, assignments=values, columns=coeffs, mix=int("mix" in c))
        stats.update(x["format"] for x in c["proofs"])
        submit(words, w, c, True)
        for z in attacks(c):
            submit(words, w, z, False)
            stats["corruptions"] += 1
    for i in range(0, len(queue), 250):
        p = subprocess.run(["node", str(ROOT/"tools/verify_minimum.mjs"), "--jsonl"],
                           text=True, input="\n".join(queue[i:i+250])+"\n",
                           timeout=90, check=True, capture_output=True)
        require(p.stdout.splitlines() == expected[i:i+250], "unexpected Node outcome")
    stats.update(per_consumer=len(queue))
    return dict(stats)


if __name__ == "__main__":
    print(json.dumps(audit(), sort_keys=True))
