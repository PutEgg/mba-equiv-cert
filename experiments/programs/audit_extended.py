"""Exhaustive assignments per small query, including adversarial reuse and flag claims."""
from collections import Counter
from itertools import product
import json
from pathlib import Path
import random
import subprocess
import sys

from .audit import queries
from .run import ROOT, dumps
from src.parser import parse_pair
from src.eval_ref import eval_dag_scalar
from shiftcert.extended import prove, hint
from shiftcert.terms import parse
from tools.verify_words import verify


def claims(n, kind):
    """Return guard claims at twice the operand width, with full input masks."""
    sign = 1 << (n-1)
    mask = (1 << n)-1
    def options(x):
        z = f"({x}&{mask})"
        return (z, f"({z}>>{n//2+1})", f"({z}&{(1 << (n//2))-1})", str(mask),
                str(sign-1), "0", f"((({z}>>{n//2})-{1 << ((n-1)//2)})&{mask})")

    def sx(x):
        return f"(({x}^{sign})-{sign})"

    for a, b in product(options("x"), options("y")):
        if kind.startswith("mul"):
            out = f"(({a}*{b})&{mask})"
            test = (f"(({sx(a)}*{sx(b)})^{sx(out)})" if kind.endswith("nsw")
                    else f"(({a}*{b})>>{n})")
        else:
            out = f"(({a}+{b})&{mask})"
            bad = (f"(({a}^{out})&({b}^{out}))" if kind.endswith("nsw")
                   else f"(({a}&{b})|(({a}|{b})&(~{out})))")
            test = f"(({bad}>>{n-1})&1)"
        yield test


def check():
    counts = Counter()
    lines, expected = [], []
    def add(proof, want):
        args = {k: proof[k] for k in ("left", "right", "width")}
        lines.append(dumps(dict(**args, certificate=proof)))
        expected.append("VERIFIED" if want else "REJECTED")
        if verify(**args, certificate=proof) != want:
            raise ValueError((proof, want))

    rng = random.Random(873446)
    for w in range(1, 6):
        for x, y in queries(w, rng, 32):
            a, b, names = parse_pair(x, y)
            truth = True
            for p in product(range(1 << w), repeat=len(names)):
                truth &= eval_dag_scalar(a, p, w) == eval_dag_scalar(b, p, w)
                counts["window_assignments"] += 1
            counts["window_true" if truth else "window_false"] += 1
            ans = prove(x, y, w, fallback_only=True)
            if ans["status"] == "PROVED":
                if not truth:
                    raise ValueError((x, y, w))
                proof = ans["certificate"]
                add(proof, True)
                counts["window_proofs"] += 1
                if proof["links"]:
                    u, v = proof["links"][0]
                    for bad in [[[u, u]], [[u, v], [u, v]], [[u, v], [v, u]], [[u, -1]]]:
                        add(proof | {"links": bad}, False)
                        counts["bad_links"] += 1
            elif ans["status"] != "UNKNOWN":
                raise ValueError("the isolated rule cannot refute")

    # Add one wrong carry deliberately. The old bit labels are still in range.
    x, y = "(x+y)>>1", "(y+x)>>1"
    p = prove(x, y, 8, fallback_only=True)["certificate"]
    for s in ("(y-x)>>1", "(y*x)>>1", "(y+x)>>2"):
        add(p | dict(right=s), False)
        counts["bad_links"] += 1

    for n in range(1, 6):
        w = 2*n
        for kind in ("mul.nsw", "mul.nuw", "add.nuw", "add.nsw"):
            for x in claims(n, kind):
                y = "0"
                guess = hint((parse(x, w), parse(y, w)), w)
                if not guess or guess["kind"] != kind or guess["n"] != n:
                    raise ValueError((x, guess))
                d = dict(format="word-window-1", left=x, right=y, width=w, **guess)
                a, _, names = parse_pair(x, y)
                truth = True
                # Every occurrence is masked to the low n bits on entry.
                for v in product(range(1 << n), repeat=len(names)):
                    truth &= eval_dag_scalar(a, v, w) == 0
                    counts["guard_assignments"] += 1
                counts["guard_true" if truth else "guard_false"] += 1
                valid = verify(x, y, w, d)
                if not truth and valid:
                    raise ValueError((w, kind, x))
                add(d, valid)
                counts["guard_proofs"] += int(valid)
                if valid:
                    add(d | {"right": "1"}, False)
                    add(d | {"a": 0}, False)
                    counts["bad_guards"] += 2
    payload = "\n".join(lines)+"\n"
    for cmd in ([sys.executable, "-B", "-O", str(ROOT/"tools/verify_words.py")],
                ["node", str(ROOT/"tools/verify_words.mjs")]):
        r = subprocess.run([*cmd, "--jsonl"], input=payload, text=True, capture_output=True, check=True)
        for i, (a, b) in enumerate(zip(expected, r.stdout.splitlines(), strict=True)):
            if a != b:
                raise ValueError((cmd[0], i, a, b, lines[i]))
    counts["per_consumer"] = len(lines)
    print(json.dumps(counts, sort_keys=True))


if __name__ == "__main__":
    check()
