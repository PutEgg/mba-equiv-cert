"""Cross-check two proof rules against exhaustive word evaluations, including failures."""
from collections import Counter
from itertools import product
import json
from pathlib import Path
import random
import subprocess
import sys

from src.parser import parse_pair
from src.eval_ref import eval_dag_scalar
from shiftcert.terms import parse
from shiftcert.precision import precision, active
from tools.verify_precision import verify
from .audit import queries
from .run import ROOT, dumps


def extra(w):
    for k in range(w):
        for n in range(1, w-k+1):
            keep = (1 << n)-1
            maximum = (1 << w)-1
            # Pulling out high summands is exact after the output projection.
            for p in ("x*y", "(x^y)+3", "(x&3)*7", "(x|y)+(x*y)"):
                x = f"((({p})+(y<<{k}))>>{k})&{keep}"
                y = f"((({p})>>{k})+y)&{keep}"
                yield x, y
                yield x, y.replace("+y)", "+y+1)")
            # Carries cannot be discarded when the bound is attained.
            yield f"((x+y)>>{k})&{keep}", f"((x>>{k})+(y>>{k}))&{keep}"
            yield f"(((x+{maximum})&{keep})+1)&{keep}", f"x&{keep}"
            # Lifting negative coefficients needs an actual nonnegativity test.
            yield f"({keep}-(x&{keep}))&{keep}", f"{keep}-(x&{keep})"
            yield f"({keep-1}-(x&{keep}))&{keep}", f"{keep-1}-(x&{keep})"


def main():
    counts = Counter()
    messages, expected = [], []
    def record(c, ok):
        q = {k: c[k] for k in ("left", "right", "width")}
        messages.append(dumps(dict(**q, certificate=c)))
        expected.append("VERIFIED" if ok else "REJECTED")
    rng = random.Random(873446)
    for w in range(1, 6):
        for x, y in [*queries(w, rng, 32), *extra(w)]:
            a, b, names = parse_pair(x, y)
            truth = True
            for values in product(range(1 << w), repeat=len(names)):
                truth &= eval_dag_scalar(a, values, w) == eval_dag_scalar(b, values, w)
                counts["assignments"] += 1
            counts["true" if truth else "false"] += 1
            pair = parse(x, w), parse(y, w)
            h = dict(format="word-precision-1", left=x, right=y, width=w)
            p = h | dict(rule="projection", precision=max(1, *(precision(t, w) for t in pair)))
            ok = verify(x, y, w, p)
            if ok and not truth:
                raise ValueError(("false projection", x, y, w))
            counts["projection"] += int(ok)
            record(p, ok)
            required = active(pair, w)
            domain = h | dict(rule="domain", active={k: str(v) for k, v in required.items()})
            if verify(x, y, w, domain) != truth:
                raise ValueError(("finite domain", x, y, w))
            counts["domain"] += int(truth)
            record(domain, truth)
            if truth and any(required.values()):
                key = next(k for k, v in required.items() if v)
                bad = domain | dict(active=domain["active"] | {key: "0"})
                record(bad, False)
                counts["incomplete_masks"] += 1
            if truth and w > 1 and p["precision"] > 1:
                record(p | dict(precision=1), False)
                counts["narrowed"] += 1
    payload = "\n".join(messages)+"\n"
    for cmd in ([sys.executable, "-B", "-O", str(ROOT/"tools/verify_precision.py")],
                ["node", str(ROOT/"tools/verify_precision.mjs")]):
        child = subprocess.run([*cmd, "--jsonl"], input=payload, text=True, capture_output=True,
                               timeout=300, check=True)
        for i, (a, b) in enumerate(zip(expected, child.stdout.splitlines(), strict=True)):
            if a != b:
                raise ValueError((cmd[0], i, a, b, messages[i]))
    counts["per_consumer"] = len(messages)
    print(json.dumps(counts, sort_keys=True))


if __name__ == "__main__":
    main()
