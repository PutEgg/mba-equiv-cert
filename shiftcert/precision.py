"""Post-B search. Try a width and, separately, a finite set of active bits."""
import argparse
import json
from pathlib import Path
import sys
from .terms import inputs, parse
from .extended import prove as previous


def active(pair, w):
    needed = {s: 0 for s in inputs(pair)}
    mask = (1 << w)-1
    todo = [(t, mask) for t in pair]
    visited = {}
    while todo:
        t, demand = todo.pop()
        delta = demand & ~visited.get(t, 0)
        if not delta:
            continue
        visited[t] = visited.get(t, 0) | demand
        op = t[0]
        if op == "n":
            continue
        if op == "v":
            needed[t[1]] |= delta
        elif op in ("<<", ">>"):
            k = t[2][1]
            if k < w:
                todo.append((t[1], (delta << k) & mask if op == ">>" else delta >> k))
        elif op in ("&", "|"):
            for i in (1, 2):
                other = t[3-i]
                part = delta
                if other[0] == "n":
                    part &= other[1] if op == "&" else ~other[1]
                todo.append((t[i], part))
        elif op == "**" and not t[2][1]:
            continue
        else:
            lower = delta if op in ("~", "^") else (1 << delta.bit_length())-1
            todo.extend((x, lower) for x in t[1:])
    return needed


def precision(t, w):
    cap = (1 << w)-1
    if t[0] == "n":
        return (t[1] & cap).bit_length()
    if t[0] == "&":
        return min((a[1] & cap).bit_length() if a[0] == "n" else w for a in t[1:])
    return w


def prove(left, right, width, *, fallback_only=False):
    from tools.verify_precision import verify
    answer = (dict(status="UNKNOWN", limits=[]) if fallback_only else
              previous(left, right, width))
    if answer["status"] != "UNKNOWN":
        return answer
    p = parse(left, width), parse(right, width)
    bits = max(1, *(precision(t, width) for t in p))
    h = dict(format="word-precision-1", width=width, left=left, right=right)
    d = h | dict(rule="projection", precision=bits)
    if verify(left, right, width, d):
        return {"status": "PROVED", "certificate": d}
    use = active(p, width)
    if sum(v.bit_count() for v in use.values()) <= 16:
        d = h | dict(rule="domain", active={k: str(x) for k, x in use.items()})
        if verify(left, right, width, d):
            return {"status": "PROVED", "certificate": d}
    return answer


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--left", required=True)
    ap.add_argument("--right", required=True)
    ap.add_argument("--width", type=int, required=True)
    ap.add_argument("--cert", type=Path)
    args = ap.parse_args()
    try:
        out = prove(args.left, args.right, args.width)
        if args.cert and out["status"] == "PROVED":
            with args.cert.open("x", encoding="ascii") as fp:
                json.dump(out.pop("certificate"), fp, separators=(",", ":"))
                fp.write("\n")
            out["certificate_file"] = str(args.cert)
        print(json.dumps(out, separators=(",", ":")))
    except (ValueError, RecursionError, OSError) as exc:
        print(str(exc), file=sys.stderr)
        return 2
    return 0


if __name__ == "__main__":
    sys.exit(main())
