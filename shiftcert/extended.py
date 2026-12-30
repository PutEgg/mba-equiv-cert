"""Follow-up portfolio. Retain the original search order and fallback semantics."""
import argparse
import json
from pathlib import Path
import sys

from .factor import index_pair
from .prove import prove as original
from .terms import parse, Limit
from .window import build


def hint(pair, w):
    """Locate operands of a possible overflow guard. The consumer checks the shape."""
    t, zero = pair
    if zero != ("n", 0):
        return None
    try:
        if t[0] == ">>" and t[1][0] == "*":
            a, b = t[1][1:]
            n, kind = t[2][1], "mul.nuw"
        elif t[0] == "^" and t[1][0] == "*":
            u, v = t[1][1:]
            if u[0] != "-" or v[0] != "-" or u[2][0] != "n":
                return None
            a, b = u[1][1], v[1][1]
            n, kind = u[2][1].bit_length(), "mul.nsw"
        elif t[0] == "&" and t[1][0] == ">>" and t[2] == ("n", 1):
            n = t[1][2][1]+1
            core = t[1][1]
            if core[0] == "|":
                a, b = core[1][1:]
                kind = "add.nuw"
            elif core[0] == "&":
                a, b = core[1][1], core[2][1]
                kind = "add.nsw"
            else:
                return None
        else:
            return None
        ids = index_pair(pair)
        if 1 <= n <= w:
            return dict(rule="bound", n=n, a=ids[a], b=ids[b], kind=kind)
    except (IndexError, KeyError, TypeError, ValueError):
        return None
    return None


def prove(left, right, width, *, fallback_only=False):
    from tools.verify_words import verify
    base = ({"status": "UNKNOWN", "limits": []} if fallback_only else
            original(left, right, width))
    if base["status"] != "UNKNOWN":
        return base
    pair = parse(left, width), parse(right, width)
    header = dict(format="word-window-1", left=left, right=right, width=width)
    h = hint(pair, width)
    if h and verify(left, right, width, header | h):
        return {"status": "PROVED", "certificate": header | h}
    try:
        p = build(pair, width)
        if p:
            if not verify(left, right, width, header | p):
                raise ValueError("rejected bit window")
            return {"status": "PROVED", "certificate": header | p}
    except (Limit, RecursionError) as exc:
        base["limits"].append(str(exc))
    return base


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--left", required=True)
    ap.add_argument("--right", required=True)
    ap.add_argument("--width", type=int, required=True)
    ap.add_argument("--cert", type=Path, help="Write a proved certificate to a new path")
    args = ap.parse_args()
    try:
        answer = prove(args.left, args.right, args.width)
        if args.cert and answer["status"] == "PROVED":
            with args.cert.open("x", encoding="ascii") as out:
                json.dump(answer.pop("certificate"), out, separators=(",", ":"))
                out.write("\n")
            answer["certificate_file"] = str(args.cert)
        print(json.dumps(answer, separators=(",", ":")))
    except (ValueError, OSError, RecursionError) as exc:
        print(str(exc), file=sys.stderr)
        return 2
    return 0


if __name__ == "__main__":
    sys.exit(main())
