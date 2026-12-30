"""Hint-driven follow-up rules for difficult word queries. No blind score uses these."""
from argparse import ArgumentParser
import json

from .terms import parse, inputs
from .precision import prove as first
from .factor import index_pair
from .extended import hint
from tools.verify_residual import verify


def render(t):
    if t[0] in ("v", "n"):
        return str(t[1])
    if t[0] in ("neg", "~"):
        return "("+("-" if t[0] == "neg" else "~")+render(t[1])+")"
    return "("+render(t[1])+t[0]+render(t[2])+")"


def proposal(left, right, width, u=None, v=None, flip=False):
    pair = parse(left, width), parse(right, width)
    head = dict(format="word-substitution-1", left=left, right=right, width=width)
    if u is None:
        h = hint(pair, width)
        if h and h["kind"].startswith("add"):
            c = head | dict(rule="range", n=h["n"], signed=h["kind"] == "add.nsw")
            if verify(left, right, width, c):
                return c
        for parity in (False, True):
            c = head | dict(rule="eliminate", parity=parity)
            if verify(left, right, width, c):
                return c
        return None
    var = "mba_local_word"
    if var in inputs(pair):
        return None
    inv = ("~", ("v", var)) if flip else ("v", var)
    if v is None:
        v = u

    def visit(t):
        if t == u:
            return ("v", var)
        if t == v:
            return inv
        if t[0] in ("v", "n"):
            return t
        return (t[0], *(visit(s) for s in t[1:]))

    match = None
    if u != v:
        d = first(render(v), render(("~", u) if flip else u), width)
        if d["status"] != "PROVED":
            return None
        match = d["certificate"]
    x, y = [render(visit(t)) for t in pair]
    d = first(x, y, width)
    if d["status"] != "PROVED":
        return None
    c = head | dict(rule="substitute", u=render(u), v=render(v), flip=flip, match=match, body=d["certificate"])
    return c if verify(left, right, width, c) else None


def by_number(left, right, width, a, b, flip):
    pair = parse(left, width), parse(right, width)
    terms = {i: t for t, i in index_pair(pair).items()}
    return proposal(left, right, width, terms[a], terms[b], flip)


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--left", required=True)
    ap.add_argument("--right", required=True)
    ap.add_argument("--width", type=int, required=True)
    ap.add_argument("--u", help="first compound expression to share")
    ap.add_argument("--v", help="second compound expression")
    ap.add_argument("--flip", action="store_true", help="second expression equals complement")
    a = ap.parse_args()
    args = [parse(t, a.width) if t else None for t in (a.u, a.v)]
    proof = proposal(a.left, a.right, a.width, *args, flip=a.flip)
    if proof is not None:
        print(json.dumps(dict(left=a.left, right=a.right, width=a.width, certificate=proof)))
    else:
        raise SystemExit("no supplemental proof with this hint")
