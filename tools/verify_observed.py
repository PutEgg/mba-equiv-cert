#!/usr/bin/env python3
"""Transfer with an explicit choice of observed intermediate values."""
import json
import sys

if __package__:
    from .verify_transfer import audit, require
else:
    from verify_transfer import audit, require


def check(q):
    require(type(q) is dict and set(q)=={"left","right","columns","proof"})
    require(type(q["columns"]) is list)
    return audit(q["left"],q["right"],q["proof"],q["columns"])


if __name__=="__main__":
    sys.setrecursionlimit(10000)
    for line in sys.stdin:
        try:
            print(json.dumps(check(json.loads(line)),sort_keys=True),flush=True)
        except Exception:
            print("REJECTED",flush=True)
