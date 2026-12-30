"""Recreate the exclusion registry from the published numerical ledgers."""
from collections import Counter
import csv
import gzip
from hashlib import sha256
import json
from .fetch import HERE


def entries():
    def rows(f):
        with (HERE/f).open(encoding="ascii") as fp:
            return list(csv.DictReader(fp))

    old = set()
    for name in ("prior-E","prior-F","prior-G","prior-H","prior-I"):
        old.update(("legacy",r["pair"]) for r in rows(name+".csv") if r["stratum"]=="sign")
    for wave in "EFGH":
        with gzip.open(HERE/("holdout-"+wave)/"sign/ledger.jsonl.gz","rt") as fp:
            old.update(("legacy",r["pair"]) for r in map(json.loads,fp))
    for folder in ("paths","holdout-G/paths","holdout-H/paths","holdout-H/inline","holdout-I/paths","holdout-I"):
        old.update(("paths",r["pair"]) for r in rows(folder+"/ledger.csv"))
    return sorted(old)


def content():
    data = entries()
    print(Counter(k for k,_ in data))
    return ("stratum,pair\n"+"".join(k+","+digest+"\n" for k,digest in data)).encode("ascii")


if __name__=="__main__":
    b = content()
    if b!=(HERE/"prior-J.csv").read_bytes():
        raise ValueError("different registry")
    print(sha256(b).hexdigest())
