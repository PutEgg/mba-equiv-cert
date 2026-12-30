"""Post-hoc wider check for possible reuse, including unselected C and headers."""
from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from hashlib import sha256
from pathlib import Path
import re

from .publish import check_sha, digest, index, require, write
from .reuse import rows

KEYS = "ABCDEFGH"


def scan(job):
    wave, base, name, symbols = job
    data = (base/name).read_bytes()
    # Filter cheaply before looking at token boundaries.
    present = set()
    for word in symbols:
        if word in data and re.search(rb"\b"+re.escape(word)+rb"\b", data):
            present.add(word)
    return wave, name, sha256(data).hexdigest(), len(data), present


def run(args):
    src = args.study/"holdout-I"
    entries = [(r["id"], tag, r["function"].encode("ascii"))
               for tag, root in (("compiler",src/"paths"), ("control",src))
               for r in rows(root,"ledger.csv") if r["decision"] == "keep"]
    matches = {s: Counter() for _, _, s in entries}
    sets = []
    for w in KEYS:
        base = args.root/("sources"+w)
        for file in sorted(base.rglob("*"), key=lambda p: p.as_posix()):
            if file.suffix.lower() in (".c",".h",".inl",".inc") and file.is_file():
                sets.append((w, base, file.relative_to(base).as_posix(), set(matches)))
    counts = Counter()
    totals = Counter()
    hashes = {w: sha256() for w in KEYS}
    with ProcessPoolExecutor(args.jobs) as pool:
        for wave, name, checksum, size, found in pool.map(scan, sets, chunksize=32):
            hashes[wave].update((checksum+"  "+name+"\n").encode())
            counts[wave] += 1
            totals[wave] += size
            for word in found:
                matches[word][wave] += 1
    require(set(counts) == set(KEYS), "missing source tree")
    detail = [dict(group=tag, id=uid, **{k: matches[s][k] for k in KEYS}) for uid,tag,s in entries]
    for r in detail:
        check_sha(r["id"])
    out = args.output
    out.mkdir(parents=True,exist_ok=False)
    write(out, "files", ["wave", "count", "bytes", "index"],
          [dict(wave=w, count=counts[w], bytes=totals[w], index=hashes[w].hexdigest()) for w in KEYS])
    write(out, "identifiers", ["group", "id", *KEYS], detail)
    index(out)
    print(sum(counts.values()), Counter((r["group"], any(r[k] for k in KEYS)) for r in detail))
    print("history index",digest(out/"SHA256SUMS"))


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    for k in ("root","study","output"):
        ap.add_argument(k, type=Path)
    ap.add_argument("--jobs", type=int, default=4)
    run(ap.parse_args())
