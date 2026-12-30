"""I. Export just coordinates, selection counts, hashes and outcomes."""
from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import json
from pathlib import Path

from .bodies import FIELDS
from .extract import fingerprint
from .fetch import HERE
from .guarded import FIELDS as MASKED
from .publish import check_sha, digest, index, read, integers, safe_name, require, write
from .publish_bounds import EXPOSURE
from .publish_checks import export_tv
from .publish_e import census, numeric
from .publish_f import COMPARE, REFINE, table
from .publish_g import INC, OBS
from .publish_paths import BRIDGE, emit
from .reuse import rows, scan


def screen(args, out):
    entries = []
    for group, d in (("compiler", out/"paths"), ("control", out)):
        for r in rows(d, "ledger.csv"):
            if r["decision"] == "keep":
                entries.append((r["id"], group, r["function"].encode("ascii")))
    matches = {s: Counter() for _, _, s in entries}
    files = []
    for directory in ("paths", "holdout-G/paths", "holdout-H/paths"):
        files.extend(rows(args.study/directory, "units.csv"))
    require(len(files) == 5854, "earlier file list")
    names = set(matches)
    with ProcessPoolExecutor(4) as pool:
        for origin, hits in pool.map(scan, ((args.root, r, names) for r in files), chunksize=8):
            for s in hits:
                matches[s][origin[0]] += 1
    keys = "ABCDEFGH"
    data = [dict(id=uid, group=g, **{k: matches[s][k] for k in keys}) for uid, g, s in entries]
    write(out, "identifiers", ["id", "group", *keys], data)
    print(Counter((r["group"], any(r[k] for k in keys)) for r in data))


def publish(args):
    out, root, post = args.output, args.root, args.post
    out.mkdir(parents=True, exist_ok=False)
    d, b = root/"pathsI", root/"I"
    m = b/"minima"
    emit(out/"paths", d, d/"bridge")
    table(out, "low", BRIDGE, d/"low/bridge.csv")
    census(b, root/"sourcesI", out, HERE/"sources-I.json")
    data = read(b/"ledger.jsonl")
    for row in data:
        require(set(row) == set(FIELDS), "control ledger")
        for key, val in row.items():
            if key in ("id","pair","graph","module_digest","src","tgt"):
                check_sha(val)
            elif key in ("project", "unit", "file", "function", "stage", "decision"):
                safe_name(val)
            elif key == "site":
                integers(val+1)
            else:
                integers(val)
    write(out, "ledger", FIELDS, data)
    chosen = [r for r in data if r["decision"] == "keep"]
    for r, t in zip(chosen, read(b/"inputs.jsonl"), strict=True):
        require(all(r[k] == t[k] for k in FIELDS if k != "function") and t["function"] == "roundtrip"
                and t["pair"] == fingerprint(t["left"], t["right"]), "control rebind")
        for tag, key in (("src", "src"), ("direct", "tgt")):
            require(digest(b/"modules"/(r["id"]+"-"+tag+".ll")) == r[key], "isolated IR")
    require([r["id"] for r in chosen if r["eligible_trace"]] ==
            [r["id"] for r in read(m/"sign/inputs.jsonl")], "control subset")
    numeric(out, "alive", "id src tgt status us", read(b/"alive.jsonl"))
    table(out, "defined", COMPARE, b/"defined/defined.csv")
    table(out, "trace", REFINE, m/"refinement/refine.csv")
    table(out, "observation", OBS, m/"observation/observation.csv")
    table(out, "word", INC, m/"word/incremental.csv")
    table(out, "bounds", EXPOSURE, m/"bounds/exposure.csv")
    for group, src in (("compiler",d),("control",b)):
        place = out/group
        place.mkdir()
        export_tv(src/"regenerated", place)
    screen(args, out)
    follow = out/"followup"
    follow.mkdir()
    table(follow, "long", COMPARE, post/"long/defined.csv")
    table(follow, "masked", MASKED, post/"mask1/masked.csv")
    summary = dict(candidates=len(data), kept=len(chosen), paths=digest(out/"paths/SHA256SUMS"),
                   goals=digest(b/"inputs.jsonl"), subset=digest(m/"sign/inputs.jsonl"))
    (out/"summary.json").write_bytes((json.dumps(summary, sort_keys=True, indent=2)+"\n").encode())
    index(out)
    print("I index", digest(out/"SHA256SUMS"))


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    for k in ("root", "study", "post", "output"):
        ap.add_argument(k, type=Path)
    publish(ap.parse_args())
