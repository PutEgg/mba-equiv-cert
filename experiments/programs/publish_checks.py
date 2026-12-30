"""Publish matched replay controls. No IR, source text, points, logs or proof bodies."""
from argparse import ArgumentParser
import csv
from pathlib import Path

from .publish import check_sha, digest, index, require, write
from .publish_f import DIAGRAM, KERNEL, table
from .roundtrip import FIELDS, KINDS
from .suite_spec import FIELDS as REFERENCE

LIFT = "id original payload proof status native equations lean"
PAIRED = "id original method status bound final payload size python_us node_us"


def export_tv(folder, out, *, waves="ABCDEFGHI", allow_timeout=False):
    with (folder/"roundtrip.csv").open(encoding="ascii") as f:
        tab = csv.DictReader(f)
        require(tab.fieldnames == FIELDS, "IR check columns")
        data = list(tab)
    for r in data:
        uid, side, k = r["id"], r["side"], r["kind"]
        check_sha(uid, *(r[key] for key in ("module", "query", "src", "tgt")))
        require(r["wave"] in list(waves) and k in KINDS and side in ("left", "right"), "IR cohort")
        require(r["us"].isdigit() and r["status"] in (("proved", "different", "unknown")
                if allow_timeout else ("proved", "different")), "inconclusive IR control")
        prefix = uid+"-"+side+"-"
        src, tgt = {"forward": ("body", "plain"), "reverse": ("plain", "body"),
                    "erase": ("erase", "body")}.get(k, ("body", k))
        for key, label in (("src", src), ("tgt", tgt)):
            require(digest(folder/(prefix+label+".ll")) == r[key], "different module")
        log = (folder/"logs"/(prefix+k+".txt")).read_text("utf8")
        if r["status"] == "unknown":
            require(allow_timeout and k in ("forward","reverse") and "ERROR: Timeout" in log
                    and log.count("ERROR:")==1, "unexpected missing check")
            reason = "timeout"
        elif r["status"] == "different":
            reason = "value" if k == "output" else "domain"
            text = "Value mismatch" if reason == "value" else "Source is more defined than target"
            require("ERROR: "+text in log and log.count("ERROR:") == 1, "unexpected diagnostic")
        else:
            reason = "ok"
            require("Transformation seems to be correct!" in log and "ERROR:" not in log, "bad proof")
        r["diagnosis"] = reason
    write(out, "roundtrip", FIELDS+["diagnosis"], data)


def export_spec(folder, out):
    with (folder/"spec.csv").open(encoding="ascii") as f:
        tab = csv.DictReader(f)
        require(tab.fieldnames == REFERENCE, "reference columns")
        data = list(tab)
    for r in data:
        uid, side, kind, direction = (r[k] for k in REFERENCE[:4])
        check_sha(uid, r["src"], r["tgt"])
        require(side in ("left", "right") and kind in ("spec", "totalize")
                and direction in ("forward", "reverse"), "specification")
        require(r["us"].isdigit() and r["status"] in ("proved", "different"), "unresolved specification")
        spec = folder/(uid+"-"+kind+".ll")
        require(digest(spec) == r["tgt" if direction == "forward" else "src"], "spec hash")
        log = (folder/"logs"/("-".join((uid, side, kind, direction))+".txt")).read_text("utf8")
        different = r["status"] == "different"
        if different:
            require("ERROR: Source is more defined than target" in log, "wrong diagnosis")
        r["corner"] = int(different and "i64 noundef %x = #x8000000000000000 " in log
                          and "i32 noundef %s = #x00000000 " in log)
    write(out, "spec", REFERENCE+["corner"], data)


def export(args):
    out = args.output
    out.mkdir(parents=True, exist_ok=False)
    export_tv(args.roundtrip, out)
    export_spec(args.spec, out)
    table(out, "path-kernel", KERNEL, args.paths/"proofs.csv")
    for label, d in zip("FGH", args.followups, strict=True):
        group = out/label
        group.mkdir()
        if label != "F":
            table(group, "diagram", DIAGRAM, d/"diagram1/diagram.csv")
        table(group, "paired", PAIRED, d/"paired/paired.csv")
        table(group, "kernel", KERNEL, d/"scalar-final/proofs.csv")
        table(group, "lift", LIFT, d/"lift1/lift.csv")
    index(out)
    print(digest(out/"SHA256SUMS"))


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("roundtrip", type=Path)
    ap.add_argument("spec", type=Path)
    ap.add_argument("paths", type=Path)
    ap.add_argument("followups", type=Path, nargs=3, help="post-F, post-G and post-H directories")
    ap.add_argument("output", type=Path)
    export(ap.parse_args())
