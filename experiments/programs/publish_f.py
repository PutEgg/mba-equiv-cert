"""Export F and separate follow-up checks. No modules, terms or points."""
from argparse import ArgumentParser
import csv
import json
from pathlib import Path
import re

from .fetch import HERE
from .field import EXTRA_F
from .publish import read, write, outcomes, lean, digest, check_sha, require, index
from .publish_e import census, ledger, numeric


REFINE = ("group id status added calls k rank log_card sites varying logical first inconclusive "
          "equations payload lean native us replay_us")
DIAGRAM = ("group id method w d bound split site live peak_nodes layer suffix local k rank log_card "
           "status payload size us python_us node_us")
COMPARE = "group id claim status lean native us replay_us"
CLASSIFY = "group id count direct assisted"
KERNEL = "group id flags kernel cases payload original statement proof axioms"


def table(dst, name, fields, path, groups=None):
    columns = fields.split()
    data = []
    with path.open(encoding="ascii", newline="") as fp:
        reader = csv.DictReader(fp)
        require(reader.fieldnames == columns, "wrong columns in "+path.name)
        for r in reader:
            if groups and r["group"] not in groups:
                continue
            for k, v in r.items():
                if k in ("id", "original", "statement", "src", "tgt") or (name == "masked" and k in ("pair", "order")):
                    check_sha(v)
                elif k in ("payload", "lean", "hash") or k == "proof":
                    if v:
                        check_sha(v)
                    else:
                        require(k != "proof" or name == "observation", "missing proof digest")
                elif k in ("group", "count", "direct", "assisted", "status", "method", "claim", "verified_by"):
                    require(re.fullmatch("[a-zA-Z0-9_-]+", v), k)
                elif k == "axioms":
                    require(set(v.split()) <= {"Classical.choice", "propext", "Quot.sound"}, "axiom")
                else:
                    require(re.fullmatch("-?[0-9]+", v), k)
            data.append(r)
    write(dst, name, columns, data)


def primary(root, sources, out):
    census(root, sources, out, HERE/"sources-F.json")
    summary = {}
    for name in ("literal", "runtime", "sign"):
        src, dst = root/name, out/name
        summary[name] = ledger(name, src, dst, extra=EXTRA_F, controls=name == "sign")
        if name != "literal":
            numeric(dst, "full", "id status reason us nodes order split proof python js",
                    read(src/"full/status.jsonl"))
            numeric(dst, "solver", "id status live live_us unequal unequal_us unsafe unsafe_us",
                    read(src/"full/z3.jsonl"))
    summary["literal"]["tasks"] = outcomes(out/"literal", root/"literal", root/"measure",
                                           root/"window", root/"projection", root/"links.jsonl")
    lean(out/"literal", (root/"typed", root/"typed/second"))
    lean(out/"runtime", (root/"typed-runtime",))
    for tag, keys, src in [("trace", REFINE, "refinement/refine.csv"),
                           ("defined", COMPARE, "defined/defined.csv"),
                           ("counts", CLASSIFY, "counts.csv"),
                           ("diagram", DIAGRAM, "minima/diagram.csv")]:
        table(out, tag, keys, root/src)
    (out/"summary.json").write_bytes((json.dumps(summary, sort_keys=True, indent=2)+"\n").encode())
    return summary


def development(folder, out):
    # D and E were also used to develop F. These checks are retrospective.
    out.mkdir()
    for name, keys, path in [("trace", REFINE, "proof5/refine.csv"),
                             ("defined", COMPARE, "defined1/defined.csv"),
                             ("counts", CLASSIFY, "use1.csv")]:
        table(out, name, keys, folder/path, {"D", "E"})
        table(out, "pilot_"+name, keys, folder/path, {"pilot"})
    table(out, "pilot_diagram", DIAGRAM, folder/"names/minima/diagram.csv")


def followups(args, out):
    out.mkdir()
    table(out, "extra", "id method nodes prefix hash us python_us node_us", args.extra/"extra.csv")
    for key in ("finite", "word"):
        table(out, key, KERNEL, getattr(args, key)/"proofs.csv")
    table(out, "site", "id method payload proof native site_hits return_hits lost", args.site/"site.csv")
    table(out, "observation", "id method verified_by payload proof hits k new w log_card after witness",
          args.observation/"observation.csv")
    table(out, "format", "group method removed id src tgt status us", args.compat/"format.csv")
    for key in ("clean", "stack"):
        directory = getattr(args, key)
        for t in ("", "180", "480"):
            path = directory/("alive"+t+".csv")
            if path.is_file():
                table(out, key+t, "id src tgt status us", path)
        if key == "stack":
            table(out, "blocks", "id raw target", directory/"blocks.csv")


def main():
    ap = ArgumentParser(description=__doc__)
    for name in ("sources", "selection", "development", "extra", "finite", "word", "clean", "stack",
                 "compat", "site", "observation", "output"):
        ap.add_argument(name, type=Path)
    args = ap.parse_args()
    out = args.output
    out.mkdir(parents=True, exist_ok=False)
    report = primary(args.selection, args.sources, out)
    development(args.development, out/"development")
    followups(args, out/"followup")
    index(out)
    print("F", {k: t["selected"] for k, t in report.items()}, digest(out/"SHA256SUMS"))


if __name__ == "__main__":
    main()
