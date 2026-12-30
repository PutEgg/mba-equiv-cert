"""Numerical evidence for the LLVM test suite. No bodies or proof payloads."""
from argparse import ArgumentParser
import json
from pathlib import Path

from .fetch import HERE
from .field import EXTRA_F
from .publish import digest, index
from .publish_e import census, ledger
from .publish_f import CLASSIFY, COMPARE, REFINE, table
from .publish_g import OBS, INC
from .publish_paths import BRIDGE, emit


def export(args):
    out = args.output
    out.mkdir(parents=True, exist_ok=False)
    h = args.selection
    census(h, args.sources, out, HERE/"sources-H.json")
    chosen = ledger("sign", h/"sign", out/"sign", extra=EXTRA_F, controls=True)
    for tag, cols, path in [("trace", REFINE, "refinement/refine.csv"),
                            ("defined", COMPARE, "defined/defined.csv"),
                            ("counts", CLASSIFY, "counts.csv"),
                            ("observation", OBS, "observation/observation.csv"),
                            ("word", INC, "word/incremental.csv")]:
        table(out, tag, cols, h/path)
    summary = dict(sign=chosen)
    for label in ("paths", "inline"):
        base = getattr(args, label)
        emit(out/label, base, base/"bridge")
        table(out, "low-"+label, BRIDGE, base/"low/bridge.csv")
        summary[label] = digest(out/label/"SHA256SUMS")
    (out/"summary.json").write_bytes((json.dumps(summary, sort_keys=True, indent=2)+"\n").encode())
    after = out/"followup"
    after.mkdir()
    table(after, "split", "id split nodes payload python_us python_ok node_us node_ok", args.repair/"split.csv")
    table(after, "site", "id method payload proof native site_hits return_hits lost", args.site/"site.csv")
    index(out)
    print("H", chosen["selected"], digest(out/"SHA256SUMS"))


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    for key in ("sources", "selection", "paths", "inline", "repair", "site", "output"):
        ap.add_argument(key, type=Path)
    export(ap.parse_args())
