"""Export the prospective G endpoints and segregate all later checks."""
from argparse import ArgumentParser
import json
from pathlib import Path

from .fetch import HERE
from .field import EXTRA_F
from .publish import digest, index
from .publish_e import census, ledger
from .publish_f import CLASSIFY, COMPARE, REFINE, table
from .publish_paths import BRIDGE, emit

OBS = "id method verified_by payload proof hits k new w log_card after witness"
INC = ("id payload proof k new w n log_card first final changes terms us replay_us "
       "status native lean")


def export(args):
    out = args.output
    out.mkdir(parents=True, exist_ok=False)
    g = args.selection
    census(g, args.sources, out, HERE/"sources-G.json")
    chosen = ledger("sign", g/"sign", out/"sign", extra=EXTRA_F, controls=True)
    for tag, cols, path in [("trace", REFINE, "refinement/refine.csv"),
                            ("defined", COMPARE, "defined/defined.csv"),
                            ("counts", CLASSIFY, "counts.csv"),
                            ("observation", OBS, "observation/observation.csv")]:
        table(out, tag, cols, g/path)
    emit(out/"paths", args.paths, args.paths/"bridge")
    summary = dict(sign=chosen, paths=digest(out/"paths/SHA256SUMS"))
    (out/"summary.json").write_bytes((json.dumps(summary, sort_keys=True, indent=2)+"\n").encode())
    after = out/"followup"
    after.mkdir()
    table(after, "low", BRIDGE, args.low/"bridge.csv")
    table(after, "expanded", REFINE, args.expanded/"refine.csv")
    table(after, "site", "id method payload proof native site_hits return_hits lost", args.site/"site.csv")
    for tag in ("F", "G"):
        table(after, "word-"+tag, INC, getattr(args, "incremental"+tag)/"incremental.csv")
    index(out)
    print("G", chosen["selected"], digest(out/"SHA256SUMS"))


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    for key in ("sources", "selection", "paths", "low", "expanded", "site",
                "incrementalF", "incrementalG", "output"):
        ap.add_argument(key, type=Path)
    export(ap.parse_args())
