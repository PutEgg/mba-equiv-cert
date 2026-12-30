"""External replication on the LLVM project test suite."""
from collections import Counter
import gzip
from hashlib import sha256
import json

import field
from holdout import check, digest, join, rows, EXP, POST
from validation import H, G, incremental, outcome, path_results, verify

INDEX = "be618f2f8577cf2b17b0c9649456cd13b457cf408d4174bc004a7b8cb8011726"
TOKENS = "c10a3fab277037cdb950157b2fbd5db61e70f4e73f5d9003ee6cc71c976e3b75"
PRIOR = "1516d3327fe26b190d44b0e71009b05c7232c46b434c42f84a0097745bca3e3b"
MANIFEST = "4959634c2bf97c93c8edbea743c831dc15fb464f55225179d1bfc0a7986ad8a9"
UNITS = "61832aa85d7ebadf53f4965948b99b4f0a88ae174f99148e3310925efbb0a99c"


def compute():
    verify(H, INDEX)
    for group in ("paths", "inline"):
        verify(H/group, json.loads((H/"summary.json").read_bytes())[group])
    check(digest(EXP/"prior-H.csv") == PRIOR and digest(EXP/"sources-H.json") == MANIFEST and
          digest(POST/"identifiers-H.csv") == TOKENS, "suite pin")
    x = rows(EXP/"prior-H.csv")
    with gzip.open(G/"sign/ledger.jsonl.gz") as stream:
        prev = {("sign",json.loads(v)["pair"]) for v in stream}
    prev.update(("paths",v["pair"]) for v in rows(G/"paths/ledger.csv"))
    check(len(x) == len(prev) and prev == {(r["stratum"], r["pair"]) for r in x}, "prior ledger")
    old = {r["pair"] for label in ("G","H") for r in rows(EXP/("prior-"+label+".csv"))
           if r["stratum"] == "paths"}
    main, complete = path_results(H/"paths", old)
    other, sensitivity = path_results(H/"inline", old)
    same = {t["pair"] for t in complete.values()} & {t["pair"] for t in sensitivity.values()}
    units = field.universe(H,"H","ABCDEFG",1)
    names = sorted(r["unit"] for r in rows(H/"units.csv"))
    check(sha256(("".join(t+"\n" for t in names)).encode()).hexdigest() == UNITS and
          len(names) == units["units"] == 1269 and units["ordinary"] == main["units"]["compiled"] ==
          other["units"]["compiled"], "file manifest")
    units["directories"] = len({name.split("/")[2] for name in names})
    items, selection = field.select(H, sign_only=True, external=True)
    controls = items["sign"]
    check(units["contexts"] == selection["sign"]["candidates"], "control yield")
    labels = join(POST/"identifiers-H.csv", complete.keys() | controls.keys())
    for uid, r in labels.items():
        check(r["group"] == ("sign" if uid in controls else "paths") and r["wave"] == "H" and
              min(int(r[c]) for c in "ABCDEFG") >= 0, "identifier match")
    left = {uid for uid,r in labels.items() if not any(int(r[c]) for c in "ABCDEFG")}
    score, traces = outcome(controls, left, H)
    word = incremental("H", controls, traces, left)
    groups = Counter(t["unit"].split("/")[2] for t in controls.values())
    seen = {r["shape"] for d in (field.F,G) for r in rows(d/"sign/shapes.csv")}
    return dict(main=main, sensitivity=other, overlap=len(same), score=score, word=word, units=units,
                symbols=len(complete.keys() & left), control_symbols=len(controls.keys() & left),
                groups=len(groups), largest=groups.most_common(1)[0], selection=selection["sign"],
                repeated_templates=sum(r["shape"] in seen for r in controls.values()))
