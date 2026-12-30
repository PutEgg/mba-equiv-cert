#!/usr/bin/env bash
# After scoring I, retry the two oversize comparisons and study the five
# controls excluded from the trace endpoint. Use a new output directory.
set -euo pipefail
root=$(realpath "${1:?study root}")
out=$(realpath -m "${2:?fresh output}")
py=${PYTHON:-python3}
export PYTHONDONTWRITEBYTECODE=1
b="$root/I"
m="$out/extra"
mkdir "$out"
mkdir -p "$m/sign" "$m/defined"
step() {
    "$py" -O -B -m "experiments.programs.$1" "${@:2}" --jobs 3
}
"$py" -B - "$b" "$out" <<'PY'
import json, sys
from pathlib import Path
b,out = map(Path, sys.argv[1:])
with (out/"long.jsonl").open("x") as g, (out/"extra/sign/inputs.jsonl").open("x") as f:
    for line in (b/"inputs.jsonl").read_text().splitlines(keepends=True):
        case = json.loads(line)
        if not case["eligible_trace"] and 48 < len(case["left"]["ops"]) < 256 and case["site"] >= 0:
            f.write(line)
        if max(len(case[k]["ops"]) for k in ("left","right")) > 80:
            g.write(line)
PY
step defined "$out/long" "control=$out/long.jsonl"
"$py" -B - "$b" "$out" <<'PY'
import csv, json, sys
from pathlib import Path
b,out = map(Path, sys.argv[1:])
m = out/"extra"
cases = set(t["id"] for t in map(json.loads,(m/"sign/inputs.jsonl").read_text().splitlines()))
data = {}
for f in (b/"defined/defined.csv",out/"long/defined.csv"):
    with f.open() as fp:
        for r in csv.DictReader(fp):
            if r["id"] in cases:
                data[r["id"]] = r
if data.keys() != cases:
    raise ValueError("classification missing")
with (m/"defined/defined.csv").open("x",newline="") as fp:
    tab = csv.DictWriter(fp,fieldnames=list(next(iter(data.values()))),lineterminator="\n")
    tab.writeheader()
    tab.writerows(data.values())
PY
step trace_search "$m/refinement" "control=$m/sign/inputs.jsonl"
step prospective "$root" experiments/programs "$m" --observe
step incremental "$m" "$m/word" --verified-only
step exposure "$m" "$m/bounds" --verified-only
