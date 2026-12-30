#!/usr/bin/env bash
# I. All eligible controls are complete bodies. No upstream code is executed.
set -euo pipefail
root=$(realpath "${1:?directory containing sourcesI}")
tv=$(realpath "${2:?executable alive-tv}")
lib=${3:-}
py=${PYTHON:-python3}
export PYTHONDONTWRITEBYTECODE=1
opts=()
if [ -n "$lib" ]; then opts=(--library "$lib"); fi
p=experiments/programs
d="$root/pathsI"
b="$root/I"
m="$b/minima"
step() {
    "$py" -O -m "experiments.programs.$1" "${@:2}" --jobs 4
}
# Both selections are fixed before any comparison.
step bodies "$root" "$b"
step path_study "$root" "$d" --waves I --exclude "$p/prior-G.csv" "$p/prior-H.csv" "$p/prior-I.csv"
for dir in "$d" "$b"; do
    if [ -s "$dir/inputs.jsonl" ]; then
        step path_study "$root" "$dir" --alive "$tv" "${opts[@]}"
        step roundtrip "$dir/regenerated" "$dir" --alive "$tv" "${opts[@]}"
    fi
done
if [ -s "$d/inputs.jsonl" ]; then
    step whole_lean "$d/terms.jsonl" "$d/typed" --runtime
    step barrel "$d/inputs.jsonl" "$d/full"
    step path_bridge "$d" "$d/bridge"
    step path_bridge "$d" "$d/low" --project
fi
if [ -s "$b/inputs.jsonl" ]; then
    # Preserve the legacy size gate and keep both oversize rows.
    step recover_i "$b"
fi
if [ -s "$m/sign/inputs.jsonl" ]; then
    step trace_search "$m/refinement" "control=$m/sign/inputs.jsonl"
    mkdir "$m/defined"
    "$py" -B - "$b" <<'PY'
import csv, json, sys
from pathlib import Path
b = Path(sys.argv[1])
m = b/"minima"
exact = {r["id"] for r in map(json.loads, (m/"sign/inputs.jsonl").read_text().splitlines())}
with (b/"defined/defined.csv").open() as f:
    reader = csv.DictReader(f)
    found = [r for r in reader if r["id"] in exact]
    if len(found) != len(exact):
        raise ValueError("missing classification")
    with (m/"defined/defined.csv").open("x", newline="") as dst:
        writer = csv.DictWriter(dst, fieldnames=reader.fieldnames, lineterminator="\n")
        writer.writeheader()
        writer.writerows(found)
PY
    step prospective "$root" "$p" "$m" --observe
    step incremental "$m" "$m/word" --verified-only
    step exposure "$m" "$m/bounds" --verified-only
fi
