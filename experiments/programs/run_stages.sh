#!/usr/bin/env bash
# The optional fourth argument supplies J for a separate pilot rerun.
set -euo pipefail
root=$(realpath "$1")
tv=$(realpath "$2")
opts=()
if [[ -n "${3:-}" ]]; then opts=(--library "$(realpath "$3")"); fi
py=${PYTHON:-python3}
c="$root/stages"
export PYTHONDONTWRITEBYTECODE=1
ulimit -c 0
step() {
    echo "Running $1" >&2
    "$py" -B -O -m "experiments.programs.$1" "${@:2}"
}

if [[ -n "${4:-}" ]]; then
    step stage_pilot "$(realpath "$4")" "$root"
else
    step stages "$root" --jobs 4
fi
if [[ ! -s "$c/inputs.jsonl" ]]; then
    echo "No changed comparisons in the eligible set."
    exit 0
fi
step blind "$c" "$c/compare" --jobs 3
step count_cone "$c/cones" "$c"
step transfer "$c/transfer" "$c" --jobs 3
step transfer "$c/assisted" "$c" --assist --jobs 3
step barrel "$c/inputs.jsonl" "$c/full" --jobs 3
step whole_lean "$c/terms.jsonl" "$c/typed" --runtime --jobs 3
step path_study "$root" "$c" --alive "$tv" "${opts[@]}" --jobs 3
step roundtrip "$c/regenerated" "$c" --alive "$tv" "${opts[@]}" --jobs 3
step stages_check "$c" --jobs 3
