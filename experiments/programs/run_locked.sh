#!/usr/bin/env bash
# Precommitted J and K. Input archives are handled separately by locked.py.
set -euo pipefail
root=$(realpath "$1")
tv=$(realpath "$2")
opts=()
if [ -n "${3:-}" ]; then opts=(--library "$3"); fi
py=${PYTHON:-python3}
p=experiments/programs
b="$root/controlsJK"
c="$root/pathsJK"
export PYTHONDONTWRITEBYTECODE=1
ulimit -c 0
step() {
    "$py" -B -O -m "experiments.programs.$1" "${@:2}"
}

# Freeze both selections on disk before looking at outcomes.
step locked "$root" --jobs 4
step path_study "$root" "$c" --waves JK --exclude "$p/prior-J.csv" --jobs 4
if [ -s "$c/inputs.jsonl" ]; then
    step blind "$c" "$c/compare" --jobs 3
    step barrel "$c/inputs.jsonl" "$c/full" --jobs 3
    step whole_lean "$c/terms.jsonl" "$c/typed" --runtime --jobs 3
    step path_bridge "$c" "$c/bridge" --jobs 3
    step path_bridge "$c" "$c/low" --project --jobs 3
fi
if [ -s "$b/inputs.jsonl" ]; then
    step defined "$b/defined" "control=$b/inputs.jsonl" --jobs 3
    step blind "$b" "$b/proofs" --control --jobs 3
    step count_models "$b/inputs.jsonl" "$b/models" --jobs 3
fi
for dir in "$c" "$b"; do
    if [ -s "$dir/inputs.jsonl" ]; then
        step path_study "$root" "$dir" --alive "$tv" "${opts[@]}" --jobs 3
        step roundtrip "$dir/regenerated" "$dir" --alive "$tv" "${opts[@]}" --jobs 3
    fi
done
