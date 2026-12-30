#!/usr/bin/env bash
# Run outside the frozen scoring directory. All inputs are local.
set -euo pipefail
if (( $# < 3 || $# > 5 )); then
    echo "usage: bash experiments/programs/after_locked.sh STUDY OUTPUT ALIVE_TV [LIBDIR [EARLIER]]" >&2
    exit 2
fi
d=$(realpath "$1")
out=$(realpath -m "$2")
tv=$(realpath "$3")
library=()
if [[ -n "${4:-}" ]]; then library=(--library "$(realpath "$4")"); fi
py=${PYTHON:-python3}
p=experiments/programs
b="$d/controlsJK"
c="$d/pathsJK"
w="$out/wide"
z="$out/oversize"
export PYTHONDONTWRITEBYTECODE=1
ulimit -c 0
step() {
    echo "Running $1" >&2
    "$py" -B -O -m "experiments.programs.$1" "${@:2}"
}

test -d "$p" && test -s "$b/proofs/results.csv" && test -s "$c/compare/results.csv" && test -x "$tv" || exit 2
case "$out/" in "$d/"*) echo "Choose a new directory outside the primary study." >&2; exit 2;; esac
mkdir "$out"

# Use the same operands, guards and modules as the first pass whenever
# retrying a timed-out check. The next two selections were not scored.
step retry_emit "$out/retry" "$c/regenerated" "$b/regenerated" --alive "$tv" "${library[@]}" --jobs 2 --seconds 180
step wide "$d" "$w"
step whole_lean "$w/terms.jsonl" "$w/typed" --runtime --jobs 1
step barrel "$w/inputs.jsonl" "$w/full" --jobs 1
step path_bridge "$w" "$w/bridge" --jobs 1
step path_study "$d" "$w" --alive "$tv" "${library[@]}" --jobs 1
step roundtrip "$w/regenerated" "$w" --alive "$tv" "${library[@]}" --jobs 2
step count_cone "$out/cones" "$c" "$w"
step beyond_limit "$d" "$z"
step path_study "$d" "$z" --alive "$tv" "${library[@]}" --jobs 1
step roundtrip "$z/regenerated" "$z" --alive "$tv" "${library[@]}" --jobs 2
step defined "$z/defined" "control=$z/inputs.jsonl" --jobs 1
step blind "$z" "$z/proofs" --control --jobs 1
step count_models "$z/inputs.jsonl" "$z/models" --jobs 1
step partitioned "$z" "$out/partition"

# Rebuild the unresolved traces and check each accepted proof with both
# original inputs and two mutations. Numerical weights are a follow-up.
step resolve_locked "$b" "$out/repair"
step product_counts "$b" "$out/product.csv"
step step_family --selection "$b" --output "$out/steps.csv"
step law_inputs "$b" "$out" "$out/law"
step path_kernel "$out/kernel" "$c" "$w" --jobs 3
step control_kernel "$out/control-kernel" "$b" "$z" --jobs 3
step check_locked "$d" "$out" "$out/checks" --jobs 3

# The overlap screen and the earlier doMask256 analysis need older data.
if [[ -n "${5:-}" ]]; then
    old=$(realpath "$5")
    step history_locked "$old" "$d" "$p" "$out/history" --jobs 4
    step field_weights "$old" "$out/weights"
    step field_dilution "$old" "$out/dilution.csv"
fi
