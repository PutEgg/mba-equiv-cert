#!/usr/bin/env bash
# External verification on the pinned, independently maintained suite.
set -euo pipefail
root=$(realpath "${1:?directory containing sourcesH}")
study=$(realpath "${2:?directory of earlier result ledgers and exclusions}")
validator=$(realpath "${3:?executable alive-tv}")
library=${4:-}
py=${PYTHON:-python3}
export PYTHONDONTWRITEBYTECODE=1
extra=()
if [ -n "$library" ]; then extra=(--library "$library"); fi
p=experiments/programs
h="$root/H"
"$py" -O -m experiments.programs.suite "$root" "$study" "$h" --jobs 4

run_pair_study() {
    local d="$1"
    shift
    "$py" -O -m experiments.programs.path_study "$root" "$d" --waves H --jobs 4 \
        --exclude "$p/prior-G.csv" "$p/prior-H.csv" "$@"
    if [ -s "$d/inputs.jsonl" ]; then
        "$py" -O -m experiments.programs.path_study "$root" "$d" --alive "$validator" "${extra[@]}" --jobs 4
        "$py" -O -m experiments.programs.whole_lean "$d/terms.jsonl" "$d/typed" --runtime --jobs 4
        "$py" -O -m experiments.programs.barrel "$d/inputs.jsonl" "$d/full" --jobs 4
        "$py" -O -m experiments.programs.path_bridge "$d" "$d/bridge" --jobs 4
        "$py" -O -m experiments.programs.path_bridge "$d" "$d/low" --project --jobs 4
    fi
}
run_pair_study "$root/pathsH"
run_pair_study "$root/inlineH" --no-inline
if [ -s "$h/sign/inputs.jsonl" ]; then
    cases="control=$h/sign/inputs.jsonl"
    "$py" -O -m experiments.programs.trace_search "$h/refinement" "$cases" --jobs 4
    "$py" -O -m experiments.programs.defined "$h/defined" "$cases" --jobs 4
    "$py" -O -m experiments.programs.use_trace "$h/refinement" "$h/defined" "$h/counts.csv" "$cases"
    "$py" -O -m experiments.programs.suite "$root" "$study" "$h" --observe --jobs 4
    "$py" -O -m experiments.programs.incremental "$h" "$h/word" --verified-only --jobs 4
fi
