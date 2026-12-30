#!/usr/bin/env bash
# G. All inputs have already been fetched. Do not execute any upstream code.
set -euo pipefail
root=$(realpath "${1:?directory containing sourcesG}")
study=$(realpath "${2:?directory of earlier result ledgers and exclusions}")
validator=$(realpath "${3:?executable alive-tv}")
library=${4:-}
py=${PYTHON:-python3}
export PYTHONDONTWRITEBYTECODE=1
extra=()
if [ -n "$library" ]; then extra=(--library "$library"); fi
p=experiments/programs
g="$root/G"
d="$root/pathsG"
"$py" -O -m experiments.programs.prospective "$root" "$study" "$g" --jobs 4
"$py" -O -m experiments.programs.path_study "$root" "$d" --waves G --jobs 4 --exclude "$p/prior-G.csv"
if [ -s "$d/inputs.jsonl" ]; then
    "$py" -O -m experiments.programs.path_study "$root" "$d" --alive "$validator" "${extra[@]}" --jobs 4
    "$py" -O -m experiments.programs.whole_lean "$d/terms.jsonl" "$d/typed" --runtime --jobs 4
    "$py" -O -m experiments.programs.barrel "$d/inputs.jsonl" "$d/full" --jobs 4
    "$py" -O -m experiments.programs.path_bridge "$d" "$d/bridge" --jobs 4
fi
if [ -s "$g/sign/inputs.jsonl" ]; then
    cases="control=$g/sign/inputs.jsonl"
    "$py" -O -m experiments.programs.trace_search "$g/refinement" "$cases" --jobs 4
    "$py" -O -m experiments.programs.defined "$g/defined" "$cases" --jobs 4
    "$py" -O -m experiments.programs.use_trace "$g/refinement" "$g/defined" "$g/counts.csv" "$cases"
    "$py" -O -m experiments.programs.prospective "$root" "$study" "$g" --observe --jobs 4
fi
