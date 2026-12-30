#!/usr/bin/env bash
# Run after field.py has written the selection. No network access is needed.
set -euo pipefail
f=${1:?give the F extraction directory}
native=${2:?give the path to compare-mba}
py=${PYTHON:-python3}
export PYTHONDONTWRITEBYTECODE=1
if [ -s "$f/literal/inputs.jsonl" ]; then
    "$py" -m experiments.programs.run "$f/literal/inputs.jsonl" "$f/measure" --native "$native" --jobs 4
    "$py" -m experiments.programs.extend "$f/literal/inputs.jsonl" "$f/window" --jobs 4
    "$py" -m experiments.programs.extend "$f/literal/inputs.jsonl" "$f/projection" --precision --jobs 4
    "$py" -O -m experiments.programs.links "$f/literal/inputs.jsonl" "$f/window" "$f/links.jsonl"
    "$py" -m experiments.programs.whole_lean "$f/literal/terms.jsonl" "$f/typed"
fi
if [ -s "$f/runtime/inputs.jsonl" ]; then
    "$py" -m experiments.programs.whole_lean "$f/runtime/terms.jsonl" "$f/typed-runtime" --runtime
fi
for part in runtime sign; do
    "$py" -O -m experiments.programs.barrel "$f/$part/inputs.jsonl" "$f/$part/full" --jobs 4
done
inputs=("control=$f/sign/inputs.jsonl" "optimization=$f/runtime/inputs.jsonl")
"$py" -m experiments.programs.trace_search "$f/refinement" "${inputs[@]}" --jobs 4
"$py" -m experiments.programs.defined "$f/defined" "${inputs[@]}" --jobs 4
"$py" -m experiments.programs.use_trace "$f/refinement" "$f/defined" "$f/counts.csv" "${inputs[@]}"
"$py" -m experiments.programs.diagram_sets "$f/runtime/inputs.jsonl" "$f/sign/inputs.jsonl" "$f/minima" --field --jobs 4
