#!/usr/bin/env bash
# Reconstruct M development from L and the separate, post hoc analyses of M.
# Arguments: FIRST REPEAT OUT OLDER JK L TV [LIB]. Never overwrite a study.
set -euo pipefail
export SOURCE_DATE_EPOCH=1735689600 TZ=UTC LC_ALL=C.UTF-8 PYTHONDONTWRITEBYTECODE=1
ulimit -c 0
py=${PYTHON:-python3}
step() {
    echo "Running $1" >&2
    "$py" -B -O -m "experiments.programs.$1" "${@:2}"
}
m=$(realpath "$1")
repeat=$(realpath "$2")
folder=$(realpath "$3")
l=$(realpath "$6")
tv=$(realpath "$7")
extra=()
if [[ -n "${8:-}" ]]; then extra=(--library "$(realpath "$8")"); fi
alive=(--alive "$tv" "${extra[@]}")
mg="$folder/development"
signed="$mg/milestones/signed"
out="$folder/later"
mkdir "$mg" "$out"
step milestone_dev "$l" "$mg"
step measured_sites "$signed" "$mg/tests" --jobs 3
step measured_relaxed "$signed" "$mg/tests" "$mg/extended" --jobs 2
step count_models "$signed/inputs.jsonl" "$mg/models" --jobs 3
for part in optim references; do
    bash experiments/programs/run_milestones.sh "$part" "$mg" "$tv" "${8:-}"
done
step stage_history "$m" "$4" "$5" "$out/macro" --previous-l "$l" --include-expansions
step terminal_bridge "$m" "$out/bridge"
step terminal_bridge "$m" "$out/bridge" "${alive[@]}"
step caller_audit "$m" "$out/use" "${alive[@]}"
step residual_study "$m" "$out/bridge" "$out/use" "$out/rows"
step axis_study "$m" "$out/axes"
step finish_counts "$m" "$mg" "$out/axes" "$out/complete"
step stack_front "$m" "$out/bridge" "$out/stack" "${alive[@]}"
step stack_domain "$m" "$out/bridge" "$out/stack" "$out/domain"
step stack_domain "$m" "$out/bridge" "$out/stack" "$out/domain" "${alive[@]}"
for arm in bridge use domain; do
    step whole_lean "$out/$arm/terms.jsonl" "$out/$arm/typed" --runtime --jobs 1
done
step front_suites "$out/domain" "$out/bridge" "$out/match"
step stack_point "$out/bridge" "$out/stack" "$out/point" "$tv" "${extra[@]}"
step stack_point "$out/bridge" "$out/stack" "$out/literal" "$tv" "${extra[@]}" --literal
step coupled "$m/milestones" "$out/complete" "$out/axes" "$out/rows" "$out"
ln -s claims "$out/vertical"
ln -s samples "$out/addpoints"
step milestone_post "$m" "$repeat" "$mg" "$out" "$folder/public"
