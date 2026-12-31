#!/usr/bin/env bash
# Run at the repository root. Fetching, extraction and scoring are separate.
set -euo pipefail
export SOURCE_DATE_EPOCH=1735689600 TZ=UTC LC_ALL=C.UTF-8 PYTHONDONTWRITEBYTECODE=1
ulimit -c 0
action=$1
root=$(realpath "$2")
py=${PYTHON:-python3}
where="$root/milestones"
opt="$where/optim"
signed="$where/signed"
step() {
    echo "Running $1" >&2
    "$py" -B -O -m "experiments.programs.$1" "${@:2}"
}
validate() {
    local c=$1
    step barrel "$c/inputs.jsonl" "$c/full" --jobs 3
    step path_study "$root" "$c" --alive "$tv" "${extra[@]}" --jobs 3
    step roundtrip "$c/regenerated" "$c" --alive "$tv" "${extra[@]}" --jobs 3
}
case "$action" in
    fetch)
        step milestones "$root" --fetch
        ;;
    extract)
        step sample_m
        step milestones "$root" --jobs 4
        ;;
    history)
        step stage_history "$root" "$3" "$4" "$where/history" --previous-l "$5"
        ;;
    score|optim|signed|references)
        tv=$(realpath "$3")
        extra=()
        if [[ -n "${4:-}" ]]; then extra=(--library "$(realpath "$4")"); fi
        if [[ "$action" == score || "$action" == optim ]]; then
            if [[ -s "$opt/inputs.jsonl" ]]; then
                step blind "$opt" "$opt/compare" --jobs 3
                step count_cone "$opt/cones" "$opt"
                step transfer "$opt/transfer" "$opt" --jobs 3
                step transfer "$opt/assisted" "$opt" --assist --jobs 3
                step stages_check "$opt" --jobs 3
                step milestone_views "$opt" "$opt/extra" --jobs 3
                step whole_lean "$opt/terms.jsonl" "$opt/typed" --runtime --jobs 3
            fi
        fi
        if [[ "$action" == score || "$action" == signed ]]; then
            if [[ -s "$signed/inputs.jsonl" ]]; then
                step measured_sites "$signed" "$signed/primary" --jobs 3
                step measured_relaxed "$signed" "$signed/primary" "$signed/extension" --jobs 2
                step count_models "$signed/inputs.jsonl" "$signed/models" --jobs 3
            fi
        fi
        if [[ "$action" == score || "$action" == references ]]; then
            for arm in "$opt" "$signed"; do
                if [[ -s "$arm/inputs.jsonl" ]]; then validate "$arm"; fi
            done
        fi
        ;;
    *)
        echo 'Choose fetch, extract, history, score, optim, signed or references' >&2
        exit 2
        ;;
esac
