#!/usr/bin/env bash
# Run at the repository root. All compilation is IR-only, with no project builds.
set -euo pipefail
export SOURCE_DATE_EPOCH=1735689600 TZ=UTC LC_ALL=C.UTF-8 PYTHONDONTWRITEBYTECODE=1
ulimit -c 0
work=$(realpath "$2")
py=${PYTHON:-python3}
p="$work/roots"
opt="$p/optim"
sites="$p/sites"
step() {
    echo "Running $1" >&2
    "$py" -B -O -m "experiments.programs.$1" "${@:2}"
}
case "$1" in
    fetch)
        step roots "$work" --fetch
        ;;
    extract)
        step sample_n
        step roots "$work" --jobs 4
        ;;
    development)
        step roots "$work" --development "$(realpath "$3")" --jobs 3
        cmp "$p/prior-N.csv" experiments/programs/prior-N.csv
        ;;
    history)
        step stage_history "$work" "$3" "$4" "$p/history" --previous-l "$5" --previous-m "$6" --include-expansions
        ;;
    score|optim|whole|sites|cofactors)
        tv=$(realpath "$3")
        extra=()
        if [[ -n "${4:-}" ]]; then extra=(--library "$(realpath "$4")"); fi
        if [[ "$1" == score || "$1" == whole ]]; then
            dev=()
            if [[ -n "${5:-}" ]]; then dev=(--development "$(realpath "$5")"); fi
            step root_check "$work" "$p/module" "$tv" "${extra[@]}" "${dev[@]}" --jobs 3
        fi
        if [[ -s "$opt/inputs.jsonl" && ( "$1" == score || "$1" == optim ) ]]; then
            step blind "$opt" "$opt/compare" --jobs 3
            step count_cone "$opt/cones" "$opt"
            step transfer "$opt/transfer" "$opt" --jobs 3
            step transfer "$opt/assisted" "$opt" --assist --jobs 3
            step stages_check "$opt" --jobs 3
            step milestone_views "$opt" "$opt/extra" --jobs 3
            step whole_lean "$opt/terms.jsonl" "$opt/typed" --runtime --jobs 3
            step barrel "$opt/inputs.jsonl" "$opt/full" --jobs 3
            step path_study "$work" "$opt" --alive "$tv" "${extra[@]}" --jobs 3
            step roundtrip "$opt/regenerated" "$opt" --alive "$tv" "${extra[@]}" --jobs 3
        fi
        if [[ -s "$opt/inputs.jsonl" && ( "$1" == score || "$1" == cofactors ) ]]; then
            step root_suites "$opt" "$p/suites" --jobs 2
        fi
        if [[ -s "$sites/inputs.jsonl" && ( "$1" == score || "$1" == sites ) ]]; then
            step profile_study "$sites" "$p/profiles" --jobs 2
            step root_references "$sites" "$p/references" "$tv" "${extra[@]}" --jobs 2
        fi
        ;;
    *)
        echo "Choose fetch, extract, development, history, score, optim, whole, sites or cofactors" >&2
        exit 2
        ;;
esac
