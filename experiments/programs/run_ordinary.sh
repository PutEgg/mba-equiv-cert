#!/usr/bin/env bash
# No upstream build scripts. The score phase is shared with study N.
set -euo pipefail
export SOURCE_DATE_EPOCH=1735689600 TZ=UTC LC_ALL=C.UTF-8 PYTHONDONTWRITEBYTECODE=1
ulimit -c 0
base=$(realpath "$2")
py=${PYTHON:-python3}
step() {
    "$py" -B -O -m "experiments.programs.$1" "${@:2}"
}
case "$1" in
    fetch)
        step ordinary "$base" --fetch
        ;;
    development)
        step ordinary "$base" --development "$3" --jobs 4
        step driver_sites "$base/driver" --pilot
        for f in prior-O.csv prior-O-sites.csv; do
            cmp "$base/driver/$f" "experiments/programs/$f"
        done
        ;;
    extract)
        step sample_o
        step ordinary "$base" --jobs 4
        step driver_sites "$base/driver"
        ;;
    history)
        step stage_history "$base" "$3" "$4" "$base/driver/history" --include-expansions \
            --previous-l "$5" --previous-m "$6" --previous-n "$7"
        ;;
    *)
        echo "Choose fetch, development, extract or history" >&2
        exit 2
        ;;
esac
