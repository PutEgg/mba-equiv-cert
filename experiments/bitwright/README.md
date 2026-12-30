# Native comparison on supplied pairs

This optional Rust adapter calls `NativeProver::prove_equal` from [Bitwright 0.64.0](https://crates.io/crates/bitwright/0.64.0). Its [MBA source](https://github.com/valeria-org/bitwright/blob/7d61c0da1455f664c63a01e5165e591163ff80b9/bitwright/src/mba/certify.rs) includes several methods. The reported result is for the native procedure as a whole. No candidate search, external SMT fallback or modifications to the dependency are used.

The experiment used stable Rust 1.100.1, edition 2024, the release profile and the crates specified by `Cargo.lock`. Rebuilding also worked offline with the two checksum-matched crates supplied to Cargo as a vendored source. The dependency sources and executables are not distributed here.

From the repository root with the [Python environment](../../docs/REPRODUCIBILITY.md) active, run the following on the bundled 770 rows. Set `run_dir` to a new local working directory.

```sh
run_dir=$(mktemp -d)
cargo build --locked --release --manifest-path experiments/bitwright/Cargo.toml
python experiments/bitwright/compare.py --workers 6 --output "$run_dir/native-e2.json"
```

To run the held-out data add `--input "$run_dir/pairs.jsonl"` and choose a new output name. See [the reconstruction instructions](../../docs/REPRODUCIBILITY.md). The original order matters for row-level comparisons.

For the two public regression subsets, set `bench` to the pinned benchmark checkout. This example first validates the manifest and all file digests. It calls the adapter with the paths in manifest order.

```sh
bench=/path/to/mba-equiv-cert-benchmarks
python - "$bench" "$run_dir" <<'PY'
from hashlib import sha256
from pathlib import Path
import json, subprocess, sys
from scripts.replay_paper import BENCH_HASH
bench, output = map(Path, sys.argv[1:])
raw = (bench / "MANIFEST.json").read_bytes()
if sha256(raw).hexdigest() != BENCH_HASH:
    raise ValueError("Unexpected manifest")
for suite in ("suite_a", "suite_b"):
    files = []
    for item in json.loads(raw)["included_files"]:
        if item["suite"] != suite:
            continue
        path = bench / item["relative_file"]
        if sha256(path.read_bytes()).hexdigest() != item["sha256"]:
            raise ValueError(path)
        files.append(str(path))
    if len(files) != 6:
        raise ValueError("Unexpected file count")
    subprocess.run([sys.executable, "experiments/bitwright/compare.py",
                    "--workers", "6", "--input", *files, "--output",
                    str(output / ("native-" + suite + ".json"))], check=True)
PY
```

## Interpretation

The driver accepts the 64-bit operations present in these datasets. The expression parser for the adapter is the standalone parser, and expected concrete values come from the producer-side parser and scalar evaluator. The binary evaluates its translated terms on four fixed vectors and twelve deterministic pseudorandom vectors. A mismatch stops the run. This reduces the risk of an adapter mistake without proving translation correctness.

One process handles one call. The driver uses two step limits, 2^20 and 2^30. The JSON for each row is the concatenation of the two triples `[result, carries, over_budget]`. Result values are 1 for a proof within ten seconds, 0 for an unresolved result, -1 for refutation, 2 for a parent timeout at 10.15 seconds and 3 for a late return. The last two fields are the prover's own diagnostic counters. A step-limit event can occur during one tactic even if another succeeds. It does not imply a timeout or an overall failure.

The native step budgets have no fixed conversion to SMT wall time. Compare coverage under the stated settings. The repository's default verdicts never rely on this adapter.
