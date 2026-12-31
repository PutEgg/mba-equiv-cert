# Reproducing the public-program experiments

All commands below start at the repository root in Bash. For the paper and
the original expression corpus see the [main guide](../../docs/REPRODUCIBILITY.md).
For the semantics of the runtime check see [RUNTIME.md](../../docs/RUNTIME.md).
To inspect a small proof first, use the [four-bit example](../../README.md#what-a-minimum-set-can-miss).

The later complete-function studies are [L](PIPELINE.md), [M](MILESTONES.md),
[N](ROOTS.md) and [O](ORDINARY.md), in acquisition order. Each uses earlier
cohorts for development and overlap checks. [Additional certificates](SUPPLEMENT.md)
are separate from those protocols. For the latest paper tables run
`python3 -B paper/verify_claims.py`.

## Check numerical claims without fetching source

The following commands use the Python 3.11 standard library and the numerical
release. The last command checks the large-product interval independently.

```sh
p=experiments/programs
for group in results holdout-{E,F,G,H,I,JK,L,M,N,O} paths checks bounds history-I after-I traces; do
  (cd "$p/$group" && sha256sum --quiet -c SHA256SUMS) || exit 1
done
python3 -B -m experiments.programs.registry
python3 -B paper/verify_claims.py
python3 -B -m experiments.programs.law_report
python3 -B -m experiments.programs.audit_law
```

* [The first trials](holdout-JK/first/) determine the J and K scores.
  [The repeat](holdout-JK/repeat/) uses a fresh working tree and the same
  archives. [The follow-up](holdout-JK/followup/) includes later rules,
  comparisons with earlier projects and all probability calculations.
* [The numerical generator](../../paper/locked.py) joins the ledgers by
  identifier and checks the selection, budgets, directions and proof
  outcomes. It regenerates the [tables](../../paper/tables/) and the J/K
  section of [program_counts.json](../../paper/program_counts.json).
* [The weights](holdout-JK/followup/law/) describe classes of actual inputs
  for the two sampling laws. The 22 comparisons have 17 exact answers,
  four deterministic bounds from contracting large classes and one from
  bounding the masses for a product. Recomputing a probability from a
  class table does not establish that the table represents the program.
  See [law_inputs.py](law_inputs.py) and [law_histogram.mjs](law_histogram.mjs)
  for that additional check, and [high_law.py](high_law.py) for the product.
* [Earlier trace replays](traces/) have three files per group. `all`
  records global replay, `cuts` records local search and `final` records
  the subsequent checks. A local plan can succeed when global replay
  exceeds its budget. The underlying minimum and interval are properties
  of a fixed list of observations.

## Which decisions preceded acquisition?

These are author-run prospective tests. Project and file metadata were
available at selection. We chose the subject areas, saw earlier results
and sometimes used them to design the next protocol. No independent party
blinded the operator. Each link below identifies the selection commit.
Later corrections, repeats and additional rules retain their own status.

| Paper or group | Protocol | Commit | Numerical release |
|---|---|---|---|
| I, A | [Initial slices](PROTOCOL.md) and [libpng path correction](ACQUISITION.md) | [417878f](https://github.com/PutEgg/mba-equiv-cert/commit/417878f) | [results](results/) |
| II, B | [Window and overflow](PROTOCOL-B.md) | [8cacf42](https://github.com/PutEgg/mba-equiv-cert/commit/8cacf42) | [results](results/) |
| III, C | [Whole module](PROTOCOL-C.md) | [187cd12](https://github.com/PutEgg/mba-equiv-cert/commit/187cd12) | [results](results/) |
| IV, D | [Retention and precision](PROTOCOL-D.md) | [60ecc58](https://github.com/PutEgg/mba-equiv-cert/commit/60ecc58) | [results](results/) |
| V, E | [Complete functions](PROTOCOL-E.md) | [e3c59f6](https://github.com/PutEgg/mba-equiv-cert/commit/e3c59f6) | [E](holdout-E/) |
| VI, F | [Ordinary compilation](PROTOCOL-F.md) | [c0d2ba2](https://github.com/PutEgg/mba-equiv-cert/commit/c0d2ba2) | [F](holdout-F/) |
| VII, G | [Acyclic functions](PROTOCOL-G.md) | [729032a](https://github.com/PutEgg/mba-equiv-cert/commit/729032a) | [G](holdout-G/) |
| H | [LLVM test suite](EXTERNAL.md) | [f8b9d6e](https://github.com/PutEgg/mba-equiv-cert/commit/f8b9d6e) | [H](holdout-H/) |
| I, confirmation | [Complete interventions](CONFIRMATION.md) | [a35f59b](https://github.com/PutEgg/mba-equiv-cert/commit/a35f59b) | [I](holdout-I/) |
| J, K | [Applications and GCC tests](LOCKED.md) | [4e7365c](https://github.com/PutEgg/mba-equiv-cert/commit/4e7365c) | [J and K](holdout-JK/) |

The J/K freeze was visible on the remote at 20:49:58 UTC on 30 December
2026. Archive requests began at 20:50:07. Scoring ran from 20:51:11 to
21:01:20. A second run began at 21:01:48. The two runs agree on all seven
selection and statement files and on the classifications. Some proposed
points, proof hashes and timeouts differ. In one case the hit count changed
from six to four within the same certified interval. The paper reports
the first run. A further independent rebuild of the follow-up on the
first inputs reproduced every reported probability and interval.

## Preparing a local toolchain

Use a fresh isolated Linux directory with space for the downloaded archives,
compiler modules and generated proof files. Keep all of these outside the
checkout. Use a trusted local compiler toolchain in an isolated environment.
The experiments compile untrusted source files. They never run the upstream
build scripts, test harnesses or compiled programs. Directory names such as
`execute` belong to the upstream suite. The artificial signedness change
is a control constructed by this experiment.

The run used x86-64 Linux, CPython 3.11.18 in the [locked environment](../../requirements-lock.txt),
Node.js 22.22.2 and Lean 4.29.0 on `PATH`. Check
[the general library](../../formal/README.md) in a subshell so that
`LEAN_PATH` is local to that check. Additional tools include `curl`,
`sha256sum`, a C compiler for two integer enumeration programs, and the
[locked Bitwright adapter](../bitwright/) for the early literal queries.

The extraction tools are Clang, opt and libLLVM **18.1.3**. The
[Ubuntu package list](ubuntu-packages.txt) gives archive paths and SHA-256
digests. To reconstruct the sysroot, obtain these packages from an Ubuntu
archive for amd64, verify the digests and use `dpkg-deb -x` on each into a
common fresh directory. Use the corresponding `usr/bin` and
`usr/lib/x86_64-linux-gnu` below. The independent
[Alive2 build](https://github.com/AliveToolkit/alive2/tree/84041960f183aec74d740ff881c95a4ce5234d3d)
uses LLVM **19.1.1** and Ubuntu libz3 **4.8.12**. Its Z3 is independent of
the Python binding. See [the package pins](alive-packages.txt). We used
Clang++ 18, C++20, `-O2 -fPIC -fstrict-enums -DNO_REDIS_SUPPORT`,
libstdc++ 13 headers and the version macro `v19.0`. The measured
`alive-tv` SHA-256 was
`afa426b14638ad714cc81a63a73893f0679416794f3ecb80bf63400da69dbae8`.
Rebuilding with different paths or a different linker can change this
digest. Pass the directory of its runtime libraries via `lib` to the
scripts. Keep LLVM 18 on the default path for the extraction process.

```sh
set -euo pipefail
ulimit -c 0
p=experiments/programs
study="$PWD/$p"
export PYTHON="$(command -v python3)" PYTHONPATH="$PWD"
export PYTHONDONTWRITEBYTECODE=1 LC_ALL=C.UTF-8
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 NUMEXPR_NUM_THREADS=1
export SYSROOT=/absolute/path/to/llvm18-root
export PATH="$SYSROOT/usr/bin:$PATH"
export LD_LIBRARY_PATH="$SYSROOT/usr/lib/x86_64-linux-gnu${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"
tv=/absolute/path/to/alive-tv
lib=/absolute/path/to/alive-libraries
step() { "$PYTHON" -B -O -m "experiments.programs.$1" "${@:2}"; }
clang-18 --version
opt-18 --version
lean --version
node --version
LD_LIBRARY_PATH="$lib:$LD_LIBRARY_PATH" "$tv" --version
```

For system-installed equivalents, omit the `SYSROOT` and associated search
path settings. Use `MBA_LLVM` to override the default `libLLVM-18.so`
if necessary. The thread limits reduce variation under parallel jobs.

## Regenerate J and K only

The earlier numerical files and exclusions in this checkout suffice.
For an exact reconstruction of the scoring code use a separate copy of the
[protocol tree](https://github.com/PutEgg/mba-equiv-cert/tree/4e7365cef549df14c4e0e02d1151732061687027).
Set `p`, `study` and `PYTHONPATH` from that root for the acquisition and
primary commands. Use the release checkout for the subsequent analyses.
Absolute paths for run directories avoid dependence on the chosen worktree.

```sh
base=$(mktemp -d)
d="$base/study"
rt="$base/repeat"
mkdir "$d" "$rt"
python3 -B -m experiments.programs.locked "$d" --fetch J
python3 -B -m experiments.programs.locked "$d" --fetch K
bash "$p/run_locked.sh" "$d" "$tv" "$lib"
cp -a "$d/sourcesJ" "$d/sourcesK" "$rt/"
bash "$p/run_locked.sh" "$rt" "$tv" "$lib"
for f in controlsJK/{units,ledger,inputs} pathsJK/{units,ledger,inputs,terms}; do
  cmp "$d/$f.jsonl" "$rt/$f.jsonl"
done
```

Compare the digests in [selection.csv](holdout-JK/first/selection.csv).
The two files called `inputs.jsonl` are the actual comparison queries. The
two ledgers also include rejected candidates. The field `track=direct`
in a compiler record means ordinary optimization. `passes` compares a
local sequence. An intervention uses one isolated body and its deliberate
change. It is never an ordinary compiler pair.

Return to the release root and set `PYTHONPATH`, `p` and `study` again.
For a follow-up limited to the J/K data, choose a new output directory
outside `d`. This runs the retry, count slices, widening, partition,
kernel replays, mutations and weight reconstruction.

```sh
export PYTHONPATH="$PWD"
p=experiments/programs
study="$PWD/$p"
bash "$p/after_locked.sh" "$d" "$base/extra" "$tv" "$lib"
```

Some releases of the upstream archives can acquire a different gzip
wrapper. Check the pinned revision, file inventory, source digests and
statement digests before interpreting timing or proof differences. A
mismatch needs investigation. Keep the original run. A different set of
points can prove the same optimum and yield a different number of hits.
A timeout is an unresolved result.

## Rebuild earlier samples and the history checks

The following optional steps use `old`, a new working directory, and keep
`d` and `rt` for J/K. Consult the linked protocols in order to reproduce
the literal-count experiments including their pilot exclusions,
[recovery for A](recover.py), [recovery for B](recover_b.py) and
[retained definitions](retain.py). Those documents call their working
directory `d`. Run the commands in a separate shell. A–C there share a
single source root. The acyclic study here uses separate source roots
`sourcesA` through `sourcesI` and the released earlier exclusion lists.

```sh
old=$(mktemp -d)
for g in A B C D E F G H I; do
  python3 -B -m experiments.programs.fetch "$p/sources-$g.json" "$old/sources$g"
done
step module configure "$old/sourcesC"
step retain configure "$old/sourcesD"
step whole_config "$old/sourcesE"
step field_config "$old/sourcesF"
step whole "$p/sources-E.json" "$old/sourcesE" "$p/results" "$old/E"
step field "$p/sources-F.json" "$old/sourcesF" "$study" "$old/F"
step path_study "$old" "$old/paths1" --waves ABCDEF --jobs 6
bash "$p/run_prospective.sh" "$old" "$study" "$tv" "$lib"
bash "$p/run_suite.sh" "$old" "$study" "$tv" "$lib"
bash "$p/run_bodies.sh" "$old" "$tv" "$lib"
```

For I, the original batch stopped at two bodies above its 80-operation
comparison limit. [recover_i.py](recover_i.py) preserves the two exclusions
and runs the same 17 checks in a fresh directory. Its `--restore` mode
was used only to read the initial scripts and outputs after the interruption.
The two longer controls enter a separate experiment.

With the earlier data available, the fifth argument to `after_locked.sh`
activates the cross-project history screen and the field-conversion study.
The two checks compare 59,426 earlier files and 904 selected earlier typed
sides, respectively, against the new material. File identity, symbol
identity and identity of a lowered expression answer different questions.

```sh
bash "$p/after_locked.sh" "$d" "$base/full" "$tv" "$lib" "$old"
step locked_release "$d" "$rt" "$base/full" "$base/release"
python3 -B - "$base/release" <<'PY'
from experiments.programs.law_report import report
from pathlib import Path
from sys import argv
for key, row in report(Path(argv[1])).items():
    print(key[:8], row["model"], row["random"], row["low"], row["high"])
PY
```

`locked_release` requires stable recorded selections in both runs and checks
the consistency of the follow-up. It exports counts, identifiers, public
coordinates and hashes. It does not silently replace reference data in
this checkout. `law_report` also checks the reference directions. Inspect
the underlying tables if an assertion fails on a new run.

## Earlier one-word and interval evidence

After creating `old` above, generate the F traces and the additional
G proposal. Use the same local Rust build as in [the comparison guide](../../docs/REPRODUCIBILITY.md).
The following names match those expected by `trace_bundle --earlier`.

```sh
cargo build --manifest-path experiments/bitwright/Cargo.toml --release --locked
bash "$p/run_field.sh" "$old/F" experiments/bitwright/target/release/compare-mba
for g in F G H I; do mkdir -p "$old/after$g"; done
step observation "$old/F" "$old/afterF/obs1"
step expand "$old/G" "$old/afterG/expanded"
for g in F G H; do
  x="$old/after$g"
  repair=()
  if [[ $g == G ]]; then repair=(--repair "$x/expanded"); fi
  if [[ $g != H ]]; then
    step incremental "$old/$g" "$x/inc1" --jobs 4 "${repair[@]}"
  fi
  step exposure "$old/$g" "$x/exposure3" --jobs 4 "${repair[@]}"
  step trace_bundle "$x/all" "$old/$g" --earlier --jobs 3
  step local_bundle "$x/all" "$x/cuts" --jobs 3
  step final_bundle "$x/all" "$x/cuts" "$x/final" --jobs 3 \
    --cases "$old/$g/sign/inputs.jsonl"
done
x="$old/afterI"
bash "$p/extended_i.sh" "$old" "$x/larger2"
step count_models "$old/I/inputs.jsonl" "$x/models2" --jobs 3
step trace_bundle "$x/all" "$old/I/minima" "$x/larger2/extra" \
  --models "$x/models2" --jobs 3
step local_bundle "$x/all" "$x/cuts" --jobs 3
step final_bundle "$x/all" "$x/cuts" "$x/final" --jobs 3 \
  --cases "$old/I/minima/sign/inputs.jsonl" "$x/larger2/extra/sign/inputs.jsonl"
step publish_trace "$old" "$base/trace-release"
```

For the separate return-to-LLVM checks, pass the original module
directories to `roundtrip`. For example, the following commands cover
the development paths, G, H and the three reference functions from H.
The I and J/K runners already include the corresponding calls.

```sh
step roundtrip "$base/re-emitted" "$old/paths1" "$old/pathsG" "$old/pathsH" \
  --alive "$tv" --library "$lib" --jobs 2
step suite_spec "$old/pathsH" "$base/re-emitted" "$base/spec" \
  --alive "$tv" --library "$lib" --jobs 3
step path_kernel "$base/kernel" "$old/paths1" "$old/pathsG" "$old/pathsH" --jobs 3
step path_kernel "$base/confirm-kernel" "$old/pathsI" --jobs 3
step field_spec "$old" "$base/field" --alive "$tv" --library "$lib"
step rotation_grid "$base/grid"
```

Ordinary Lean replays can use case-specific lemmas. They check the word
propositions. The compiler front end, correspondence with LLVM, executable
certificate consumers and numerical enumeration still require separate
checks. Input archives, IR, proposed points, compiler output, instance
proofs and solver logs remain local. Follow the upstream licensing terms
when obtaining and handling the inputs.
