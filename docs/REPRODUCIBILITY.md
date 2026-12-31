# Reproducing the paper

The commands below use Linux from the root of this checkout. The measured host is documented in [ENVIRONMENT.txt](ENVIRONMENT.txt). CPython 3.11.18 and Node.js 22.22.2 were used. See the [previous guide](https://github.com/PutEgg/mba-equiv-cert/blob/7755260336ca51e5dbfed5c8b573271545dd1090/docs/REPRODUCIBILITY.md) for the earlier four-type release. Historical scripts and results keep their old run names. They do not set the counting policy for this paper.

For the 0.3.1 extensions see [the real-program reproduction guide](../experiments/programs/README.md), [fixed counts](SHIFT_FORMAT.md), [variable counts](RUNTIME.md) and [kernel replay](../formal/README.md). These experiments use the full checkout, including the numerical ledgers.

## 1. Check the export and the tables

```sh
sha256sum -c --quiet docs/FROZEN_FILES.sha256
(cd paper/data && sha256sum -c --quiet SHA256SUMS)
python3 -B paper/generate_tables.py --check
python3 -B paper/programs.py --check
python3 -B paper/verify_claims.py
python3 -B formal/export_example.py --check
```

This step uses the Python standard library. It checks identities and recomputes the tables from [numerical records](../paper/data/README.md). It does not reconstruct private expression strings or reprove their certificates. The [formalization](../formal/README.md) is separate.

For the complete-function studies, `paper/verify_claims.py` also checks the inputs to the [probability table](../paper/tables/changes.tex), including the 22 differing interventions. `python3 -B -m experiments.programs.audit_law` adds an independent enumeration and decimal integral check. It is slower. See [the program guide](../experiments/programs/README.md) for how to reconstruct the original typed comparisons and weights.

For a fresh PDF, use pdfLaTeX from TeX Live 2025 with the packages listed at the top of [main.tex](../paper/main.tex). Compile in a copy if you want to preserve the committed PDF.

```sh
cd paper
export TZ=UTC SOURCE_DATE_EPOCH=1798588800 FORCE_SOURCE_DATE=1
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
bibtex main
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
cd ..
```

## 2. Prepare a local run

```sh
python3.11 -m venv .venv
. .venv/bin/activate
python -m pip install -r requirements-lock.txt
export PYTHONDONTWRITEBYTECODE=1
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 NUMEXPR_NUM_THREADS=1
run_dir=$(mktemp -d)
python -m pytest -q -rs
python scripts/run_small_repro.py --workers 4
```

A clean checkout has 121 smoke queries. It produces 116 proofs across all six types, three exact refutations and two unresolved queries. Each of the two standalone implementations examines the 116 proofs and 116 corruptions. Locally rebuilt datasets may add smoke queries and enable more tests. The standard verifier commands in [the README](../README.md) require none of the Python packages.

## 3. Run the public generator subset

```sh
python scripts/replay_paper.py --workers 4 --output "$run_dir/generator.json"
python experiments/characteristic.py --workers 4 --output "$run_dir/sets.json"
python experiments/suffix.py --packed --workers 4 --output "$run_dir/suffix.json"
python experiments/singletons.py --output "$run_dir/singletons.json"
```

The first command uses [770 fixed input pairs](../data/third_party/mba_obfuscator/e2_64.jsonl) from MBA-Obfuscator revision [8574ef85](https://github.com/nhpcc502/MBA-Obfuscator/tree/8574ef8537f884ed7bd38da7b7bc630e8e8fc8f6). It verifies the file digest before running the default CLI. Expected accepted proofs are 770 of 770. The script makes temporary files for proof transport and exports only numeric verdicts in input order. Output paths must be new.

The second command invokes the direct carry rule on each pair. It rechecks each successful proof and evaluates the minimum set on its nonzero root term list. The default subset has 330 direct proofs. For each such proof it reports five integers in the order `terms, edges, distinct, minimum, nonunits`. A JSON null denotes that no direct proof was obtained. A second algorithm in [check_sets.py](../experiments/check_sets.py) checks the chosen assignments, the invertible matrix witnesses and the scalar conditions for all reachable states. This is a post-hoc experiment outside the frozen path.

The third command selects concrete inputs by extending retained suffixes. The `--packed` option uses unsigned 64-bit NumPy arrays for large blocks to perform exact arithmetic with wraparound. Omit the option for the much slower reference elimination with Python integers. Its five output fields are `extensions, peak coordinates, peak generators, minimum, nonunits`. It constructs its own minimum set without enumerating joint states. The subsequent audit on the corpus uses the same independent scalar check as for the prefix construction. The standalone `--delayed 63` demonstration checks the closed-form count, evaluates the actual inputs and checks the separating columns without starting the graph-based audit.

The fourth command independently generates 64 true identities and 64 one-point failures. It runs the default workflow and then the same workflow without entry probes. The construction and check of each returned witness are deterministic. See [singletons.json](../paper/data/singletons.json).

## 4. Reconstruct all 2,770 held-out pairs

Use local copies of the designated upstream data under the applicable terms. No download is performed by the assembly or evaluation scripts.

| Source | Local material | Selection |
|---|---|---|
| [LOKI](https://github.com/RUB-SysSec/loki/tree/a3b5717d9cd7a8f8b6cbf92399de59554c4cc55c/experiments/experiment_10_mba_formula/data) | `experiments/experiment_10_mba_formula/data` | Eight rows per operator and depth, 1,000 total |
| MBA-Obfuscator | Included above | 770 rows |
| [gMBA](https://github.com/Masterwhiece/gMBA/blob/50cc2f87ef48f95d76145f738d2032d324b57691/data/train_s.csv) | `data/train_s.csv` | 1,000 NeuReduce training rows |

```sh
python scripts/assemble_holdout.py \
  --loki-data /path/to/loki/experiments/experiment_10_mba_formula/data \
  --train /path/to/gMBA/data/train_s.csv \
  --output "$run_dir/pairs.jsonl"
python scripts/replay_paper.py --workers 6 --input "$run_dir/pairs.jsonl" \
  --output "$run_dir/heldout.json"
python experiments/characteristic.py --workers 5 --input "$run_dir/pairs.jsonl" \
  --output "$run_dir/all-sets.json" --groups "$run_dir/groups.csv"
python experiments/suffix.py --packed --workers 6 --input "$run_dir/pairs.jsonl" \
  --output "$run_dir/all-suffix.json"
for method in syntactic atoms; do
  python scripts/replay_paper.py --method "$method" --workers 4 \
    --input "$run_dir/pairs.jsonl" --output "$run_dir/$method.json"
done
```

The digest is SHA-256 of the concatenation of the ordered ASCII JSON triples `[obf,out,width]`, compact separators, each followed by LF. Expected value is `13eb0386c9eb8f8e32fd666c8c934d2c16a50ff5dc50a1e81da5ab293ea4d11c`. Omitting `--output` from the assembly command verifies the digest without saving the reconstructed file. Keep that file outside this repository. The collection is published by location, not by distributing those two upstream corpora. This recipe reproduces the selected inputs. It does not rerun the original filtering against all private historical files.

The optional `groups.csv` uses first-occurrence codes. A list is grouped by the SHA-256 digest of its ordered width, stream indices, output masks and transition tables. Its identifier ignores names and atom IDs. A column identifier includes both this group and the original coefficient vector. This is exact representation reuse up to those conventions. It does not merge all semantically equivalent lists.

The two direct controls have 1,331 and 2,072 proofs respectively in the reported run. They call each rule without the rest of the dispatcher. A direct diagnostic uses the rule's cooperative 10-second timeout and a strict elapsed-time filter for positive credit. Its independent checker passes run separately.

## 5. Compare methods on the same input

These runs can take a long time. Read the reported machine and version information before interpreting timing differences.

```sh
for method in bitwuzla z3 cvc5; do
  python scripts/replay_paper.py --method "$method" --workers 8 \
    --input "$run_dir/pairs.jsonl" --output "$run_dir/$method.json"
done
cargo build --locked --release --manifest-path experiments/bitwright/Cargo.toml
python experiments/bitwright/compare.py --workers 6 --input "$run_dir/pairs.jsonl" \
  --output "$run_dir/native.json"
```

Each SMT run uses its Python binding and the same default 10-second solver configuration. A 150 ms parent grace period allows termination. Differences in host load, scheduling and original worker allocation can change timeout counts. The full 300-second review was a selected follow-up of the two original solvers, not a run on all rows. Its membership and per-call outcomes are retained in the numeric table. To reconstruct membership, keep pairs on which at least one original solver failed. In each of the three pools (LOKI, generator, NeuReduce) in input order, use a fresh Python 3.11 `random.Random(20261214+300).sample(pool, min(100, len(pool)))` and rerun only the unsuccessful calls. `paper/verify_claims.py` checks membership and call selection.

The optional [Rust adapter](../experiments/bitwright/README.md) uses the pinned native method without a candidate search. It runs two step budgets per pair. Bitwright and cvc5 were added after the original evaluation. No comparison solver contributes a proof to the default positive count.

## 6. Check the public parts of the regression

Use the read-only [data-only benchmark repository](https://github.com/PutEgg/mba-equiv-cert-benchmarks/tree/b4e084b71c9af2e488ae4f595d09316cb6e36224), revision `b4e084b71c9af2e488ae4f595d09316cb6e36224`. The driver checks its manifest and each selected file's digest. It ignores historical verdicts embedded in input lines.

```sh
bench=/path/to/mba-equiv-cert-benchmarks
for suite in suite_a suite_b; do
  python scripts/replay_paper.py --bench "$bench" --suite "$suite" --workers 6 \
    --output "$run_dir/$suite.json"
done
```

A has 5,227 positives and one unresolved case. B has 8,983 positives. For the native comparison, supply the six JSONL paths per suite to `--input` in `MANIFEST.json` order. A helper is provided in [the comparison guide](../experiments/bitwright/README.md).

For the 136 program-derived candidates in B we re-ran each of the four methods (`default, bitwuzla, z3, cvc5`) with `--workers 4` and the same limits as on the held-out pairs. The native run also used four workers. The numerical projection in `paper/data/program.csv.gz` is aligned with `slice != 0` in the original B order. These inputs are withheld. The verification script checks that the current and Z3 positive sets individually match the corresponding historical indicators. Other solvers need not reproduce their historical outcomes.

Full regression reproduction also needs the held-back simplifier outputs and original references. Public projections contain numeric group codes without expressions, witnesses or raw proof shards. Some old reconstruction scripts use the earlier four-type workflow. The historical numbers in `results/` and the data-only repository belong to that revision.

## 7. Measure reuse on generated coefficients

```sh
python experiments/reuse.py --workers 6 --output "$run_dir/reuse.csv"
```

All 330 recursive generator rows are processed. The CPU timer is per Python process. Each pair has three repetitions with alternating method order. The direct path caches the reachable graph, deduplicates outgoing transitions, and reuses bit-output patterns. The test-set path includes the cost of independent checking. Each starts after validating the atoms. Neither path includes original compilation, column generation or file I/O. For each fresh setup the timed prefixes of the same 4,096-column stream are recorded. The first query is valid. Longer prefixes alternate true equations and perturbations that fail on an identified sample. These are synthetic repeated-coefficient measurements. They do not measure the frequency of reuse in deployed software.

## 8. Replay minimum sets from local state tables

The first two commands need only Python 3.11. The collection command uses the checked atom tables from each direct carry certificate. It uses NumPy for large reductions. The local replay itself uses only Python integer arithmetic.

```sh
python3 -B experiments/local.py --delayed 63 --save "$run_dir/local.json"
python3 -B -O experiments/local.py --delayed 63 --check "$run_dir/local.json"
python experiments/local.py --workers 8 --input "$run_dir/pairs.jsonl" \
  --output "$run_dir/all-local.json"
```

For 63 delayed bits the explicit product would have 2^63 states in its penultimate layer. The expected count is 4,034 extensions and 64 tests. Excluding the final newline, the compact UTF-8 witness occupies 23,828 bytes. Omit `--delayed 63` from both single-example commands to replay the four-bit mask example.

The `suffix-span-1` object contains a width, `layers`, `root` indices and a `separation` matrix. Read levels in decreasing bit order. Each pair of nonnegative indices identifies a letter and a retained suffix one level later. At the terminal level the only suffix is empty. Bit j of the letter specifies the bit on the j-th active stream in increasing stream-ID order. At each level reconstruct the retained columns from the local tables, then check every omitted extension by explicit row subtractions. At the root check the projection onto the intercept and the initial local states, and finally the scaled identity. The checker takes the original ordered atom list from its caller. Exchanging a witness without the intended tables cannot identify the claim.

The [local replay implementation](../experiments/local_verify.py) performs no product traversal, selection, diagonalization or calls to the producer. The collection experiment first generates and checks A6 certificates, which can themselves require a product. Only the test-set construction and local replay avoid it. Its output fields are `minimum, extensions, max_dim, max_generators, witness_bytes`. The final field excludes the existing atom tables and the line ending.

## 9. Search without reference expressions

This separate application uses all 330 recursive sources bundled in the 770-row generator file. Use a new directory for the generated data.

```sh
search_dir=$(mktemp -d)
python experiments/synthesis.py --workers 6 --output "$search_dir/summary.csv" \
  --pairs "$search_dir/pairs.jsonl" --errors "$search_dir/errors.jsonl"
python scripts/replay_paper.py --workers 4 --input "$search_dir/pairs.jsonl" \
  --output "$search_dir/accepted.json"
python scripts/replay_paper.py --workers 4 --input "$search_dir/errors.jsonl" \
  --output "$search_dir/refuted.json"
python experiments/audit_search.py --summary "$search_dir/summary.csv" \
  --pairs "$search_dir/pairs.jsonl" --errors "$search_dir/errors.jsonl" \
  --accepted "$search_dir/accepted.json" --refuted "$search_dir/refuted.json" \
  --output "$search_dir/replay.csv"
gzip -dc paper/data/synthesis.csv.gz | cmp - "$search_dir/summary.csv"
gzip -dc paper/data/search_replay.csv.gz | cmp - "$search_dir/replay.csv"
```

Selection uses the `E2:rec:` identifier, and worker inputs are just the row number, source expression and width. The self-pair supplies the checked source linearization. Proper variable, AND, OR and XOR nodes supply terms in DAG order, coalesced by compiled atom ID. Every support of size zero, one and two is tested. Coefficients can vanish. The objective counts terms, and the final expression size also includes the syntax inside each term. Ties use the first solution found. No ground-truth expression is given to the search. This is a retrospective study on familiar generators.

The [word-ring solver](../experiments/sparse.py) centers every column and target by subtracting its value on the first assignment. It checks either a solution or a row annihilating all selected columns but separating the target. For the control, each variable ranges independently over zero and the all-one word. One invalid candidate is retained for each support that works only on this control. The [audit](../experiments/audit_search.py) rebinds the reports and re-evaluates every explicit counterexample. The default path certifies 211 of 211 chosen solutions and refutes all 427 failed-control queries (243 distinct ordered pairs). These new queries do not enter the held-out or regression counts.

## Counting contract

A default positive requires a valid serialized proof on the supplied strings and width. Charge proof generation and inline checking to the ten-second worker budget. Require the regular Python, optimized Python and Node.js external configurations to accept separately. Python with `-O` tests the same implementation with assertions disabled. The original positive capture logged possible uncertified hits. None contributed, and the assembled inputs were re-run with the strict default. Timing and compression are separate fields. Dataset sizes are numbers of queries. Subsets, sampling strata and alternate methods must not be added together.
