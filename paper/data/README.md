# Numerical records

All expression queries are at width 64. The CSV files have a header and decimal integer fields. The gzip files are regular compressed CSV. `SHA256SUMS` covers every numerical input. The [table generator](../generate_tables.py) uses only the Python standard library. See the [reconstruction and replay procedure](../../docs/REPRODUCIBILITY.md) for the difference between an input reconstruction, a solver run and an arithmetic check of the published observations.

The original measurements and later runs have separate columns. Numerical codes for equality classes identify repeated strings or shapes within this release. They are neither row weights nor digests. No raw private proof shards, addresses, expression strings or machine-specific paths are needed for the tables.

## Held-out pairs

The 2,770 rows of `holdout.csv.gz`, `controls.csv.gz`, `groups.csv.gz`, `suffix.csv.gz`, `local.csv.gz` and `cvc5.csv.gz` are aligned by position. LOKI (1,000 rows) comes first, then the three interleaved generator families (770), then NeuReduce (1,000). There is no additional sorting.

`locations.csv` has 2,000 records. The first 1,000 use operator codes 0 through 4 for `add, and, or, sub, xor` and depths 6 through 30. The last 1,000 use code 5 and depth 0 for the training file. Line numbers are one-based in each upstream file. Insert the bundled `e2_64.jsonl` in its original order between these blocks. The [assembly script](../../scripts/assemble_holdout.py) checks the complete ordered collection against a single digest.

### Original run

| Fields in `holdout.csv.gz` | Meaning |
|---|---|
| `family` | 0 LOKI, 1 polynomial, 2 recursive, 3 variable substitution, 4 NeuReduce |
| `target` | First-occurrence ID of the right side after removing whitespace |
| `stage` | First successful top-level stage, coded below. Every held-out result has a checked proof. |
| `prove_us, check_us, total_us` | Worker time for generation, inline check, and their sum, in microseconds converted from logged milliseconds |
| `bytes` | Serialized certificate size excluding the line terminator |
| `states, residues` | For direct carry proofs, maximum layer size and maximum number of distinct potentials at a layer. Otherwise both zero. |
| `bw, z3` | Bitwuzla and Z3 at ten seconds each |
| `bw300, z3300` | Selected reruns at 300 seconds each |
| `mutants, refuted, off_refuted` | Number of witnessed corruptions and counts refuted with entry probes enabled and disabled |

Solver codes on the held-out set are 1 for a proof, 0 for unresolved, 2 for a parent termination and -1 for a call not selected for the extended review. No parent termination gets proof credit. `cvc5.csv.gz` uses the same ten-second coding for the additional cvc5 run.

### Later controls

| Fields in `controls.csv.gz` | Meaning |
|---|---|
| `syntactic, atom` | Independent runs of the formal minterm rule and its atom-assisted variant, with 1 for accepted proof and 0 otherwise |
| `n20, n30` | Proof by the native Bitwright procedure at step limits of 2^20 and 2^30. Values in these runs are 1 for proved and 0 for unresolved. |
| `carry20, carry30` | Reported carry successes in the corresponding native call |
| `cap20, cap30` | Reported step-budget events. See [the comparator guide](../../experiments/bitwright/README.md). |
| `terms` | Number of nonzero root terms after merging, excluding the intercept |
| `edges, distinct` | Reachable joint transitions visited, and number of distinct evaluation rows of the candidate inputs |
| `minimum, nonunits` | Minimum number of tests and number of nonzero even pivots in the selected matrix |

The last five entries are all -1 if no direct carry proof is available. The empty list of terms has one test for its constant. `groups.csv.gz` records first-seen `support` codes for ordered atom lists and `column_id` codes for the list together with the intercept and coefficients. Codes are zero outside the nonempty direct subset. Width, local input indices and the ordered tables participate in grouping. Atom IDs and variable spellings do not.

`suffix.csv.gz` records the second construction. The raw extension count is the number of retained suffixes times the alphabet size, summed over all layers before deduplication. `max_dim` and `max_generators` are the greatest local vector dimension and greatest number of retained suffix generators at a cut. `minimum_again` and `nonunits_again` are newly computed on the selected inputs. All five fields are -1 outside the direct subset.

`local.csv.gz` is the separate local replay of the suffix witness. It recovers the minimum, extension count, peak dimension and peak number of generators. The final column is the compact JSON size in bytes without the terminating LF or the original atom tables. Every direct proof has been replayed. All fields are -1 for rows without a direct proof.

`singletons.json` gives independent positive and negative counts for the one-point error family under each entry-probe configuration. The original mutation records count distinct generated queries with a concrete witness. Neither control is part of the held-out positive denominator.

## Reuse experiment

`reuse.csv.gz` contains 990 rows. Field `row` is the zero-based index in the 770-row generator file. Each of the 330 recursive rows appears with `rep` equal to 0, 1 and 2. Field `distinct` counts different columns in the full stream of 4,096 queries for that list. For each of `graph` and `tests`, `setup_ns` measures preparation time and the numbered columns give cumulative query times for that prefix in CPU nanoseconds. Add the setup time once to the prefix cost in the same repetition. Compute each per-list median, then the medians over lists and the paired ratios. Do not divide two aggregate medians to estimate the paired ratio.

## Source-only search

`synthesis.csv.gz` contains one row per recursive source. `row` is the zero-based index in the generator file. The feature count and minimum test count in `features, tests` refer to a dictionary built from the source alone. These are different dictionaries from `controls.csv.gz`. `supports` counts subsets of sizes 0 through 2, and `feasible, corners` count subsets admitting a solution on the complete tests and uniform inputs respectively. `minimum, corner_min` give the smallest permitted support with a solution under the corresponding tests, or -1 when there is none. `source_nodes, result_nodes` are reachable nodes in the checked DAGs, with zero for an absent result. `inputs` counts active variables. `corner_first_wrong` is one if the first uniform solution fails on a complete test, and zero if there is no such failure or no uniform solution.

`search_replay.csv.gz` lists the 211 chosen valid rewrites in source order, followed by 427 invalid proposals, one per excess support in source and enumeration order. `row` is the same generator index. `pair` is a joint first-occurrence ID for the ordered pair ignoring whitespace. `code` is 1 for a checked proof and -1 for a refutation. See the [search recipe](../../docs/REPRODUCIBILITY.md) for regeneration, including the assignments witnessing each invalid proposal.

## Regression

`regression.csv.gz` has 93,809 query rows in their original order within each batch. The full raw benchmark is only partially redistributable.

| Fields | Meaning |
|---|---|
| `suite` | 0 A, 1 B, 2 C-in, 3 C-out |
| `left, pair` | First-occurrence codes for a left expression and the ordered pair, with whitespace removed across all batches |
| `changed` | 1 when the two normalized strings differ |
| `public` | A and B subset indicator, -1 outside A and B |
| `tool` | 0 reference, 1 earlier internal symbolic tool, 2 CoBRA, 3 GAMBA, 4 SiMBA |
| `source` | B source-problem ID in the original census of 4,667. One source supplied no candidate. Zero outside B. |
| `size, shorter, b2` | Original B inclusion flags for the prior size rule, the strict-shorter rule and the original changed-output subset. Zero outside B. These are historic labels and can differ from the present whitespace comparison. |
| `slice` | 1 Tigress C, 2 ObfuscatorX, 0 outside the exploratory slice |
| `old, result` | -1 refuted, 0 unresolved, 1 certified. Only `old` also allows 2 for a previously uncertified equality. |
| `stage` | Top-level producer stage or exit condition |
| `z3, bw, cvc5` | Historical B solver proof indicators. 1 for proof, 0 for no proof, -1 outside B. These were not rerun on the full regression. |
| `total_us, bytes` | Time for proof plus inline check in microseconds and uncompressed proof size in bytes. Absence of a proof is coded as zero bytes. |

`program.csv.gz` is a new measurement of the 136 B rows with `slice` 1 or 2, in regression order. `current, bw_new, z3_new, cvc5_new` are the default checker, Bitwuzla, Z3 and cvc5 runs. Each uses 1 for a proof, 0 for unresolved and 2 for a parent termination. The two native triples follow the control coding. `lshr` indicates at least one logical right shift in the parsed expression pair. The adapter supports fixed logical right shifts. The frozen certificate language does not. None of the 136 queries is part of the public subset.

`public.csv.gz` gives fresh verdicts in [pinned data repository](https://github.com/PutEgg/mba-equiv-cert-benchmarks/tree/b4e084b71c9af2e488ae4f595d09316cb6e36224) manifest order. The 14,211 cases are a subset of A and B. `position` is zero-based within that suite. `result` uses the current coding above. The two native triples use the control coding. Manifest order can differ from regression order.

`batches.json` records the original production times and external acceptance counts in source order for the seven held-out shards. The first five are LOKI depth groups of five consecutive depths each. The remaining entries are the generator and NeuReduce. Regression wall times in seconds are sums over batches. `replay_each` gives the numbers accepted in a separate archive replay under each of the three configurations, in the order held-out and regression. These counts should not be multiplied to obtain the number of proofs. The `generator` object reports how the 770 cases were selected. The prefixes `poly, rec, rov` indicate polynomial, recursive and variable replacement. The suffix `n` followed by a digit gives the variable count. Omitted failure counts are zero. Cells with over 15% failures were discarded. The number of retained examples is 110 per remaining cell.

## Stage key

| Code | Stage | Code | Stage |
|---:|---|---:|---|
| 0 | NONE | 10 | N1D_RULE1_ATOM_SIMP |
| 1 | A6 | 11 | N1D_RULE2_FF |
| 2 | RULE1_SYNTACTIC | 12 | N1D_N1 |
| 3 | RULE1_ATOM_SIMP | 13 | N1F_CERT |
| 4 | RULE2_FF | 14 | N1F_N1 |
| 5 | N1 | 15 | A4X |
| 6 | REFL | 16 | HARD_KILL |
| 7 | N1D_REFL | 17 | PROBES |
| 8 | N1D_A6 | 18 | PARSE_ERROR |
| 9 | N1D_RULE1_SYNTACTIC | | |

See the [glossary](../../docs/GLOSSARY.md) for implementation names. Stage codes 6 through 14 use the tree format. The first successful stage is an attribution within a particular dispatch order.
