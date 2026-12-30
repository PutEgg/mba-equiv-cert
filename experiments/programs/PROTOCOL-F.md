# F. Unforced compilation and count-dependent traces

This is an author-operated prospective supplement after A–E. Preserve the
protocol, source manifest, selection and measurement code in public Git
before fetching these archives. Project names, revisions and file paths
were used for selection. The 27 repository names are new. The manifest
prescribes 449 C units. Code ancestry and repeated algorithms can cross
project boundaries. This is a purposive sample with no external blinder.

## Available information

Wave E was frozen at `e3c59f60f295f0aaa4f48f5023b2540675a6c3a0`. There
were 557 changed complete literal-count pairs, of which only nine were
direct. Of 548 retained pairs, 452 came from mGBA. The projection score
was 555 for values, 553 jointly. All eight runtime pairs needed address
retention. Seven were rotations and proved directly. The other needed
a domain specialization after the result was known. The initial Lean
audit closed 545 literal goals. Its max translation was incorrect on
nine failed cases. The correction and all other assisted checks are
follow-ups. F uses the corrected translation throughout.

Require the SHA-256 of `results/SHA256SUMS` to be
`285601557f3303b0b1d5343bd7697440bf313ed04c99138a773b88c49e4f253a`
and of `holdout-E/SHA256SUMS` to be
`84fa236d9211aa813eb63feb535f33a8ddbfdbf7656e913555b86176b0653827`.
These are numeric release files supplied with the results.

Development used the existing E copies of libsndfile, Wren, wasm3,
DOOM, QuickJS, FAAD2, libxmp and klib. Of 230 units, 224 compiled.
Adding the LLVM naming pass before reading optimized contexts raised
the number of eligible control candidates from 78 to 553. Of the latter
53 survived selection. Their initial full-domain diagrams proved 11 and
refuted 29. Under the source-defined convention, the Lean route proved
17 and refuted 35, with the remaining equality justified by a certified
constant zero count. The standalone minimum-set routes covered 38.
The final solver-guided search with checked congruences covered 53 of
53, after several changes to pivots, input proposals and Lean output.
Counts varied in 50 cases. Additional development used all 14 dynamic
slices from D and all eight dynamic complete functions from E. The two
minimum-set implementations agreed on the shared successes.
Exclude the union of candidate digests seen in both eight-project
pilot scans, including dropped candidates. The 216 keys in `prior-F.csv`
(55 literal, six runtime, 155 control) hash to
`4e1d069e7be313a633feb89543cfd42ec21d77a959786e91008e5153ce8d1bb6`.

## Selection

1. Use `sources-F.json`, `fetch.py` and `field_config.py`. Materialize
   source and local configuration only. Run no upstream project code,
   generators or builds. Log all unit, compiler and eligibility losses.
   Do not substitute projects or repair a failed build for the score.
2. Use the E compiler, target and flags, without `-femit-all-decls`,
   synthetic address roots, forced inclusion or cloned arithmetic.
   Start from Clang at `-O2` with LLVM passes disabled followed by
   `function(sroa,mem2reg,simplifycfg)`. Compare admitted complete
   definitions to two targets. The first is the ordinary `-O2` driver
   output. The second applies `extract.IN_PLACE` to that early module,
   using the same local passes as A and B. Both operate on the
   translation unit. Report each target separately.
3. For real compiler pairs require complete, typed, single-block
   definitions and the same eligibility, signature, change and verification
   rules as E. Read operands, types and flags independently via LLVM's
   C API. Treat the literal and variable logical-shift sets separately.
   Keep all novel directed pairs. Prefer the ordinary driver over the
   local pass sequence for a repeated pair. There is no quota here.
4. Independently examine all ordinary optimized definitions with project
   provenance. `function(instnamer)` gives numeric SSA slots names for
   the comparison with the C API. Prefer a complete admissible function
   containing a dynamic `lshr`. In other functions take maximal same-block
   word computations whose backward dependency graph contains a
   dynamic `lshr`. Retain 2–40 instructions and 1–8 distinct boundary
   inputs, including all supported widths and flags. Unsupported inputs
   and values from other blocks are free parameters. No transformation
   in these data is a claim about the surrounding function. Verify the
   operands and operations against the named module via the C API.
5. For this control only, change the first variable `lshr` to `ashr`.
   Hold its arguments and every other instruction fixed. Order complete
   candidates before isolated ones, then favor at least two input
   dependencies of the combined count expressions. Use the deterministic
   hash order in `field.rank`. Limit the control to 12 cases per project
   and 96 in all. These are signedness controls, separate from observed
   compiler optimizations. Record the complete ledger including exclusions.
6. Exclude all previous candidate pair digests in the corresponding
   stratum using `whole.prior_keys`, the E ledgers and `prior-F.csv`.
   For typed cases hash the count parameter together with both typed
   graphs. For literal cases hash the directed lowered pair and width.
   A unique digest does not establish independent provenance.

## Endpoints

* **Complete compiler pairs.** For the literal stratum report the
  projection value and joint scores, all flags, logical-shift subsets,
  native baselines and typed Lean audit, with the E budgets. For
  changed runtime pairs report E's strict full-domain diagram goal
  and comparison with Z3 and typed Lean. No bounded split is used.
* **Minimum tests.** For each typed control and each actual runtime
  pair, independently test the entire source trace, with an intercept,
  every parameter and each instruction result zero-extended to the
  largest width present. Its domain requires valid source counts and
  all modeled source flags. The primary outcome on controls is a
  verified minimum over this domain by `trace_search.py`. An empty
  domain cannot be a success. Generate proposals from canned inputs,
  nearby points and Z3 countermodels. Discovery gets 45 s, 4 GiB and
  at most 5 s per solver query. Check actual legal points, separators,
  an invertible diagonalization and the index of the triangular
  constraints. Require Lean to verify all remaining constraints.
  Inconclusive proposal searches may still supply points for Lean.
  Report native dependencies. A search verdict alone never suffices.
* **Separate standalone comparison.** Run both the shared-decision-
  diagram and affine low-bit bound routes from `diagram_sets.py` on
  every typed source. Give each attempt 90 s of search, 4 GiB and
  separate external replay budgets of 180 s each for Python and Node.
  Require both consumers to accept. Measure overlap and verify agreement
  in the optimum, binary rank and log cardinality wherever available.
  Report budget or replay failures in the denominator.
* **Controls.** In addition to the strict E test, use `defined.py`
  with all source guards in the precondition. Require a legal source
  point and universal preservation of definedness and the return,
  or a checked witness of a return difference or lost definedness.
  Report empty domains separately. Use Z3 up to 5 s per proposal
  query, Lean with a 20 s tactic timeout and 75 s process budget
  for both the comparison and the minimum-set replay. Use `use_trace.py`
  to report whether the first count varies on the legal domain.
  A constant zero count in a verified trace proves equality of that
  signedness control. Report this assisted endpoint separately.
  A change on an isolated computation need not be reachable in context.

Use four workers. Budget sensitivity, any unplanned validation,
changes and reruns belong to follow-up results. Never pool the
optimization, control and trace denominators. Source, models, original
IR, extracted expressions and proof payloads stay outside the repository.
Release numeric results, locations, hashes and commands to regenerate.

## Commands

Use LLVM 18.1.3, the comparison environment of E and Lean 4.29.0.
Set `d` to a fresh working directory and `study` to the directory
containing the previous numerical results and exclusion files.
Use the frozen code for this run.

```sh
p=experiments/programs
python3 -B -O -m experiments.programs.audit_diagram
python3 -B -m experiments.programs.fetch "$p/sources-F.json" "$d/sources-F"
python3 -B -m experiments.programs.field_config "$d/sources-F"
python3 -B -m experiments.programs.field "$p/sources-F.json" "$d/sources-F" "$study" "$d/F"
bash "$p/run_field.sh" "$d/F" experiments/bitwright/target/release/compare-mba
```
