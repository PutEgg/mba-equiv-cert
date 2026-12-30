# G. Prospective test of complete control flow and one added observation

This final supplement tests two procedures developed after F. Freeze
the code, exclusion file and project manifest publicly in Git before
fetching source archives. The operator selected repositories, revisions,
directory patterns, compiler options and filenames using public metadata.
The selection is purposive. There is no independent blinder. Do not
substitute failed projects or alter compiler options for the score.

## Prior evidence

F was frozen at `c0d2ba25f5dd56973831dd6728d872532ea6f9c0`. Its 27
projects produced 74 complete literal-count pairs and only one changed
complete dynamic pair. The latter required a follow-up proof in the
standalone consumers. On 96 separate signedness controls, the triangular
procedure certified 95 minimum sets. A standalone bound covered the
remaining one. On the source-defined domain Lean validated 69 equalities
and 27 differences. After seeing these results, extending the trace
with a failure bit gave a full product in all 27 differences. The old
points had exposed only 15. The actual source and target in each
control differed only in one right-shift opcode.

Development of acyclic validation used all 3,781 prescribed C files in
A–F, including failures. There were 93 candidates and 34 distinct
changed comparisons, ten with multiple source blocks. Of these, 27 were
accepted by the initial two diagram consumers. The remaining seven led
to bit-order changes, word congruence and multiplication cuts. Both
consumers then succeeded on all 34. Alive2 checked all 34. The first
typed Lean run succeeded on 33 and a manual distributivity proof
resolved the last one. These figures are retrospective.

The new manifest `sources-G.json` has SHA-256
`a1afd113a6e5d888db419272e7d97ca091f501a796801a443d4df35fc9418336`.
Its 29 repository names are distinct from the pilot and A–F. Commit
dates, forks and shared code can still induce dependence. The 459
additional exclusions in `prior-G.csv` are 425 distinct F control
candidates and the 34 distinct directed acyclic comparisons. File hash
`548532a257f01ffa2b364ddbeef4a1a311dcb2b72d1f34e9a1a3dc881f8f447b`.
Use `prospective.PINS` for the earlier numeric indexes and exclusions.
The indexes reside in the associated results release.

## Complete compiler transformations

* Use the 804 named C translation units, ordinary driver flags from E,
  and LLVM 18.1.3. Use only compiler invocations. Do not run upstream
  programs, tests or build scripts. No retention wrapper, forced
  emission, header-as-unit compilation or cloned arithmetic.
* Start with Clang `-O2 -Xclang -disable-llvm-passes` followed by
  `function(sroa,mem2reg,instnamer)`. Consider complete project integer
  functions with a nonliteral logical right shift, 1–12 parameters,
  at most 32 blocks and 220 printed lines, using `cfg.parse`.
  Reject cycles, memory, unsupported calls, opcodes, flags, literal
  overshifts and unrecognized syntax. Match parameters, every
  instruction and every edge to LLVM's C API. Keep comparisons that
  lower to at most 256 operations per side. Report all unit and
  eligibility losses.
* Compare with ordinary `-O2` and with `extract.IN_PLACE` applied to
  the early module. Give slots names before comparing. Require identical
  signatures and changes to both the normalized control-flow graph
  and lowered word query. Include every new directed query. Prioritize
  the ordinary driver over a duplicate local-passes query. Exclude
  all acyclic pilot pair keys. This deduplicates normalized queries
  only. It cannot remove all shared algorithms or common authorship.
* Primary endpoint is the number of complete changed pairs accepted
  by **both** Python and JavaScript on the externally supplied lowered
  comparison. Require existence of a source-defined input, target
  definedness and equal returns over the source-defined domain. Start
  with `barrel` using its 10.15 s diagram search, 4 GiB limit, 220,000
  nodes per diagram and batch replay. Report the first result and
  the combined result after the predeclared second pass on misses.
  The second pass permits affine word normalization, equal-product
  cuts and count-first orders, with 60 s of search, 4 GiB and
  180 s per external replay. No success on the basis of search alone.
* Independently run Z3 on the comparison, Lean 4.29.0 on the typed
  universal clause and Alive2 v19.0 on the actual named modules.
  Keep the 15 s tactic and 60 s process limits for Lean, and
  10 s SMT / 90 s process for Alive2 with `--fail-src-ub`. Report
  ordinary versus local targets, multiblock results and intersections.
  Inspect disagreements. Retain unknowns, translation errors, timeouts
  and resource failures. When there is no eligible pair report zero
  yield, with no rate.

## Signedness controls on ordinary optimized arithmetic

* Use F's independent selection in `field.unit` on the same files.
  Only the optimized signedness group is scored here. Use complete
  straight-line definitions where possible, otherwise isolated
  same-block computations. Preserve flags and literal constants.
  Replace only the first nonliteral `lshr` with `ashr`. Use the F
  coordinate checks, priorities and hash order. Limit to 12 per
  project and 96 total after exclusions. Retain the complete ledger.
* The source trace consists of an intercept, the inputs and the source
  SSA words at the largest width, with all source shifts and flags
  valid. Use F's unchanged triangular minimum-set search and Lean
  replay, F's separate source-defined comparison and count classification.
  Keep the 45 s search and 4 GiB budget, 5 s proposal queries,
  20 s Lean tactic and 75 s Lean process. Count only verified traces
  with a checked comparison. A checked empty domain gives no set.
* Add one indicator of a changed return or lost definedness. The
  primary new endpoint is a certified minimum for this enlarged list.
  Equal cases reuse the verified zero bit. For each checked difference
  or loss, try one Z3 query for an odd residual with a 10 s limit, then
  the neighbors of the original assignments. Require a concrete legal
  point, character mismatch, the exact full-product cardinality and
  a new separating matrix. Failure to find a point is inconclusive.
  Report both the number of augmented minima over all selected controls
  and the productive extensions among checked non-equivalences.
  Count how many changes the source-only tests exposed before extension.
  Do not count controls as observed compiler optimizations.

Use four workers. Rechecks outside these rules, software fixes and
additional analyses are follow-ups. Record the first outcomes even if
later verification succeeds. Publish sources by coordinates and hashes,
with the numeric evidence. Keep IR, extracted terms, witnesses and proof
payloads local.

## Commands

The directory `study` holds the previous numerical ledgers and pins.
The executable `tv` is `alive-tv`. Its optional library directory is `lib`.

```sh
p=experiments/programs
python3 -B -m experiments.programs.fetch "$p/sources-G.json" "$d/sourcesG"
bash "$p/run_prospective.sh" "$d" "$study" "$tv" "$lib"
```
