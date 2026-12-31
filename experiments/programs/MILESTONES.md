# Study M. Two compiler milestones and single-site shift replacements

## What this study can measure

L tested pass changes in an ordinary Clang pipeline. Only one selected
comparison ran all the way from the early definition to the same symbol
in optimized bitcode. M addresses this shortage, counts attrition
explicitly, and tests a second question that remains meaningful for
unchanged bodies. If one actual logical shift is changed to an arithmetic
shift, can every minimum test set miss this change? How many failures can
a minimum set expose? The replacement is a deliberately introduced
control. A changed return in this arm is expected and says nothing about
a compiler defect.

This protocol and the extraction and scoring programs are fixed in Git
before requesting any M source archives. The authors perform the selection
and evaluation. The project metadata was visible during design. There is
no independent blinder. The estimands are finite counts over these pinned
candidate lists. There is no target population model.

## Development and exclusions

Design used prior studies including [L](PIPELINE.md). A development
run of the two-milestone extractor on the 135 instrumented L units gave
101 raw records, with 51 distinct directed comparisons, including 26
signedness and 24 optimization comparisons selected by the then-current
exclusion rule. One further comparison had already been seen. The
direct exposure method certified 19 of 26 in each of two dictionaries.
A variable substitution, a relaxation at a product and a further
partition solved two, four and one more, respectively, in development.
The witness search includes inputs near the unsigned wrap boundary
after a trial with only small count inputs missed a possible extreme.
One L unit depends on the compilation clock. Set `SOURCE_DATE_EPOCH=1735689600`
and `TZ=UTC` throughout M.

The hashes for all 101 raw records are in [prior-M.csv](prior-M.csv).
See `milestones.history` for the historical inventory. Include all
earlier public unit hashes and pair fields enumerated there, including
earlier raw ledgers, plus L, its pilot and the new development run.
For direct overlap and two sensitivity flags the frozen sets have
16,162 unit hashes, 9,027 directed keys, 1,062 endpoint keys and 899
structural keys, respectively. Prior formats vary, so a missing key
is weak evidence of novelty.

## Selection from public metadata

We chose 40 search phrases after the earlier studies, then inspected
the repository names. For each phrase GitHub repository search used
`in:name,description language:C fork:false archived:false size:12..18000 stars:>=2`,
the first page of up to 40 entries and descending star order. The [ranked
lists](ranking-M.csv) contain 1,025 entries. The empty query 26 was
`virtual machine math`. Omit strata 3, 26, 27 and 34 and apply the
explicit name exclusions in [sample_m.py](sample_m.py). These purposive
exclusions and search terms limit interpretation. Starting with all
owners in the pilot and A through L (including the empty L projects)
excluded, select at most five unused owners per stratum in rank order.
An empty project retains its place. The [catalog](projects-M.csv)
contains 169 owners and frozen HEAD revisions. Rankings are a snapshot.

We inspected only project, commit and file-tree metadata for M. Use the
unchanged [path procedure](sample_l.py) from L. For each revision take
non-symlink Git blob paths ending in `.c`, remove paths failing the filter
and take up to 256 by increasing SHA-256 of `owner/repository/path`.
Derive header directories from the same tree. Of 8,422 paths, 7,248 pass
the filter and [4,313 are selected](sources-M.json) from 141 repositories.
Fifteen projects lack C files and thirteen lose all files to the filter.
To audit the selection with raw recursive Git tree responses, put each
untruncated JSON response at the recorded revision in `m001.json`
through `m169.json` and run `python3 -B -m experiments.programs.sample_m DIRECTORY`.
The frozen manifest and ranked lists also have a self-contained check.

## Eligibility

1. Use [L's toolchain and driver](PIPELINE.md), four extraction workers,
   the recorded arguments and archive contents only. Do not build or run
   upstream projects. No project replacement, added header, changed flag
   or per-project fix. Keep missing or uncompilable units in the ledger.
2. Screen both `-O2` with LLVM passes disabled and ordinary `-O2` for
   source-attributed, named, scalar integer functions with a nonliteral
   `lshr`. Take the union of the names. Require byte-identical whole
   module bitcode from the ordinary driver with and without its IR
   diagnostics. Use Before/After dumps of SROA, EarlyCSE, InstCombine,
   SimplifyCFG and Reassociate. Apply the L whole-function, validity,
   LLVM verifier and C API checks to each admitted endpoint.
3. The optimization arm begins after the first recorded SROA and
   requires a supported body with a dynamic logical shift. The primary
   endpoint `driver` is the same symbol in final bitcode. If the name
   disappears, the separate endpoint `last` uses the output of the last
   recorded invocation for this name among the five passes. Never
   substitute this endpoint for a surviving but unsupported definition.
   Exclude unchanged comparisons, signature changes and identical
   lowered queries, recording these losses.
4. The signedness arm admits supported final bodies (`end`) and supported
   first-SROA bodies (`start`), including unchanged functions. In each
   body enumerate every IR `lshr` instruction with a nonliteral second
   operand. Replace just that opcode by `ashr` before lowering. Verify
   the new definition again. The site is an IR instruction, even when
   distinct sites produce the same word computation.
5. Remove units by prior SHA-256 and comparisons by prior directed key.
   For repeated pairs choose the first in order `driver, last, end, start`,
   breaking ties by case ID. Publish the entire decision ledger. No
   sampling by solver, domain or test-set outcome.
6. Before scoring run the source overlap audit against all materialized
   `.c`, `.h`, `.inc` and `.inl` files from A through L. Locate each
   compound statement by Clang syntax-tree offsets. Check file digests,
   identifier occurrence and brace-delimited token sequences, also after
   renaming identifiers and erasing literals. Report a strict subset
   with resolved coordinates and no such match, no old endpoint and no
   old shape. Missing coordinates exclude a record only from this subset.
   Token comparisons are heuristic and do not resolve semantic clones.

## Outcomes and resource limits

For each kind report the denominator, contributing projects and definition
sites. Preserve failures, vacuous/unsupported cases and timeouts. Report
the strict subset separately. Keep the primary and additional routes
distinct. Use three scoring workers except as indicated in the driver
script. Wall limits bound attempts and may affect success across systems.

* **Optimization.** Report dual verification on the L raw, guarded,
  shortened and count-cone routes and their union. Separately try a
  product cut on every pair with exactly one multiplication per side.
  Record both original full-trace transfer routes from L, then on misses
  the fixed product or low-count schedule in `milestone_views.py`.
  Reuse a successful order for guarded and ungated SSA views. Record
  both projection minima, combined minimum, interval for the shared
  minimum, and extra tests in either direction for the particular
  retained sets. Do not treat a nontight interval as a measured optimum.
* **Signedness.** The primary dictionary contains arguments, the
  intercept, reached blocks, live SSA results with their availability,
  and the return. Inactive or invalid SSA results are zero. Also report
  the full lowered dictionary. The domain is all defined source inputs.
  A hit is a lost defined return or a different return. For each view
  record exact minimum size and hit range, plus the minima after adding
  the hit indicator or the target return (zero when undefined), each
  separately. Primary schedules in `measured_sites.py` have 30 seconds
  per proposal and a 150 second start cutoff, with 90 seconds per
  consumer. On failures only use `measured_relaxed.py`, two workers,
  at most 14 trials, 240 second start cutoff, 60 or 100 seconds per
  proposal, and 180 seconds per consumer. Both consumers must verify
  each accepted result, including genuine endpoint suites on the original
  inputs and rejection of damaged controls. An upper bound alone scores
  zero. Unknowns are excluded from claims about zero failures.
* **Independent checks.** For signedness run exact two-language
  model counting with the unchanged `count_models` schedules. Record
  lost definedness, newly defined cases and changed common-domain returns
  separately. For both arms run the existing word diagram / Z3 comparison
  and Alive2 on isolated definitions. Check regenerated LLVM in both
  directions and the three existing round-trip interventions. Use the
  existing Lean automation for optimization claims and indicate any
  use of native evaluation. These are separate measurements.
* Repeat extraction and scoring on the same archived revisions in a
  fresh directory. Compare statements, outcomes, witness and schedule
  hashes separately from timing. Retain the first complete scheduled run
  even if the repetition solves more problems. Report technical failures
  and any necessary changes to the scripts separately.

## Commands

Use the documented Clang 18.1.3, Lean, Z3, Node and Alive2 environment
from L. `EARLY` contains `sourcesA` to `sourcesI`, `JK` contains
`sourcesJ` and `sourcesK`, and `L` contains `sourcesL`.
Set `PYTHON` to the chosen Python executable. The final Alive2 library
argument is optional. Use a fresh `M` directory.

```bash
p=experiments/programs
mkdir -p "$M"
bash "$p/run_milestones.sh" fetch "$M"
bash "$p/run_milestones.sh" extract "$M"
bash "$p/run_milestones.sh" history "$M" "$EARLY" "$JK" "$L"
bash "$p/run_milestones.sh" score "$M" "$ALIVE_TV" "$LIBRARY"
```

Only coordinates, public hashes, numeric results and reproduction code
belong in the released data. Keep archives, definitions, lowered terms,
proof payloads, concrete site inputs and tool logs local.


## Results and subsequent experiments

The public protocol commit was `a0ca54703f7c96c5ec91917fd21d6ea4e6cb2631`.
The [first](holdout-M/first) and [repeat](holdout-M/repeat) directories
record the two runs. None of the three driver comparisons survived the
history rule. Keep this zero in the results. The twenty optimization
pairs all end at an intermediate event before name loss. Thirty separate
families test a sign change in earlier or final functions. A single
intermediate attempt label changed between runs. The [other
analyses](holdout-M/followup) used these results during their design.

* `macro` recovers the four missing coordinates at the macro expansion
  site. A negative overlap count in the original ledger means unknown.
* `bridge` traces back two ordinary final definitions to a supported
  earlier stage inside the unchanged driver run. One starts after
  inlining. The other needs a checked membership switch. `stack` checks the stack
  inputs and separate simplified forms. `domain` counts the legal inputs
  and tests the effect of correcting a contract mismatch. `match`
  studies the early and late traces on a common domain. `point` and
  `literal` preserve two additional controls for one timed-out stack
  comparison, including a remaining timeout.
* `use` checks internal uses at the interprocedural pass boundary.
  `rows` and `axes` use diagram cofactors, restrictions and a change of
  input coordinates for harder cases. The modified caller restriction
  has its own directed key. It cannot repair a failed original score.
* `complete` supplies independently checked counts. `vertical` and
  `addpoints` measure the cost of observing both the target word and
  the failure bit. Numerical rows are indexed by the original case,
  view and statement hash.

To reconstruct the whole release, complete both M trials first, including
the history phase, then create a fresh `OUT`. The pilot reuses L and
checks the exact 101-row exclusion file. One pilot translation unit was
sensitive to the compilation clock. The new replay uses the fixed M clock
and preserves all exclusion keys. Elapsed times, tool limits and raw
compiler metadata can differ by installation. The exporter checks
populations, statement identities and digests and fails on unexpected
drift. The repository provides the published [index](holdout-M/SHA256SUMS).

```bash
mkdir -p "$OUT"
bash experiments/programs/run_milestones_followup.sh \
    "$M" "$REPEAT" "$OUT" "$EARLY" "$JK" "$L" "$ALIVE_TV" "$LIBRARY"
(cd "$OUT/public" && sha256sum -c SHA256SUMS)
```
