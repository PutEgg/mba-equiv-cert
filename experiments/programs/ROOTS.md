# Study N. Retaining complete functions and testing two edits of a shift

## Commit before retrieval

The study unit is a directed comparison of two supported integer
computations, or a family of three edits at one actual LLVM instruction.
We want to measure how much of a compiler pipeline remains testable when
an internal definition would otherwise disappear. We also ask which
minimum test sets detect both a sign change and an unjustified `exact`
flag, how often these edits overlap, and what it costs to guarantee
coverage of all nonempty classes.

The protocol, manifests, history keys, checkers and budgets are deposited
before fetching any N source archive. We saw search results, repository
and tree metadata. There is no third-party blinding. All development
used earlier waves. The ranking is purposive. Repositories can vendor
the same code and different comparisons can share a source function.
Our counts are about this finite study. They do not estimate prevalence,
compiler quality or defect rates in software.

### Development on M

The [M pilot for this study](prior-N.csv) uses all 172 instrumented M
translation units. This run was used for design and debugging, including
the order of variables, the settings of the two rescalings, retraction
onto a nonempty class, diagram compaction and the alternative alias
configuration. It yielded 233 candidate names, 55 supported starts and
3, 3 and 53 complete comparisons formed in the driver, plain and
retention configurations. The two arms without retention supplied no
new selected pair. The selection for development used history before M.
All 131 raw records, including all three edits whenever present, enter
the exclusions for N. There were 17 selected optimization pairs and
28 selected site families. Both views of all 45 were solved during
development. This is training evidence only.

All 35 retained, changed, nonhistorical occurrences including duplicates
in this pilot gave Alive2 errors on the original modules. We observed a
limitation with TBAA metadata. The two alias sensitivity analyses below
each proved 27 of 35. We keep every occurrence and every status for N.

### Candidate list

* Run [sample_n.py](sample_n.py) on the [ranked lists](ranking-M.csv)
  collected for M. Use its explicit 26 strata and both name filters.
  Omit every earlier owner, including empty projects from L and M.
  In stratum and rank order take up to 12 previously unused owners per
  stratum. Retain even those without useful C paths.
* The [catalog](projects-N.csv) has 286 owners at pinned revisions.
  Use the same path and include-directory procedure as L, selecting
  up to 256 C paths per repository by the existing hash rule. From
  12,227 C paths, 9,130 pass the filter and [7,090 are selected](sources-N.json)
  in 259 repositories. Eighteen projects have no C files. Nine more
  have no selected file. To check with fresh metadata put untruncated
  recursive Git tree responses for the pinned commits in `n001.json`
  through `n286.json` and supply the directory to `sample_n`. No ranking
  or live search is needed for the frozen study.
* Use the environment of [L](PIPELINE.md), Clang and opt 18.1.3,
  `-O2`, GNU C11, retained names, line tables, the recorded
  project arguments, `TZ=UTC` and `SOURCE_DATE_EPOCH=1735689600`. Compile
  to IR only. Do not link or run the programs, use their build scripts,
  add dependencies, adjust a failing project or replace a missing file.

## Fixed procedure

1. Scan ordinary driver input IR from Clang with optimization passes
   disabled. Admit project-attributed scalar integer names with at least
   one nonliteral-count `lshr`. This syntactic test does not establish that
   the count varies on reachable calls. For each name select the first
   supported acyclic definition still containing such a shift after
   `mem2reg`, `sroa` or `sroa,simplifycfg` in that order, each applied
   to the same raw module and followed by `instnamer`. Use the existing
   L checks including LLVM verification, a C API cross-read and the same
   guarded lowering and isolated no-poison argument/return contract.
   Report the name and source losses, including unsupported inputs.
2. Record the final same-name definition in three configurations.
   `driver` uses ordinary Clang, `plain` uses `opt -passes='default<O2>'`
   on the raw IR, and `kept` uses the identical opt invocation after
   appending one [`llvm.used`](https://releases.llvm.org/18.1.8/docs/LangRef.html#the-llvm-used-global-variable)
   listing all candidate names in that translation unit. Skip the last
   arm if this global already exists. No body or linkage is edited. This
   intervention can affect optimization in addition to name survival.
   Only `driver` is the ordinary driver run. Count survival, readability
   and pair formation at the same coordinates, before deduplication.
   Report paired changes in survival and eligibility between `plain`
   and `kept` on common successful compilations.
3. Also examine supported driver-final definitions and supported starts,
   including unchanged bodies. For every unflagged dynamic `lshr` form
   three single-site controls, `ashr`, `lshr exact` and `ashr exact`.
   Verify and lower all four definitions. An already exact instruction
   is ineligible. Keep dead or masked changes if they form a complete
   family. Never interpret a control as an observed compiler change.
4. Drop previously seen translation-unit hashes, unchanged optimization
   pairs and prior directed comparisons. In the edit arm reject any family
   with a historical directed comparison. Deduplicate by ordered pair
   for optimization and ordered triple of directed keys for edits, in
   order `driver,plain,kept,final,initial` and then by case ID. Keep the
   representative link, every reason and the endpoint and shape flags.
   [roots.history](roots.py) supplies 20,264 unit, 1,222 endpoint,
   1,047 shape and 9,183 directed keys, accounting for variation of
   historical formats. A new key can still represent familiar work.
5. Before scoring, apply [stage_history](stage_history.py) to all selected
   records against the materialized C and header files of A through M.
   Include the expansion-site recovery developed after M. Count only
   positive matches. Report a stricter subset with known body, no
   matching translation unit or defining file, exact or normalized
   body tokens (also with literal erasure), old side or old form.
   Count prior symbol occurrences separately. Also report distinct
   contributing projects and definition sites, and matching bodies
   within the new sample. No after-the-fact exclusions from primary rates.

## Outcomes

* **Full module.** For every kept or duplicate optimization occurrence
  check refinement from the entire matching stack-containing input
  module to the actual final module with Alive2 `--func` and the real
  symbol. The unmodified modules for the selected configuration are
  primary. As separate controls remove only TBAA attachments, and
  recompile with `-fno-strict-aliasing`. Score the latter only after
  reproducing both isolated definitions byte for byte and the same
  directed comparison. Count mismatches, missing definitions and
  timeouts explicitly. These runs target one function per module pair.
* **Optimization.** Use the selected, distinct comparisons. Run the
  existing [M](MILESTONES.md) optimization routes unchanged. Record Z3,
  Alive2 on the isolated definitions, Lean (identify native evaluation)
  and five regeneration checks for each endpoint. Use the new
  [suite calculation](root_suites.py) on every pair in two views.
  Require identical nonempty domains and equal returns, actual minimum
  source, target and joint sets, both extra-test counts for those sets
  and bounds on the smallest set serving both views of a pair. Call
  a shared minimum exact only when its bounds coincide. Report the
  number verified, the intersection with the older methods and the
  number of tight bounds. An isolated proof does not verify the stack
  or the optimization context.
* **Edits.** Use every selected site family. On source-defined inputs
  a hit means lost definedness or a different return. Count all four
  classes of sign and exact hits, including their overlap, and count
  signed losses. Check the exact-only output, the intersection domain
  of the double edit and agreement with the signed variant there.
  Record all sixteen quotient ranks, the number of attainable hit
  pairs and four-class histograms among minimum sets, the maximum
  smaller marginal, the excess for one covering suite and the minimum
  increase to force every minimum suite to cover all realized classes.
  Also record costs of plain error flags and high-bit class markers.
  Require concrete balanced and covering sets, matching Python and
  JavaScript results, and rejection of both damaged tests in each
  checker. Run Alive2 on each edit, ten Z3 satisfiability queries per
  site (20 s each) and one Lean relation check (180 s process limit).
  Report any inconclusive checks. Alive2 results refer to refinement.
* **Common settings.** The primary view includes arguments, intercept,
  guard/validity bits, reached and defined SSA observations and return.
  Repeat with all lowered intermediates. For the two new searches use
  [the fixed schedule](profile_study.py), two workers, at most 12
  distinct proposals per case and view, a 240 s start cutoff, a 90 s
  alarm per proposal and 360 s per consumer batch. Each batch includes
  two damaged controls. Retain all unresolved records. For whole modules
  and isolated edits use `--fail-src-ub`, 10 s SMT and 90 s process
  budgets. The drivers record elapsed time. A start cutoff is not a
  hard bound on total elapsed time.
* **Replication.** Archive the first complete run and repeat extraction,
  history and scoring from the same sources in a fresh directory.
  Compare IDs, decisions, numerical answers, failed attempts and proof
  digests separately from timings. Keep the first outcomes. Disclose
  any execution repairs, additional checks and follow-ups separately.

## Reproduction

Run from the repository root with the same tools as M. `EARLY` holds
`sourcesA` through `sourcesI` and `JK` holds `sourcesJ` and `sourcesK`.
Use complete L and M runs in their own directories. Set `PYTHON` to
the chosen interpreter and put Lean and Node on `PATH`. The library path
for Alive2 can be empty. The pilot uses only M archives.

```bash
p=experiments/programs
mkdir -p "$DEV" "$N" "$REPEAT"
bash "$p/run_roots.sh" development "$DEV" "$M"
bash "$p/run_roots.sh" score "$DEV" "$ALIVE_TV" "$LIBRARY" "$M"
bash "$p/run_roots.sh" fetch "$N"
cp -a "$N/sourcesN" "$REPEAT/"
for study in "$N" "$REPEAT"; do
    bash "$p/run_roots.sh" extract "$study"
    bash "$p/run_roots.sh" history "$study" "$EARLY" "$JK" "$L" "$M"
    bash "$p/run_roots.sh" score "$study" "$ALIVE_TV" "$LIBRARY"
done
```

Only public source coordinates, hashes, numeric results, categorical
statuses and reproduction code are released. Keep all input archives,
LLVM modules, graphs, test points, payloads, logs and generated
theorem files in private study directories.

## Clarification after the freeze

The abbreviated flag list originally showed `-fwrapv` from the common
prefix. Every project in L, M and N has a later `-fno-wrapv` in its
frozen argument list. The latter takes effect. No compilation command
or score was changed. See `roots.arguments` and `sample_l.entry`.

## Outcome and post-study replay

The prospective version was [af41453](https://github.com/PutEgg/mba-equiv-cert/commit/af41453d28c2a21c1b38e2dfa738323a441ee66d).
Remote verification preceded the first archive request on 31 December
2026 (02:38:34 and 02:38:58 UTC respectively). Connection failures
were retried at the same revisions. The first run completed at 03:00:08
and the fresh run at 03:14:05 UTC. The [export](holdout-N/) has no
non-timing field changes across the two studies. The development
tables cover M only. Details of the runs follow.

* Of 7,090 units, 3,300 produced raw IR. There were 240 names in 115
  units and 27 supported starts. At the same coordinates the plain
  optimizer preserved 111 names and formed six comparisons. With
  `llvm.used` these counts were 238 and 24. The ordinary driver formed
  six. The distinct selected set comprises two driver and four retained
  comparisons. Both driver examples have historical body matches.
* All twelve suite checks on these six pairs passed. There were 15
  module occurrences including duplicates. The original modules gave
  15 Alive2 errors. Both alias sensitivities gave 15 proofs. All 15
  unflagged edit sites passed the independent union checks, with native
  evaluation in Lean. Profiles were verified for 11/15 guarded and
  10/15 full cases under the frozen schedules.
* [Supplementary data](holdout-N/followup/) cover only later analyses.
  `stack_guard` checks direct private scalar slots against LLVM's C API.
  It leaves the driver or optimizer output unchanged and strips only
  the selected definition's source-side TBAA access tags. Alive2
  proved 15/15 and detected 15/15 inverted returns. This relies on the
  stack-access filter. It is separate from the unmodified source runs.
* `profile_extension` revisits the nine unresolved records. One uses
  a new order, two use source-domain retraction before classification,
  and six use integer quotient and remainder boxes. Each record passed
  two consumers and four damaged controls. No score was overwritten.
* `distances` replays one legal input for each attainable distance and
  asks Lean to exclude all others. Across 15 source edit sites it
  witnesses 616 of 704 distance choices. Across both endpoints of six
  optimizations it witnesses 460 of 576 choices at 11 positions.
  All 26 upper bounds closed, 16 with native evaluation. Each position
  has at least eight attainable distances. These groups can overlap.

To reproduce this follow-up, set `POST` and `OUT` to fresh locations.
Use a full development run in `DEV` and the same variables as above.

```bash
run() { "${PYTHON:-python3}" -B -O -m "experiments.programs.$1" "${@:2}"; }
mkdir -p "$POST"
run stack_guard "$N/roots" "$POST/stack" "$ALIVE_TV" --library "$LIBRARY" --jobs 1
run profile_extension "$N/roots" "$POST/extra" --jobs 2
run distances "$N/roots/sites" "$POST/counts/sites" --edits --jobs 2
run distances "$N/roots/optim" "$POST/counts/optim" --jobs 2
run root_release "$N" "$REPEAT" "$DEV" "$POST/stack" "$POST/extra" "$OUT" \
    --distances "$POST/counts"
```

[Study O](ORDINARY.md) uses additional owners and the ordinary driver only.
