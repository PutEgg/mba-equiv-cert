# Study O. Ordinary Clang and the meaning of a shift result

## Frozen before source retrieval

The primary questions are how often our previous complete-function
checks transfer to ordinary driver output, how many variable logical
right shifts genuinely take multiple distances on defined executions,
and whether agreement of concrete return domains hides a one-way
refinement. We also test the two simultaneous interventions of
[Study N](ROOTS.md) at positions in these comparisons. The study has
no minimum yield. Report zeroes, censored searches and failures.

### Selection and development

The ranking uses GitHub repository search. We recorded up to 70 results
per query by decreasing star count for 60 phrases about bit processing,
codecs, image and audio processing, numerical libraries, interpreters and
games. The search suffix was `in:name,description language:C fork:false
archived:false size:8..12000 stars:>=1`. The [1,722 recorded entries](ranking-O.csv)
represent 1,627 distinct repository names. Use the recorded order. Search
results can change. [sample_o.py](sample_o.py) omits twelve strata, filters
repository names and takes at most 24 new owners per remaining stratum.
It excludes owners in the pilot and A through N, including the catalogues
of L, M and N. A new owner does not imply a new codebase.

Of [531 selected owners](projects-O.csv), 45 repositories have no C path
and 22 more have no selected file. The L procedure takes 7,713 files
from 10,034 eligible paths among 12,508 C paths, in [464 pinned
repositories](sources-O.json). We saw search, commit and tree metadata
before the freeze. We did not take an O source archive or score any O
program before publishing the protocol. This is a prospective convenience
sample without third-party blinding. Check the selection offline by
passing untruncated recursive Git tree responses from `o001.json` through
`o531.json` at the listed revisions to `sample_o`.

Development used the 7,090 units of N. The broader screen identified 611
candidate names and formed 12 comparisons. It chose ten under the history
available before N. Six of the ten had variable logical right shifts only
at the end. Two more had the same lowered function at both ends. The
ten yielded 13 edit opportunities and ten distinct selected families.
The two suite views and the two edit views each yielded 20 verified
records. Alive2 proved 10/10 forward but 8/10 reverse on unedited full
modules at the admitted SSA stage. Two examples returned poison in place
of an earlier branch on poison, with the same domain of concrete results.
This motivated the new outcome census. [Development data](holdout-O/development/)
are separate. The [12 comparisons](prior-O.csv) and [13 families](prior-O-sites.csv)
all enter the history, together with the ledger for N. Before O this
gives 26,844 translation-unit digests, 1,315 endpoint digests, 1,136
shape digests and 9,264 directed keys.

### Extraction and denominators

1. Use the versions and project compilation procedure of L and N with
   Clang and opt 18.1.3, GNU C11, `-O2`, named SSA values, line tables,
   `SOURCE_DATE_EPOCH=1735689600` and `TZ=UTC`. The final project flag
   `-fno-wrapv` takes precedence over the common prefix. Do not run
   projects or build scripts, link, add headers, patch a source file,
   request extra name retention or replace failed projects. Use the
   unmodified driver invocation for the target. Obtain the raw module
   using the same flags with `-Xclang -disable-llvm-passes`. Attempt
   both on every unit regardless of the earlier result.
2. Look for an integer return and a syntactic nonliteral `lshr` in
   either module under the project-origin test of [stages.py](stages.py).
   Report missing input definitions. Use the first checked front in
   `mem2reg`, `sroa`, `sroa,simplifycfg` order, each followed by
   `instnamer` on the raw module, with the original scalar/acyclic,
   printed-IR and LLVM C API checks. Require a shift there or a final
   candidate. Require the final same-name body to pass the checks,
   the same integer signature, and a variable `lshr` at either checked end.
   Report shifts on the source only, target only and both, plus the
   distribution across front passes. Keep every exclusion in the counts.
3. Exclude a historical translation unit or prior directed key. Deduplicate
   by directed key in case-ID order. Keep one representative. Report
   changed comparisons as the primary set and identities as a separate
   control stratum. State explicitly when pooling these strata. Give
   results before and after the strict filter of N over materialized C,
   header and inline files of A through N, using expansion-site recovery.
   Strict requires a recovered body, no matching unit or defining file,
   exact, renamed or literal-erased body, old endpoint or old shape.
   Report name matches separately and repeat the count excluding names.
   Report collisions between new bodies, locations and repositories.
   A missing position cannot qualify as strict.
4. Use [driver_sites.py](driver_sites.py) on every selected pair at
   both ends. Count all sites including those already exact. For each
   eligible unflagged variable `lshr` form the signed, exact and double
   edits of N. Reject a family if any of its three directed keys was seen
   in the history. Deduplicate by the ordered triple with final before
   initial and then in case-ID order. Attach each opportunity to its
   parent. Controls from the same function or both ends are dependent.
   Never infer an optimization defect from a deliberate intervention.

### Outcomes

* **Unedited modules.** On every kept or duplicate occurrence, use
  Alive2 on the full modules with the actual name, in both directions
  from the chosen SSA stage to the ordinary driver. Also check the
  unedited raw stack module to that same final output. Preserve all
  attributes. Require byte-matched isolated definitions and the recorded
  comparison when rebuilding. Alive2 selects one function. A reverse
  failure need not invalidate a forward refinement.
* **Sensitivity.** Use the two alias controls from N, and the narrower
  [stack check](stack_guard.py) from the N follow-up. The latter retains
  the unedited final module, admits only private, directly addressed
  integer slots checked by the text and C API views and strips only
  existing source-side TBAA attachments inside the selected function.
  Also invert all returns of the target as a negative control. Refusals
  stay in the denominator. Use `--fail-src-ub` and the 10 s SMT and
  90 s process limits throughout this module comparison.
* **Scalar outcomes.** On concrete integer inputs use two masks at each
  end. The domain of a concrete return is the existing validity mask.
  The domain of a reached return is the union of return-block guards.
  If the return requires `noundef`, restrict the latter to the former.
  Count all nine combinations of immediate UB, poison return and
  concrete return, splitting the last cell by equality. Compare the
  implied forward and reverse orders with the full-module decisions
  separately. This abstraction omits memory and other calling context.
  Require two independent counters and two negative controls per
  counter. Also check nonemptiness with ten QF_BV queries (10 s each).
  Record unknowns. Use the four count-priority orders per side, removing
  duplicates, at split zero then three (capped at the input length).
  Use at most 12 schedules, a 240 s start cutoff after the SMT phase,
  a 90 s proposal alarm and 360 s per replay batch.
* **Distances.** At each syntactic position on each selected endpoint,
  test every shift distance in range. Require a defined return, block
  entry and defined result of that shift. Record concrete witnesses
  using Z3 (5 s per query), replay each with the integer interpreter
  and have Lean check the upper bound including unknowns (45 s tactic,
  180 s process). Count a site as varying only on two or more distinct
  witnesses. Distinguish exact coverage, unresolved bounds and native
  evaluation. These are model inputs, not observed calls.
* **Suites and edits.** Use the isolated optimization and suite procedures
  of N on every selected pair. Use the N reference and profile schedules
  on the selected edits, with a second separate schedule for unresolved
  profiles only. The latter first tries the recipe of
  [profile_extension.py](profile_extension.py) when applicable, then
  domain retraction with the four count-priority orders. Both stages use
  the N budgets independently. Report their incremental yields. Keep all
  failures. Report the two views separately. None of the new auxiliary
  module, distance or outcome checks is a selection criterion.

### Reproduction

Start in the repository root with the tools of [N](ROOTS.md). Supply
the same `EARLY`, `JK`, `L`, `M` and `N` directories, the Alive2 path and
its library directory. Use fresh paths for the pilot, first run, repeat
and export. Keep private inputs and generated proofs outside Git.

```bash
p=experiments/programs
mkdir -p "$PILOT" "$FIRST" "$REPEAT"
bash "$p/run_ordinary.sh" development "$PILOT" "$N"
bash "$p/run_roots.sh" ordinary "$PILOT" "$ALIVE_TV" "$LIBRARY" "$N"
bash "$p/run_ordinary.sh" fetch "$FIRST"
cp -a "$FIRST/sourcesO" "$REPEAT/"
for study in "$FIRST" "$REPEAT"; do
    bash "$p/run_ordinary.sh" extract "$study"
    bash "$p/run_ordinary.sh" history "$study" "$EARLY" "$JK" "$L" "$M" "$N"
    bash "$p/run_roots.sh" ordinary "$study" "$ALIVE_TV" "$LIBRARY"
done
"${PYTHON:-python3}" -B -O -m experiments.programs.driver_release \
    "$PILOT" "$OUT" --studies "$FIRST" "$REPEAT"
```

Repeat the full extraction, history comparison and scoring on identical
archives. Compare every released field except elapsed times. Report any
differences and keep the first outcomes. Retry only retrieval or execution
failures on identical inputs. Do not alter limits or select later successes.

## Recorded results and subsequent analyses

The [public freeze](https://github.com/PutEgg/mba-equiv-cert/commit/70cbbae0b660cef2b4daf6f738349cd41d0e63bc)
was checked at 06:52:17 UTC on 31 December 2026. Archive acquisition
started at 06:52:33 UTC. Transient transport and redundant download
attempts used the same revisions and URLs. Both runs used the same 464
verified archive contents. The first historical comparison was paused
and resumed before scoring. The first score completed at 07:12:18 UTC.
A [fresh extraction and score](holdout-O/repeat/) finished at 07:21:10 UTC.

The [first run](holdout-O/first/) has 4,330 compiled units of 7,713 and
1,980 candidate names. Of 22 formed comparisons one matches an earlier
translation unit and six match earlier directed keys. All fifteen retained
comparisons changed, ten with a variable logical shift only at the end.
Twelve survive the strict file, body and endpoint screen. Eleven also
avoid earlier names. All twenty positions admit multiple legal distances.
A prior family removes one of the twenty edit opportunities.

The [ten repeat differences](holdout-O/differences.csv) concern one full
transfer proof and dependent records for `mulh_small`. The first run
exhausted four proposal alarms before succeeding with a one-bit split.
The repeat succeeded immediately. Plans, attempt history, proof sizes
and digests can differ even with identical numerical conclusions.
All non-timing fields of the selected populations, outcomes, dedicated
suite results and controlled profiles agree. See the [follow-up](SUPPLEMENT.md)
for the different contracts and additional analyses.
