# External replication on the LLVM test suite (H)

This is a separate, author-operated evaluation after the seven repository
holdouts. The six changed complete queries in VII were all single-block
comparisons against a local pass sequence. A later low-word rule checked
the one pair unresolved by the two standalone consumers. The exact
one-word extension was developed on all 192 signedness controls in VI and
VII. It increased the optimum by one on 48 and 66 cases respectively.
The failure-bit procedure in VII gave 95 certified optima and increased
all 48 nonequivalent cases by one. None of these numbers is an H result.

## Freeze before acquisition

Use the public LLVM test suite at revision
`3459fcc92182642b087a0c224654e4094fe8cc31`. LLVM maintains the collection.
The operator selected application and benchmark directories by path metadata,
with a focus on numerical computation, programming languages, compression
and multimedia. There is no independent blinder. We have seen repository
and file metadata only. This is a fixed subset of C sources, not a standard
LLVM performance run. Do not execute any upstream scripts, builds or tests.
Fetch after the public freeze, without replacing any files or failed units.

* `sources-H.json` has 70 patterns. The 1,269 distinct C filenames sorted
  lexically, each followed by LF, have SHA-256
  `61832aa85d7ebadf53f4965948b99b4f0a88ae174f99148e3310925efbb0a99c`.
* Use the pins in `suite.FIXED` and the prior keys of VII. Additionally
  exclude all distinct candidates of VII by stratum using `prior-H.csv`,
  492 sign and six path keys. Different fingerprints can share an algorithm,
  source ancestry or spelling. Report the number of contributing directories.
* Apply the Clang 18.1.3 settings of VII with `-fno-wrapv` last to restore
  normal signed overflow semantics. The manifest also allows old implicit
  declarations and implicit int. No forced retention, address roots or
  inclusion of headers as compilation units. Keep every outcome. Use
  four workers throughout.

## Complete functions

Measure the yield and the number of successful two-consumer proofs for the
ordinary driver and the local pass pipeline separately. Require a nonliteral
logical right shift on the source, the same acyclic fragment and C API checks
as in VII, and distinct changed graphs and lowered queries. Prefer the driver
over local passes. Record all new directed queries, including failures.
Count multi-block source functions separately. If there are no eligible
comparisons give counts only. A second compilation with `-fno-inline` on
both sides is a sensitivity analysis. It may share queries with the first
compilation. Count overlaps and keep the two populations separate.

Follow VII's first diagram pass, independent SMT, Lean and Alive2 checks
and second pass on misses. On those same first-pass misses also try
word normalization with the post-VII projection rules. Both consumers must
accept the same claim. These are the only methods admitted to the score.
Use VII's resource limits, including 60 s of search for each second-pass
method. Changes or additional attempts outside this protocol are follow-ups.

## Signedness and one additional word

Use ordinary optimized definitions only, with no inlining override.
Apply the signedness change of VI and VII, choosing whole functions before
same-block slices, then multiple count dependencies and VI's hash order.
Take up to 96 distinct new controls from this single archive, without a
per-directory cap. Record coverage and concentration by top-level program
or benchmark family (the third path component). Do not replace rejected
or incomplete sets. Retain VII's typed comparisons, minimum search and
failure-bit evaluation without a fallback for an unproved source basis.

The additional endpoint measures how many selected sources admit a
certified minimum after appending the actual arithmetic shift result,
with zero extension to the maximum width. Require a verified triangular
source basis, at most one additional legal input in the final set, and
a universally checked last-coordinate congruence. The routine may
replace its current extra point while the log size increases. Each SMT
proposal query gets 5 s. Lean receives a 20 s tactic and 75 s process
limit. Never infer coverage from the absence of a proposed point.
Report the number verified over *all* selected controls, the number
requiring one more point, and the sum of minimum sizes before and after
over the common verified subset. Do not equate the word extension with
the failure-bit extension or count controls as compiler transformations.

## Commands

Use the earlier numerical ledgers in `study` from the associated results
release. Use the same LLVM and Alive2 binaries as in VII.

```sh
p=experiments/programs
python3 -B -m experiments.programs.fetch "$p/sources-H.json" "$d/sourcesH"
bash "$p/run_suite.sh" "$d" "$study" "$tv" "$lib"
```
