# Wave D. Retention, minimum sets and a separate single-count study

Freeze the manifest of 16 additional public repositories, the definitions
below and the implementation in this commit, before acquiring these
archives. Only project, Git revision and file-name metadata have been used
for selection. This is a prospective one-operator holdout. Related code,
contributors, and bundled dependencies may recur. No external blinding,
probability sampling, or claim about arbitrary programs is intended.

## Results available before D

Wave C was frozen in `187cd12992e8670ecb480a2c978abb865ededd43`.
Its normal acquisition began at 13:43 UTC on 30 December 2026. The
candidate ledger SHA-256 is
`fbed40484ba833dd8b51548eaed1aa82c2b68f9d250f40f58b74cbe3447c01cf`.
The precision arm proved all 1,106 retained returns, including 12 full
definitions and 174 pairs containing IR logical right shift, and all
525 flags. It refuted 172 mutations, proved one equivalent and left one
unknown. A subsequent solver witness resolves the unknown. The registered
two-pass Lean audit succeeded on all 12 complete definitions.

Development after C included direct-driver comparisons, minimum-set
construction, and dynamic-count extraction. These developments have no
prospective status on A, B or C. A rerun on the three primary source-side
logical-shift strata produced independently checked minimum test sets for
532 of 532 full lowered source dictionaries. Initial deterministic seeds,
a 32-word cap and the scalar portfolio alone gave 495. The variant with
extra probes and a 64-word cap gave 502. The final version also changes
the generating rows, eliminates low arithmetic digits and can request
counterexamples. The additional small finite checks are in `audit_minimum.py`.

The runtime-count pilot returned no changed cases. The runtime candidate
ledgers for A (912), B (86), and C (43) have respective SHA-256 digests

* `4e572c56f000ee1fd7a894e190f8d304f77ac5ef6dff3bfb77301fffd60c7d7f`
* `84aff721f7e52ed87329b7ad9854c1ce6585234294e75e59822e0fbc9295924d`
* `9b21c1712eae38beacbd3a96d0065b0e8e6e42af66fcae6999f3f75643179d6b`

Of these candidates 60 pairs were retained, one whole and 59 isolated.
Splitting the runtime count checked all 2,464 count values and 320 guards
and refuted all 60 mutants. The direct symbolic comparison established
59 values and left one unresolved under its limit.

## Literal-count study

Apply [protocol C](PROTOCOL-C.md) with the following predeclared differences.

* Use `sources-D.json` and `retain.py`. The configuration substitutes
  include integer typedefs and compile-time switches. Compare changed
  complete bodies with `default<O2>` after adding one externally visible
  constant LLVM array pointing at every admitted nonempty original
  function in the module. This retention device changes address exposure.
  It leaves the individual source bodies unedited. Use the same approach
  in the natural-width audit. The slice pipeline is unchanged. Report
  failed units and empty yields without replacements.
* Exclude all earlier literal candidate pairs including both recoveries
  and C. Use the existing ranking and quotas. Keep the same primary
  endpoint (value certificate under `shiftcert.precision`), joint and
  stratified endpoints, controls and comparison arms, budgets, dual replay
  and Lean direct and algebraic attempts. Count a failed attempt as such.
  No rescue pass contributes to these outcomes.
* Also measure **both** the initial (`affine.py`) and final
  (`affine.py --eliminate`) minimum-set algorithms on every retained
  source-side IR `lshr`, including complete functions. The dictionary
  consists of the free input words followed by all distinct syntactic
  nonleaf subterms of the lowered source return, sorted by fully
  parenthesized text. Include the return itself. The intercept is extra.
  Count the number of successful lists over *all* selected cases, keeping
  size exceptions (limits 32 and 64 respectively), timeouts and unknowns.
  Both methods get 10.15 s wall time per list for construction including
  inline Python validation, and 4 GiB of address space. Independent Node.js
  replay is external. All certificates must pass both consumers. The final
  method may request Bitwuzla models (1.5 s solver limit per call within
  the total). No solver verdict can discharge a proof obligation. Record
  cardinalities and binary ranks among successes separately. Sampled
  columns and failures never determine eligibility for this endpoint.

## Runtime-count study

Use the same units, with a separate selection and denominator. Use
`runtime.py` to find single-block integer functions with a common runtime
shift operand bound to one parameter, requiring a dynamic logical right
shift. Use the address retention array for this stratum. In remaining
functions find maximal single-block, same-width binary cones with a
dynamic logical right shift on a data path. Cut all occurrences of
their single SSA count at the boundary. Keep 2–40 operations and 1–8
inputs, widths 8, 16, 32 or 64, erasing the source flags as in A. Optimize
once at `default<O2>` **before** specializing. Require changed canonical
return trees and the shared output whitelist extended to admit runtime
shifts. Rank and deduplicate as in A using the directed serialized
instruction pair with its flags and count position. Exclude all the prior
runtime ledgers, and cap at 128 slices per project. Syntactic duplicates
under other representations may remain.

Test every k with 0 ≤ k < count-operand bit width. The statement assumes
this domain. Substitute the same k for every use of the parameter on both
sides. Fold data-independent counts needed by the optimized side. If the
count remains data dependent or becomes invalid, retain the entire group
as unresolved. For each k check specialization and both lowerings with
the IR interpreter on eight fixed inputs. Any inconsistency is an error.
A value success requires all k. Joint success also requires every flag on
both sides at every k. Change only the first source-side dynamic logical
right shift to use k+1 modulo its width, leaving the other occurrences at
k. A refutation needs one verified counterexample. Equivalence needs the
entire range.

Run `runtime_check.py` with separate 10.15 s wall budgets for the entire
value family, guard family and control family of one pair, 4 GiB per
worker. Preprocessing and two external replays are outside those budgets.
For the comparator use `runtime_z3.py` on the unspecialized, typed data
with one symbolic count and its range assumption. Set 10 s per Z3 query
for each family. Its guard check includes the validity of the target
shift counts. Retain disagreements, timeouts and unknowns. These are
coverage comparisons. Execution times measure different scopes.

## Commands

Continue from C, with the public source directories kept locally.
Configuration for earlier waves and D uses distinct include paths. Use a
fresh `sources-D` folder for the D projects and their headers.

```sh
p=experiments/programs
python3 -O -m experiments.programs.audit_minimum
python3 -m experiments.programs.fetch "$p/sources-D.json" "$d/sources-D"
python3 -m experiments.programs.retain configure "$d/sources-D"
python3 -m experiments.programs.retain extract "$p/sources-D.json" "$d/sources-D" "$d/D" \
  --exclude "$d/pilot/ledger.jsonl" --exclude "$d/A/ledger.jsonl" --exclude "$d/recovery/ledger.jsonl" \
  --exclude "$d/B/ledger.jsonl" --exclude "$d/recovery-B/ledger.jsonl" --exclude "$d/C/ledger.jsonl"
python3 -m experiments.programs.run "$d/D/inputs.jsonl" "$d/measure-D" \
  --native experiments/bitwright/target/release/compare-mba --jobs 6
python3 -m experiments.programs.extend "$d/D/inputs.jsonl" "$d/plus-D" --jobs 6
python3 -m experiments.programs.extend "$d/D/inputs.jsonl" "$d/precision-D" --precision --jobs 6
python3 -O -m experiments.programs.links "$d/D/inputs.jsonl" "$d/plus-D" "$d/links-D.jsonl"
python3 -m experiments.programs.retain typed "$p/sources-D.json" "$d/sources-D" \
  "$d/D/ledger.jsonl" "$d/direct-D"
python3 -m experiments.programs.retain typed "$p/sources-D.json" "$d/sources-D" \
  "$d/D/ledger.jsonl" "$d/algebraic-D" --retry "$d/direct-D"
python3 -B -O -m experiments.programs.affine --labels D "$d/D/inputs.jsonl" "$d/initial-D.csv"
python3 -B -O -m experiments.programs.affine --labels D "$d/D/inputs.jsonl" "$d/full-D.csv" --eliminate
prior=()
for w in pilot A B C D; do
  src="$d/sources"
  if [ "$w" = D ]; then src="$d/sources-D"; fi
  python3 -m experiments.programs.runtime "$p/sources-$w.json" "$src" "$d/runtime-$w" "${prior[@]}"
  prior+=(--exclude "$d/runtime-$w/ledger.jsonl")
  if [ "$w" != pilot ]; then
    python3 -B -O -m experiments.programs.runtime_check "$d/runtime-$w/inputs.jsonl" "$d/split-$w"
    python3 -B -O -m experiments.programs.runtime_z3 "$d/runtime-$w/inputs.jsonl" "$d/runtime-$w/z3.jsonl"
  fi
done
```

Generated IR, proof text, compiler diagnostics, source payloads, Lean goals,
solver models and program expressions remain local. Public tables record
coordinates, digests and numerical outcomes. Any changes after looking at
D must be reported separately.
