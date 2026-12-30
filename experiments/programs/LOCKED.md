# Independent test of guarded shifts and local trace proofs

## Status at the freeze

The algorithms were developed on earlier projects and on a portion of
the LLVM test suite. In a retrospective replay on 307 signedness controls,
global plans passed both consumers on 233 and local plans on 300. They
were complementary. Their union covered 306, with one further manually
chosen cut. Five of the six global-only successes came from the last
19 complete functions. We now lock a deployment test of both procedures,
before fetching either new pool. The manual cut and the earlier per-case
Lean hints are outside this test.

This is an author-run prospective evaluation. The author chooses the
repositories and paths by metadata, publishes the selection and methods,
then downloads the archives and runs the protocol. There is no third-party
blinder. A dry run on I corrected a proposal logger that accumulated
intermediate row sizes instead of retaining the last one. The design is purposive, with no population sampling claim.

## Pools

* **J** uses 27 new repositories in numerical computation, media,
  data compression, emulation and board-game engines. None was used as a
  project in the pilot or A–I. The registry `sources-J.json` has digest
  `60a898cdcf6fc335d796d888d3c61cedee624621da16ddb2786c37598f8856e4`.
  There are 1,893 designated C files. The LF-terminated project/file list
  in manifest order with filenames sorted within project has SHA-256
  `181c91cfaae816a9e250410104b776c2febad35b1da3d121020502dc0ae90974`.
* **K** uses the independently maintained GCC 14.2.0 C torture tests at
  [04696df0](https://github.com/gcc-mirror/gcc/tree/04696df09633baf97cdbbdd6e9929b9d472161d3/gcc/testsuite/gcc.c-torture).
  We take the direct `.c` children of `compile` (1,978) and `execute`
  (1,656). The names refer to upstream directories. We compile with
  Clang, without reading the harness directives or running the programs.
  The manifest hash is
  `5692786ba18c195fc4f8c5e3ce9213cc2dc5a780b7884cb13dee02b09e6dcde6`.
  The same file-list digest for the 3,634 units is
  `55c87661b55e139663dc5bb23bdd10dafe60097584b3d966d4cb4f4010e59829`.
  These are compiler tests. Report them separately from application code.

File loss, compilation failure and ineligibility are outcomes. No substitute
projects. Use the I toolchain and exactly the flags in these manifests and
`whole.FLAGS`, including `-O2` and a final `-fno-wrapv`. Four workers for
selection. No forced emission or retention wrapper. Never build an
upstream project, execute an upstream program or run repository hooks.

## Earlier queries and selection

Before the study, `prior-J.csv` contains 73 directed keys for earlier
acyclic comparisons and I control candidates, plus 1,347 older signedness
keys that include a parameter number in their serialization. Its SHA-256
is `87cc8c9bbc14df9528bd437ff175673d7bba55c18e2700a095f8eab85043e982`.
`registry.py` regenerates it using the numerical release through I.
These checks exclude repeated typed queries. They do not prove that
different code is independently authored.

1. Use `path_study` on the two pools together, exactly as in I. Compare
   eligible early functions with their ordinary optimized implementations
   and also with the prescribed local pass sequence. Exclude earlier
   `paths` keys and prefer an ordinary driver comparison on an exact
   duplicate. Keep the pool of origin of the selected occurrence.
2. Independently use `bodies.process` to change the first nonliteral
   `lshr` of a complete eligible early or optimized definition to `ashr`.
   Retain the CFG, flags and all other operations. Require one dynamic
   substitution after lowering, at most 48 operations including the
   marker, and no earlier query under either serialization. Search
   parameter numbers -2 through 12 for the older form. Deduplicate
   controls across both new pools, J first, with a cap of 96 per pool.
   Within a pool prefer early, then multi-block, then the `body-v2` hash
   of the directed query and the location digest. Generic test names
   such as `foo` may recur. Do not screen by spelling.
3. Materialize both selections before running any prover. No arithmetic
   slices participate. Record repeated or over-budget entries and the
   unit-level counts including failures. Keep any overlap between the
   two selections visible.

## Endpoints

For each pool count eligible definitions, distinct selected optimization
comparisons by track and multi-block sources. Use the strict comparison
contract of `verify_barrel`. Apply the same series of up to eight diagram
orders and prefix splits from `count_models.schedules` to each of three
strategies. In order, these use raw return words, words restricted to
the legal source domain, and restricted words with shortened barrel
counts. The third keeps all full-count checks. For each strategy admit
a new attempt before 120 seconds, stopping at first joint acceptance.
Give each language 25 seconds per attempt in a fresh process. Report
first-attempt and cumulative acceptances under each strategy. Also
report the I pipeline, Lean, Z3 and forward Alive2 results separately.
Do not infer inequivalence from an unsuccessful proof search.

For the signedness selection report all controls, including empty,
unknown or failed cases. Count comparisons with a different return or a
loss of definedness, and those with a live source and a proof of
refinement. Cross-check with Alive2 on the isolated original bodies.
Attempt independent exact model counts on the totalized queries as in I.
For both selections check translation by running Alive2 in both directions
on each isolated side versus its re-emission. Keep the output, guard and
erasure controls and all losses. Use the I Alive2 executable and limits.

The main signedness endpoint is the number of selected controls for
which **both standalone consumers** verify the source minimum, the
minimum after appending the changed word, the minimum after appending
the failure bit, and the exact hit interval. Count successes for global
plans, local plans, their intersection and their union. Report how many
verified cases require one more point and, among verified failures,
how many can miss every error or actually missed all. A missing proof
never counts as absence of a failure.

Use the same proposals in both checks. The source search gets 45 seconds
and the extension and color proposals together get 90 more, with the
individual solver limits in the scripts. The purported comparison kind
can guide proposals. The verifier derives all facts anew from the input
program. Use the same global schedule and limits as on compiler pairs.
Local search has a 75-second launch budget, 1.8 seconds per unsplit
proposal and 10 seconds for a count partition. Give each consumer
120 seconds for the selected local proof. Do not compare the two
searches as a matched timing experiment. Three workers for scored
experiments. No case-specific hints or hand-selected alternate plans
in either score.

## Commands

From the project root in the prepared Linux environment use a fresh
directory `d`, the executable `tv` and its library directory `lib`,
as in `CONFIRMATION.md`.

```sh
python3 -B -m experiments.programs.locked "$d" --fetch J
python3 -B -m experiments.programs.locked "$d" --fetch K
bash experiments/programs/run_locked.sh "$d" "$tv" "$lib"
```

Keep input archives, IR, test vectors and proof objects local. Release
numerical ledgers, hashes and instructions to regenerate the evidence.
Record any necessary mechanical recovery and keep any changed analysis
separate from these scores.
