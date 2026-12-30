# L. Whole functions inside an unmodified optimization pipeline

## Development history

The external application group J yielded only four optimization pairs.
All four were local pass comparisons. Six of seven eligible early functions
had no ordinary optimized name match. After scoring, a product-width rule
admitted one more driver pair. Separating multiplication from the check
of shift counts proved that pair and recovered the three earlier misses.

This new study asks two questions.

1. Can two small consumers verify actual changes within Clang's own
   pipeline, including changes to functions which later disappear?
2. On how many such pairs can we certify the cost of testing the two
   observed traces separately, with a shared suite and with all their
   cross-relations? Can the tests from one trace be kept?

We developed the method on previous groups. In particular, the pass
instrumentation was tried on the J units containing the Lizard helpers,
Edax moves and JPEG XR multiplication. Six distinct changes resulted.
Two passed the diagram comparison and four passed the separate count
rule. The direct joint-trace procedure hit limits on all six. Three
alternative constructions then recovered all six, using an odd rescaling
on three, a product relaxation on one and count partitions on two.
For one of the two Edax transitions the source and target minima were 34
and 33. A shared suite had size 34 and the combined minimum was 38.
These observations are development results. We also explored transfer on
older optimization queries, including two cases where a common independent
set drawn from a small pool left a gap. Additional concrete points can
close this gap. No case-specific names or hints are used for L.

The sampling, compiler and proof code in this commit are fixed before
requesting source archives for L. Only public project metadata, revisions,
file paths and sizes were inspected in constructing this pool. This is
an author-operated test. There is no third-party blinder.

## Sample

The project search was purposive. We chose arithmetic, media, game and
emulator topics after inspecting metadata, then applied the same rule
to the ranked lists of the 24 chosen topics. A GitHub repository query
for each topic used `language:C fork:false archived:false size:25..45000 stars:>=3`
and decreasing star order. The 399 rows in [ranking-L.csv](ranking-L.csv)
are the first page per topic, up to 35 each, in selection order. Live
rankings can change. Starting with the owners in the pilot and A–K
excluded, take the first five unused owners per topic, exhausting shorter
lists. Exclude an owner as soon as selected, even if the repository yields
no units. The [result](topics-L.csv) contains 100 owners.

Use non-symlink blobs ending in `.c`. Apply the path, name and character
filters in [sample_l.py](sample_l.py), including exclusions for tests,
examples, third-party paths and cryptographic file names. These heuristics
cannot establish authorship or provenance. Within each project take up
to 256 files with the lowest SHA-256 of `owner/repository/path`. Include
paths are inferred solely from header locations. Do not tune them using
source text or compilation outcomes. There were 7,814 C paths, 7,036 after
filtering, and 3,391 selected paths in 87 projects. All 13 empty projects
remain in the catalog. No replacement projects or custom configuration.
The final ordered inventory is in [sources-L.json](sources-L.json).
[stages.py](stages.py) checks all manifest files and the ordered
project/path digest. To check the selection against independent Git tree
metadata, save the untruncated recursive tree at each selected revision
as `p001.json` through `p100.json` and run
`python3 -B -m experiments.programs.sample_l DIRECTORY`.

## Comparisons

Use the J/K Clang and LLVM 18.1.3 environment with four workers. Compile
the individual C files with the ordinary emission settings, including
`-O2` and a final `-fno-wrapv`. No retention changes or local optimization
pipeline. No upstream builds or execution. Record every file loss and
compilation failure. A preliminary run with optimization passes disabled
finds named project definitions with scalar integer return and a
nonliteral `lshr`. This is a screening step. It does not supply either
side of a scored comparison.

For screened translation units require **byte-identical full output
bitcode** with and without the pass diagnostics. Print both sides of
each invocation of SROA, EarlyCSE, InstCombine, SimplifyCFG and Reassociate
on the screened names. Pair adjacent records by name and pass. Report
failures, including unmatched or oversized logs. Count the following
changes separately.

* `driver` compares the body just after the first reported SROA with the
  same name in the final bitcode. This starts inside the actual driver.
* `pass` compares the input and output of one invocation. Report separately
  how many source names survive in the final module. Disappearance alone
  cannot distinguish inlining, dead-code elimination and other causes.

Require a nonliteral logical right shift on the earlier side, a changed
graph and directed word query, and both complete bodies in the supported
acyclic integer fragment. Apply the product-width lemma and all limits in
the code. Recheck the isolated definitions with LLVM's verifier, the
independent C API reading and the named graph comparison. The isolated
integer interfaces assume defined arguments and return. Ignore metadata
and use the actual arithmetic, graph and flags. Compare these statements
without assuming caller facts. A disagreement need not identify a
compiler defect.

Exclude files whose SHA-256 occurs among the earlier A–K unit ledgers
(12,885 distinct digests), then the 130 earlier directed keys in `prior()`
including [the pilot traces](prior-L.csv), and deduplicate the remaining
pairs, preferring driver records when identical. Break ties by identifier.
Record exact one-sided matches and matches after erasing literals against
the earlier typed endpoints. Report a sensitivity analysis excluding
both kinds of matches. Also count the number of distinct paired shapes
within L. Record all decisions before starting any proof search.

## Outcomes and budgets

Use three workers for scored parallel commands. Retain all selected
queries in the denominators. For each track report acceptance of both
languages on the same proposed comparison. Report the three J/K schedules,
the separate count rule and their union. Each schedule has a 120-second
launch budget, at most eight trials and 25 seconds per consumer per trial.
The count procedure uses its unchanged cumulative consumer-time rule.
Also run Z3, Lean and forward Alive2 on the isolated bodies, and check
both directions of the translation plus the three negative or diagnostic
variants as in J/K. Save status and timing separately. No manually chosen
proofs, retries or post-study changes in the scores.

For testing, restrict to the intersection of defined domains. Use the
largest width of either trace as the modulus exponent, zero-extending all
coordinates. Include the constant, all arguments and every lowered
instruction, even the guards. A shared suite spans each projection
separately. A joint suite also spans their concatenation. For each
accepted proof report the two projected minima, the joint minimum, the
lower and upper limits for a smallest shared suite, and the minimum
number of extra inputs for each of two **specific** projected bases.
Those bases are drawn from a joint computation. Do not regard them as
selections made in ignorance of the other trace.

Run [transfer.py](transfer.py) with both of the following procedures.
Each excludes sides with more than 80 lowered operations. Each can launch
plans for 150 seconds, allowing 25 seconds per proposal and 90 seconds
per consumer for the positive proof and two negative tests together.

* Direct propagation uses the J/K orders and splits. When a candidate
  pool gives an upper bound above the larger individual minimum, try a
  deterministic point grid and 256 fixed-seed draws, retaining independent
  binary outer products for augmentation.
* The additional procedure chooses the first applicable specialization
  in a fixed order. An odd unit can rescale a full-width input used only
  in eligible multiplications. A common direct or zero-extended product
  can instead be relaxed to a free word. Count conditioning first proves
  a full-width upper bound of at most six bits, then uses a separate
  residue order at each value. Product relaxation needs genuine input
  rows attaining the upper bound on span size. Lack of an applicable
  rule is an outcome. Do not change procedures after observing L.

Record the number of jointly verified transfer certificates for each
procedure and their union. Prefer the direct proof when both succeed.
Count intervals closed, cases requiring more joint tests than the shared
suite, and cases in which reusing the chosen source basis costs more than
a newly selected shared suite. Incomplete intervals are bounds. The two
procedures have different work per trial. No timing superiority is claimed.
Recheck accepted messages in fresh processes. In the comparison controls,
toggle the returned low bit or add a shift with invalid count. In the
transfer controls, drop a required joint point or empty the shared suite.

## Execution

In the [prepared Linux environment](README.md#preparing-a-local-toolchain)
from the project root, start with a new directory and the pinned Alive2
executable and library directory.

```sh
d=$(mktemp -d)
python3 -B -m experiments.programs.stages "$d" --fetch
bash experiments/programs/run_stages.sh "$d" "$tv" "$lib"
```

Keep the archives, input expressions, pass logs, bitcode, solver output
and proof objects local. Retain checksums, public coordinates and numerical
results. Document any mechanical recovery. A second run may only serve
as a repeat and must not replace the first score.
