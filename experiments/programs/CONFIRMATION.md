# Prospective confirmation on complete bodies (I)

This experiment follows the seven project samples and an external replication
on a designated part of the LLVM test suite (H). All three complete changed
queries in H had previously seen symbol spellings, including a related codec
routine. Only two H signedness controls were complete functions. On the 99
known failures in F, G and H together, the selected source minima hit 51.
A **retrospective** calculation found that only four were unavoidable across
all minimum source sets. These findings motivated this protocol.

## Fixed before downloading the projects

Select 30 further repositories by project and filename metadata in numerical
computation, signal processing, codecs, compression, emulation and related
applications. No repository name is shared with the pilot or A–H. This is
an author-operated purposive sample. There is no independent blinder.

Use `sources-I.json` (SHA-256 `5ae1d3305cce151cbbbdace3a640c513f10bd32480c99151fb0e529666bba4ca`).
There are 1,632 designated C files. The sequence of project IDs followed by
a slash and the relative filename, with LF after each entry, has SHA-256
`d40981876cda40bcef91a8531856a4a8e45acaf5be6dd877bed6b71e48446e51`.
Use manifest order, sorting filenames within each project. No replacements.
No builds or execution of upstream code. Keep every compilation loss.
Use the same Clang and LLVM 18.1.3 tools, earlier compiler flags with
`-fno-wrapv` last among overflow options, and four workers as in H.
Do not take addresses, force emission or compile headers as units.
Use the three lists `prior-{G,H,I}.csv` for all earlier directed acyclic
comparisons. Report a sensitivity analysis discarding any symbol spelling
seen as an identifier token even in a comment in the preceding 5,854
designated C files. The screen excludes headers and cannot detect renaming.

## Endpoints

1. **Compiler comparisons.** Apply the acyclic selection and proof procedures
   of H once, with the usual inlining settings. Keep every distinct new
   changed directed query. Count early candidates, eligible definitions,
   ordinary driver and local comparisons, number with multiple source
   blocks and acceptances by both consumers. Use `path_study`, `barrel` and
   both `path_bridge` modes with their unchanged limits. Give separate
   figures from Z3, Lean and Alive2 in the original modules. Never credit
   a later proof to this score.
2. **Complete signedness controls.** Independently consider every early
   and ordinary optimized eligible acyclic integer definition, including
   bodies without a surviving changed match. In printed block order
   replace the first nonliteral `lshr` by `ashr` and preserve all flags,
   operand widths, other instructions and edges. Read both isolated
   bodies with LLVM's C API. As in the translation check below, impose
   `noundef` arguments and return. Keep at most 96 distinct lowered pairs
   and at most one per function spelling. Prefer early, then multi-block,
   then the `body-v1` hash and location ID in `bodies.select`. Report all
   losses, both stages, block counts and any overlap with optimization
   examples. This is an intervention, distinct from a compiler rewrite.
   Compare `defined` on the lowered statements (live and equal, return
   difference, loss of definedness, empty, unresolved) with forward
   refinement in Alive2 on the isolated bodies.
3. **Translation.** For each selection independently check both directions
   of each isolated body versus a re-emission of its word query, with
   defined arguments and return. Keep the output, guard and erasure
   variants as controls. Use Alive2 19.0 at revision `8404196` with
   `--fail-src-ub` and a 10 s SMT budget. Report all timeouts, unsupported
   cases and disagreements.
4. **Trace extension.** Use the signedness selection with at most 48 source
   operations after lowering, including the marker. Require the two lowered
   queries to differ only in the one opcode and retain a nonliteral count
   there. This restriction precedes any proof search. Count all eligible
   cases, verified source minima, word extensions and failure-bit extensions
   as in H. This is the full totalized trace, including auxiliary gates.
   The observation of a local word can include off-path computations.
   Only the final result and its definedness determine failure.
5. **Choice of points.** On controls in (4) with a verified failure and
   a verified minimum, record the number of failures among the actual
   points and certify its exact range over all minimum source sets.
   Report the number unavoidable (minimum hit count positive), the number
   missed by the chosen set and the number left unresolved. Report also
   the failure count before requiring a minimum. Never count a missing
   proof as evidence of avoidability.

For (4) use the frozen 45 s search and 5 s individual proposal limits,
20 s tactic and 75 s process limits, and 10 s for failure-bit proposals.
For (5) use `exposure.py` with 5 s per proposed rank increase and the
same Lean limits. Re-evaluate every counterexample as a concrete point.
A proof diagnostic may suggest a missing vector, which must strictly
increase rank. A timeout cannot establish an upper bound. The pre-existing
x264 proof hint is keyed to its earlier theorem digest. No new hints are
allowed. All additional changes or checks are follow-ups.

## Commands

From the project root, with the environment described in the results release,
use a fresh directory `d`, the pinned `alive-tv` executable `tv` and its
library directory `lib`.

```sh
p=experiments/programs
python3 -B -m experiments.programs.fetch "$p/sources-I.json" "$d/sourcesI"
bash "$p/run_bodies.sh" "$d" "$tv" "$lib"
```

The proof scripts, command lines and selection code in the protocol commit
define the score. Retain all acquisition or execution failures and document
any mechanical recovery. No feedback from I may change its selection.
