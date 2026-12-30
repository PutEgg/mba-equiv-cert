# Second project holdout for the revised proof rules

The commit introducing this file fixes the B protocol, the search, both
checkers and `sources-B.json` before the target archives are acquired.
A and its recovery batch are now **development** material. B is the first
prospective test of the two added rules. Treat it as a publicly time-ordered,
single-operator holdout. It has no independent blinding authority.

## What has already been seen

* [Protocol A](PROTOCOL.md) was published at
  `417878f66f17ebe6d120b923f714b302e6393657`. The acquisition fix at
  `c5ba674eff51cbea50738931e85bb1373a379775` is in [ACQUISITION.md](ACQUISITION.md).
  The 8,507-row A candidate ledger has SHA-256
  `177610c858680bc715ce623d5b6283666d8bbea37d74ab7c9896abbb4d91c753`.
  Among 1,056 retained pairs, the original portfolio established 1,010
  values and 1,008 values jointly with all emitted guards. It proved 234
  of the 265 pairs with an IR logical right shift. It refuted all 265 controls.
* The separately acquired A recovery ledger (785 rows, 166 retained) has
  SHA-256 `1f8c09fd52721071d52a9037673cbad6e2871b125cdf18bb7628e2031c747de5`.
  [recover.py](recover.py) fixes include paths or emission settings for
  the 17 failed compilation units and follows one moved source file.
* We designed arithmetic bit windows and explicit overflow bounds after
  inspecting A residuals. A fresh full run with these rules proved every
  A and recovery value and guard, and returned a witness for each mutation.
  These are retrospective results. Separate whole-function Lean checks and
  their second proof strategy were also developed on A. The pilot and old
  restricted program pairs remain development inputs.

## Selection

The new manifest fixes 14 other public repositories chosen for scalar
audio, image, compression, numerical, simulation and text processing.
Selection used public revision and filename metadata. There are 539
planned translation units. No source text, preprocessed body, extraction
yield or proof outcome from these target revisions was used in the choices.
The selection is purposive. No replacement for failed units or projects.
The spng build uses the previously pinned zlib headers, with definitions
outside the project directory excluded by the same provenance filter.

Apply [protocol A](PROTOCOL.md) unchanged, including the pass pipelines,
compiler, primary IR `lshr` definition, inclusion criteria, cap, salt, control
construction and guard semantics. Exclude the union of **all candidate**
pair hashes in the pilot, A and A recovery ledgers before retention.
This is directional exact deduplication on lowered word pairs.
Shared algorithms, near-duplicates, semantic equivalents, header reuse and
common compiler transformations can remain. Never use success as a filter.

## Outcomes

* Primary endpoint is the count of retained B pairs with a value proof
  accepted by both standalones using `shiftcert.extended`. Report all,
  whole, isolated, IR logical-right-shift, and their intersections. Report
  the joint value-plus-guards outcome on the same denominators. Distinguish
  IR shifts on the source from target-only shifts and translation artifacts.
* Compare the unchanged original portfolio and the two A ablations, the
  0.2 certified worker, Bitwright NativeProver and three SMT backends as
  specified in A. Use the same limits. The extended arm gets **one**
  10.15-second wall cutoff including the original search and inline check,
  and the same 4 GiB limit. It tries `bound` and `window` only upon unknown.
  Re-read every accepted certificate and refutation against the saved query
  in Python with `-O` and in Node.js, outside search time. Preserve unknowns,
  timeouts, errors, rejections and all control outcomes. No primary retries.
  Report project breakdowns, mixed and reorder-only subsets and acquisition
  losses. No distributional or isolated timing claims.
* Secondary diagnostic. For each successful window proof, replay the same
  proof after deleting all links between different bit positions, then
  after deleting all links. A rejected shortened proof says nothing about
  the existence of an alternative proof.
* Separate cross-check. Recompile each retained complete function with
  the pinned pipeline and read the IR via LLVM's C API. Use `typed.py`
  to generate a Lean 4.29.0 theorem for the return value together with
  every flag at original operation widths. Run the direct proof once, then
  the algebraic proof on **all** failures with the same goals. Report each
  pass separately and identify native evaluation dependencies. A failure
  or a tool limitation here stays visible without changing primary coverage.
  This cross-check shares the compilation configuration and source selection.

Only post-hoc follow-ups may alter these procedures. Keep them separate.

## Continuation of the A commands

Use the A environment with `libLLVM-18.so` on the loader path, the
matching `clang-18` and `opt-18` and Lean on `PATH`. The original run
used a disposable source directory and preserved it across waves.

```sh
python3 -O -m experiments.programs.audit_extended
python3 -m experiments.programs.recover "$d/sources" "$d/pilot" "$d/A" "$d/recovery"
python3 -m experiments.programs.fetch "$p/sources-B.json" "$d/sources"
python3 -m experiments.programs.extract "$p/sources-B.json" "$d/sources" "$d/B" \
  --exclude "$d/pilot/ledger.jsonl" --exclude "$d/A/ledger.jsonl" \
  --exclude "$d/recovery/ledger.jsonl"
for w in recovery B; do
  python3 -m experiments.programs.run "$d/$w/inputs.jsonl" "$d/measure-$w" \
    --native experiments/bitwright/target/release/compare-mba --jobs 6
done
for w in A recovery B; do
  python3 -m experiments.programs.extend "$d/$w/inputs.jsonl" "$d/plus-$w" --jobs 6
  python3 -O -m experiments.programs.links "$d/$w/inputs.jsonl" "$d/plus-$w" "$d/links-$w.jsonl"
  manifest="$p/sources-A.json"
  option=""
  if [ "$w" = B ]; then manifest="$p/sources-B.json"; fi
  if [ "$w" = recovery ]; then option=--recovery; fi
  python3 -m experiments.programs.typed "$manifest" "$d/sources" "$d/$w/ledger.jsonl" \
    "$d/direct-$w" $option
  python3 -m experiments.programs.typed "$manifest" "$d/sources" "$d/$w/ledger.jsonl" \
    "$d/algebraic-$w" --retry "$d/direct-$w"
done
```

When a first pass has no failures the second pass can be omitted.
Keep target source, raw compilation logs, lowered expressions, proof
payloads containing those expressions and generated Lean inputs local.
