# Wave E. Direct compilation of complete integer functions

This is a prospective supplement after the four project holdouts. Freeze
this protocol, manifest, checker code and development exclusions publicly
before requesting source archives. File paths, project names and Git
revision identifiers were available during selection. There are 36 new
repository names. Their code bases and dependencies may share ancestry.
This purposive holdout is operated by the author. There is no independent
blinder. Keep zero-yield projects, failed builds, timeouts, and unsupported
cases in the accounting. Do not replace repositories or add source files
after seeing outcomes.

## Evidence seen before E

The wave D freeze was `60ecc58255fb52caf21f488bda7121f375e57ffc`.
Its main selection ledger hashes to
`3fc01be90b6a406b65bfa59cc7d583e01b10cfa96ab591e8037b966d835cfbca`.
The frozen projection procedure checked 1,053 of 1,057 values, including
260 of 262 logical-shift pairs, and 1,052 jointly with all flags. There
were 26 changed complete functions. The separate runtime-shift split
covered 14 slices and no complete function. Post-hoc work now has
ordinary Lean kernel proofs for all 115 complete goals in A through D,
including 201 flag obligations. The earlier prospective scores stand.
The published A–D results directory will include its `SHA256SUMS` file
with SHA-256 `285601557f3303b0b1d5343bd7697440bf313ed04c99138a773b88c49e4f253a`.

Pilot the paired compilation protocol on the previous WebP, dr_libs,
Zstd, Wuffs, libfixmath, FastNoiseLite, littlefs, minih264, Lua,
compiler-rt, Theora and libretro-common projects. In these data the
bounded split and both typed checks with a symbolic parameter succeeded
on ten changed dynamic cases. For 70 additional signedness controls, the
bounded procedure proved 41 equal, refuted 27 and left two unresolved.
The full-domain diagram procedure proved 33, refuted 27, and exhausted
its resources on ten. Its two implementations also agreed with explicit
small-word checks on 87,540 input/operation cases. There were 84,546
accepted and 90,534 rejected point submissions per implementation.
A final pilot scan with multiple independent counts enabled revealed
one additional runtime candidate and its signedness control in Zstd.
Neither is included in the pilot scores above. `prior-E.csv` excludes
all 199 distinct directed candidate digests observed in development,
including 116 literal, 12 runtime and 71 signedness keys.
Its SHA-256 is `79a08d4f81af4f019f3784dfe07d96fb8dae88f6522f3b1e477015f4989f8027`.

## Complete bodies only

1. Use `sources-E.json`, `fetch.py` and `whole_config.py`. The include
   substitutes set configuration values for this IR study. No upstream
   project builds or downloaded binaries run. Report units with a
   successful inventory separately from those emitting candidates.
2. Use the same Clang 18.1.3 `-O2` front end on both sides, with `-fwrapv`,
   fixed GNU C11, debug-line and naming options (see `whole.FLAGS`).
   For the early module disable LLVM passes and run
   `function(sroa,mem2reg,simplifycfg)`. The target uses Clang's ordinary
   `-O2` pipeline. Compare total integer returns of complete, single-block
   bodies, without cloning arithmetic slices. Neither C source semantics
   nor preservation of control flow before the early cleanup is an endpoint.
3. Form an inventory with `-femit-all-decls`. Require a project-relative
   location, a nonempty eligible early body, 1–12 integer inputs, widths
   1–64 and at most 80 instructions per side within the existing
   whitelist, extended for variable shifts. Include literal-only bodies
   and bodies with a variable `lshr`. Exclude bodies with other dynamic
   shifts alone. Identify candidates before checking equivalence.
4. First try unmodified units without `-femit-all-decls` on either side.
   Only if a function is absent from the optimized module, include the
   original unit from a wrapper taking the addresses of all such functions
   in that unit. Compile both sides of this wrapper. Report retained cases
   separately. In either track require the early instruction sequence to
   match the inventory, including types, operands, flags, and return.
   Require the same named function and typed signature on both sides.
   Failures of the ordinary compile or a present unsupported body do not
   get a second chance. Check all admitted instructions independently
   against the LLVM C API.
5. For literal pairs use the previous change, lowering and translation
   checks. For dynamic pairs require different canonical return trees.
   Dedupe by directed lowered pair for literal cases, and by the directed
   typed operand graph, flags and count coordinate for dynamic cases.
   Exclude all corresponding A–D candidates, the pilot and literal
   recoveries, plus `prior-E.csv`. Prefer a direct compilation over a
   retained duplicate, then the established seeded ranking. Use no quota.
6. Run a separate source-side diagnostic on every eligible inventory
   function containing `lshr`, regardless of optimization. Change the
   first dynamic `lshr` if present, otherwise the first literal `lshr`,
   to `ashr`. Leave the data, count, flags and other instructions intact.
   Dedupe this control by typed pair and exclude its own pilot keys.
   A control may agree on every input. Report both directions and
   unresolved cases. Never add these controls to the optimization yield.

## Scores

**Literal.** The primary endpoint is the fraction of all retained
changed literal pairs with a projection value certificate. Report joint
success with all flags, native `lshr` on either side and on the source
alone, mixed operators, direct and retained yield, count-increment
controls and the same fixed comparator arms as D. Reuse the existing
limits, two external replays, and the two-pass natural-width Lean audit.

**Runtime.** The primary endpoint is a full-domain joint proof on every
changed runtime pair. For both bodies define the ordinary shift counts
as valid when each is strictly below the width of that instruction.
Funnel shifts use the count modulo the element width. The source domain
consists of *all* input tuples with valid source counts. Require (i) a
nonempty domain and (ii) throughout that domain, valid target counts,
all modeled flags on both sides, and equal returns. A checked refutation
requires one concrete return difference where both sides' counts and
flags are valid. Empty domains, unproved flags, resource limits and
failed replays cannot count as proofs. These endpoints are deliberately
strict for dead instructions and unselected values.

Use `barrel.py`. A proof proposes a bit order and a prefix of zero to
six bits for exhaustive partitioning. Within each part use reduced
ordered binary decision diagrams for all remaining inputs. The Python
consumer uses LSB-first words and if-then-else. Node.js uses MSB-first
words and binary Boolean apply. Both reconstruct all operations
independently from the requested typed bodies. Both must validate.
The search gets 10.15 s wall time and 4 GiB per pair, 220,000 nodes per
Python partition, with external replay outside the search budget.
The independent Z3 comparator has three 10 s queries per pair, for source
satisfiability, count or flag violations under the source domain, and a
legal inequality. Also attempt the universal implication directly in Lean
on the typed C API extraction. Report nonemptiness separately. Apply the
same full-domain diagram checks and Z3 comparator to signedness controls.

**Bounded comparison.** For a dynamic source with all variable counts
depending on a single parameter, try its values below the first dynamic
logical-shift word width, omitting unrepresentable values and invalid
source counts. Require a nonempty set. Record its bit mask. A direct
count as in D covers the full source domain. For derived counts the
bounded comparison may cover only part of it. Compare the bit mask with
a symbolic Z3 query. Reuse D's family budgets, first dynamic count
incremented modulo its own width, separate guard and value scores and
dual replay. Re-evaluate any verified witness on the typed inputs.
Perform the same secondary checks for signedness (one value for a literal
source, no additional count mutation). No bounded result substitutes
for a failed full-domain attempt. Do not pool this wave with A–D.
Post-selection changes and assisted proofs are follow-ups.

## Commands

Use an empty `d/E` destination, prepared A–D results, LLVM 18.1.3, Lean
4.29.0, Python 3.11, Node and the same pinned comparison build as D.
As before, publish file coordinates, configuration, hashes, exclusions
and per-case numeric scores. Keep source, terms, unredacted diagnostics,
models and program-derived proof payloads local.

```sh
p=experiments/programs
python3 -B -O -m experiments.programs.audit_barrel
python3 -B -m experiments.programs.fetch "$p/sources-E.json" "$d/sources-E"
python3 -B -m experiments.programs.whole_config "$d/sources-E"
python3 -B -m experiments.programs.whole "$p/sources-E.json" "$d/sources-E" "$p/results" "$d/E"
e="$d/E"
if [ -s "$e/literal/inputs.jsonl" ]; then
  python3 -m experiments.programs.run "$e/literal/inputs.jsonl" "$e/measure" \
    --native experiments/bitwright/target/release/compare-mba --jobs 4
  python3 -m experiments.programs.extend "$e/literal/inputs.jsonl" "$e/window" --jobs 4
  python3 -m experiments.programs.extend "$e/literal/inputs.jsonl" "$e/projection" --precision --jobs 4
  python3 -m experiments.programs.whole_lean "$e/literal/terms.jsonl" "$e/typed"
fi
for g in runtime sign; do
  python3 -B -O -m experiments.programs.barrel "$e/$g/inputs.jsonl" "$e/$g/full"
  python3 -B -O -m experiments.programs.whole_check "$e/$g/split.jsonl" "$e/$g/split"
done
python3 -m experiments.programs.whole_lean "$e/runtime/terms.jsonl" "$e/typed-runtime" --runtime
```
