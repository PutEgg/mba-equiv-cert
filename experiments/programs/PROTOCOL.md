# Prospective LLVM 18 study, wave A

This document fixes the experiment before acquisition of the 14 target
source archives. The commit containing this document and the code is the
reference. The earlier public release is
`d7ba2d24c83ee074c88f3af3fb53a9320f1b7215`. A later manuscript may describe
results and follow-ups. It must label any changes to this protocol.

## Question and controls

How many distinct changed scalar computations from previously unused public
projects admit a certificate, including queries containing logical right
shift? The question concerns the selected fixed-width language. It does
not concern the proportion of correct programs or of arbitrary C optimizations.

The 136 older program-derived queries and `stb_image.h` are development
data. The pilot archive, version and options are in `sources-pilot.json`.
Its 102 distinct changed pairs (5 complete bodies and 97 slices) informed
this implementation. They are excluded. On Ubuntu 24.04 with the pinned
compiler the pilot ledger has SHA-256
`41398ef42845365b9945bd713e83b0e3ce16c488ce4f44f6d66d0a417e432d75`.
The target project names, Git revisions, translation-unit globs and defines
are fixed in `sources-A.json`. Revisions were resolved from repository HEAD
metadata. Project areas were chosen deliberately for public scalar data
processing. Neither projects nor queries form a random sample of software.
This is a prospective project holdout with one operator, without independent
blinding. Do not replace a missing or unproductive project.

## Extraction before solving

1. Fetch each archive by full commit ID from GitHub. Use only source files.
   No project build scripts or sample binaries are run. For libpng use the
   distributed prebuilt configuration header if the generated header is absent.
   Keep archive and translation-unit digests. Report unmatched globs, failed
   compilations and the number of emitted and project-owned definitions.
2. Compile for x86-64 Linux using Ubuntu Clang 18.1.3, GNU C11, `-O0`,
   `-fwrapv`, `-femit-all-decls`, line tables and the options in `extract.py`.
   Run mem2reg. Keep definitions with project-relative debug provenance.
   Exclude system and unknown origins, paths with parent-directory components,
   and names or paths containing `stb` in target projects. Header definitions
   may occur in several units. Counts before deduplication are instances.
3. In the **whole** stratum require the original, complete promoted IR body to
   be a single block, with 1–12 scalar integer parameters, an integer return,
   1–80 admitted instructions, no memory effects, and all widths in 1–64.
   Compare with the same function in the original module after early CSE,
   instcombine (50 iterations maximum), reassociate, aggressive instcombine,
   instcombine (same maximum) and simplifycfg. Match parameters by position,
   require matching signatures, and parse the complete optimized body too.
   The exact whitelist in `ir.py` covers arithmetic, logical operations, fixed
   shifts, scalar casts, selects, integer comparisons and selected intrinsics.
   Function removal, unsupported output or expansion failure stays visible.
4. In other definitions form maximal backward cones within a basic block.
   Roots are admitted binary instructions not used by another admitted binary
   instruction there. Accept 2–40 distinct instructions at the same width
   (8, 16, 32 or 64), with 1–8 distinct external SSA operands as independent
   words. Stop at unsupported operations, casts, variable/oversized shifts
   and block boundaries. A stopped value has no assumed range or correlation
   with other inputs. Clone the arithmetic with **all source flags erased**.
   Optimize these fresh scalar functions in groups of at most 256 using LLVM
   `default<O2>`. This tests compiler rewrites of isolated, totalized slices.
   It does not pair arbitrary source and optimized program points.
5. Translate smaller values into masked words of a common width. Track
   original `lshr` and `ashr` counts separately. The primary shift stratum
   requires a literal LLVM `lshr` on either side. Report source-only counts
   as well. Shifts introduced by translation of casts, arithmetic right
   shifts or flag conditions do not qualify. For both strata handle admitted
   flags by additional zero tests, including `nsw`, `nuw`, `exact`, `disjoint`
   and `nneg`. A flagged multiply above 32 bits is out of scope. Value-only
   equality ignores poison. Joint success requires the value equality and
   universal validity of every emitted guard. Even a flag on a dead parsed
   instruction is checked. A failed guard is not evidence of compiler
   miscompilation. Exclude memory, branch, ABI, source C and object-code claims.
6. A changed pair must depend syntactically on a parameter on the left,
   have distinct reachable return trees (ignoring SSA names and flags), and
   distinct lowered strings. Record unchanged and collapsed returns separately.
   Mark reorderings that disappear on sorting commutative operands. Record
   whether the two IR bodies together have an add, subtract or multiply and
   a bitwise gate or shift. Report that subset separately. On every candidate
   check each side against an IR interpreter at 20 fixed inputs before solving.
   Stop on a translation discrepancy. Agreement across **sides** is never used
   for selection. These evaluations check a bridge sharing the IR reader.
7. Deduplicate by SHA-256 of the width and directed lowered strings. Remove
   exact matches to any pilot candidate. Prioritize whole functions, break ties
   by salted pair digest then by provenance digest. Keep every unique complete
   body and at most 128 slices per project per shift stratum, in that order.
   The public salt is `words-llvm18-2026-v1`. Retain the ledger, including
   excluded duplicates and capped cases. This is syntactic deduplication.
   Similar functions, shared dependencies and correlated examples can remain.
8. For each retained value pair with an eligible `lshr`, change the first
   such instruction on the source side, falling back to the target if needed.
   Increment its count modulo its own width. Compare the changed side with its
   own unmutated value. Do not assume the mutation is wrong or remove equivalent
   mutations. Record any failure to construct the control. This diagnostic
   is separate from compiler coverage.

## Endpoints and budgets

The primary unit is one retained value pair. Report separately for whole
bodies and isolated slices, with and without logical shift. Primary success
is a value certificate accepted by both consumers. Report the stricter joint
success for value plus guards, the intersection with the mixed stratum,
commutative-only changes, per-project results, library-wide extraction losses
and the shift controls. Retain every unknown, timeout, execution error,
replay rejection and disagreement. No majority voting. A zero denominator
is unavailable. Do not infer independent Bernoulli trials or population
error bars from sibling fragments.

Run the new portfolio, its cover family only and a plain unabstracted
decision table alone. Use `run.py` without changing its budgets or proof
limits. For all three arms use standalone Python replay and an external
Node.js consumer on every conclusive output, including concrete negatives.
Compare the unchanged frozen CLI worker in certified mode, Bitwright 0.64.0
NativeProver at 2^30 steps, and the repository's Bitwuzla, Z3 and cvc5
adapters with default options. Check 16 concrete vectors in the variable-width
native adapter. All arms get the same queries including every guard and
constructible mutation. Native and SMT verdicts are comparisons, not
certificates under the new rules.

Use 10 seconds per query per method. For the new arms this is a 10.15-second
wall cutoff including process startup and inline replay. The separate
consumer replays are outside this budget. The frozen worker uses its existing
0.15-second grace and separate verification limit. Native has a 10.15-second
wall limit. SMT has a 10-second solver limit and 12-second process cutoff
including interpreter startup. Use 4 GiB address-space limits for Python
solver and new search subprocesses and the frozen worker. The native
binary has its step and wall limits. These differences preclude a controlled
speed comparison. Parallelism may vary. A failed infrastructure job can be
resumed from its last completed arm. Do not rerun individual timeouts for
primary credit. Codes are +1 positive, −1 negative, 0 unresolved, 2 timeout,
3 execution or conversion failure, 4 replay failure.

## Reproduction on Linux

Use a clean checkout, the locked Python 3.11 environment, Node.js 22,
Clang and opt 18.1.3, and the locked Rust adapter. The original experiment
used unprivileged extraction of the Ubuntu packages in `ubuntu-packages.txt`.
With a standalone compiler root set `SYSROOT` to the directory containing
`usr/include` and put its compiler binaries and shared libraries on the
search paths. Do not set it for an equivalent system installation. Run with
trusted local toolchains and isolate compiler invocations.

```sh
export PYTHONDONTWRITEBYTECODE=1
d=$(mktemp -d)
p=experiments/programs
cargo build --manifest-path experiments/bitwright/Cargo.toml --release --locked
python3 -O -m experiments.programs.audit
python3 -m experiments.programs.fetch "$p/sources-pilot.json" "$d/sources"
python3 -m experiments.programs.extract "$p/sources-pilot.json" "$d/sources" "$d/pilot"
python3 -m experiments.programs.fetch "$p/sources-A.json" "$d/sources"
python3 -m experiments.programs.extract "$p/sources-A.json" "$d/sources" "$d/A" \
  --exclude "$d/pilot/ledger.jsonl"
python3 -m experiments.programs.run "$d/A/inputs.jsonl" "$d/measure" \
  --native experiments/bitwright/target/release/compare-mba --jobs 6
```

The inputs and proof files contain third-party expressions. Keep those
in the temporary reproduction directory. Publish source coordinates, hashes,
counts and outcomes. The licenses of the upstream projects remain applicable.
