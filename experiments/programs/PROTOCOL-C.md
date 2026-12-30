# Wave C, default module optimization and the final fallback pair

The commit introducing this document fixes the protocol, implementations,
manifest and configuration shims **before acquisition of the C sources**.
This is a prospective holdout with one operator. It has no independent
blinding authority or random project assignment. Selection used repository,
revision and filename metadata. Repositories are distinct across A, B and
C. Related authors, library families, headers and similar transformations
can recur.

## Evidence available before C

[Protocol B](PROTOCOL-B.md) was fixed at
`8cacf4247f5fc67c8c85e747466e0e8c1da947c1`. The B archive fetch started at
13:23 UTC on 30 December 2026 after the remote branch was checked.
Its 8,172-candidate ledger has SHA-256
`b8c7454677944261fc2bdfe37e3a9d586114127195d2e9ce053f78161bbec4e7`.
The B portfolio established 1,056 of 1,075 retained values, also 1,056
jointly with the guards, 25 of 32 complete bodies and 266 of 282 IR
logical-right-shift pairs. Of the 282 mutations, 281 had counterexamples
and one was proved equivalent. The independent Lean audit succeeded on
26 bodies directly and one more on its second pass.

The separate B recovery attempted all 63 failed compilations. It supplies
missing configuration and headers and omits `-femit-all-decls`. The first
recovery build missed an integer format header in one FLAC unit. The
complete rerun produced 7,804 candidates and 468 additional slices.
Its ledger has SHA-256
`ab2d1a4ec5ccdc107dbfbe7cfb93949d086bdc7495a916cc7f1ba3c89a7541e3`.

After inspecting B, we added [precision and dependence witnesses](../../docs/PRECISION_FORMAT.md).
They close the 19 remaining B values and two guard goals on a new full
run. A third Lean proof strategy covers the last five complete B results,
again on the original statements. These are retrospective observations.
For B, the 1,056 and 27 results remain the prospective ones.

## Fixed differences from A and B

* The C sample consists of the 14 projects in `sources-C.json`, with
  329 planned translation units including header implementations. Static
  shims in `module.py` supply version strings, an export macro and fixed
  integer typedefs. No project scripts or binaries run. Report failed
  compilations and file patterns without replacing targets.
* Apply [protocol A](PROTOCOL.md) with `module.py extract`. **For complete
  bodies only**, use the LLVM 18 `default<O2>` module pipeline on the
  promoted module. A and B used the local function pass sequence instead.
  Functions that are removed or fail the output whitelist stay recorded
  in extraction losses. This is a full optimization pipeline on the same
  frontend IR, not direct measurement of machine code or a claim about
  every flag passed internally by a production compiler driver.
* The isolated slice policy remains unchanged. Exclude hashes of all
  directed lowered candidate pairs from the pilot, A, A recovery, B and
  B recovery. Keep both quotas, ranking, mutation, semantics and the
  interpreter check. No tuning on yield or proof outcomes.
* Primary outcome is the retained B-style value endpoint with
  `shiftcert.precision`. Report the joint endpoint, whole, isolated,
  source or target IR logical right shifts, their intersections, mixed,
  reorder-only and per-project results. Include every control. Report
  denominators even when zero. Report the original and B portfolios,
  cover only, plain table, certified 0.2 worker, native comparison and
  the three SMT baselines from A. Keep unknowns, timeouts and failures.
* The precision arm gets **one** 10.15-second wall limit per query with
  4 GiB of address space, including previous searches and inline replay.
  The new `--precision` switch in `extend.py` selects it. The default
  continues to run the B portfolio. Replay every conclusive output
  independently in Python and Node.js outside that budget. Keep method
  limits from A, with no re-running individual primary timeouts.
* Repeat the secondary Lean audit via `module.py typed`, first the direct
  pass then the B algebraic pass on all failures. Record original and
  native evaluation dependencies separately. No additional proof changes
  receive primary credit. Link deletion diagnostics apply as in B.
  Any later experiments or repairs must be reported separately.

## Reproduction

Continue after A and B in the same environment. The B recovery wrapper
takes the earlier directories in chronological order. The first command
below constructs a local configuration header, so keep the directory in
place until the experiment is done.

```sh
python3 -m experiments.programs.recover_b "$d/sources" "$d/recovery-B" \
  --earlier "$d/pilot" "$d/A" "$d/recovery" "$d/B"
python3 -m experiments.programs.typed_followup "$d/direct-B" "$d/algebraic-B" "$d/third-B"
python3 -O -m experiments.programs.audit_precision
python3 -m experiments.programs.fetch "$p/sources-C.json" "$d/sources"
python3 -m experiments.programs.module configure "$d/sources"
python3 -m experiments.programs.module extract "$p/sources-C.json" "$d/sources" "$d/C" \
  --exclude "$d/pilot/ledger.jsonl" --exclude "$d/A/ledger.jsonl" \
  --exclude "$d/recovery/ledger.jsonl" --exclude "$d/B/ledger.jsonl" \
  --exclude "$d/recovery-B/ledger.jsonl"
for w in recovery-B C; do
  python3 -m experiments.programs.run "$d/$w/inputs.jsonl" "$d/measure-$w" \
    --native experiments/bitwright/target/release/compare-mba --jobs 6
  python3 -m experiments.programs.extend "$d/$w/inputs.jsonl" "$d/plus-$w" --jobs 6
  python3 -O -m experiments.programs.links "$d/$w/inputs.jsonl" "$d/plus-$w" "$d/links-$w.jsonl"
done
for w in A recovery B recovery-B C; do
  python3 -m experiments.programs.extend "$d/$w/inputs.jsonl" "$d/precision-$w" --precision --jobs 6
done
python3 -m experiments.programs.module typed "$p/sources-C.json" "$d/sources" \
  "$d/C/ledger.jsonl" "$d/direct-C"
python3 -m experiments.programs.module typed "$p/sources-C.json" "$d/sources" \
  "$d/C/ledger.jsonl" "$d/algebraic-C" --retry "$d/direct-C"
```

All artifacts generated from third-party code that include expressions
stay in the local reproduction directory. Source coordinates, provenance
digests, numerical measurements and proof outcomes are publishable.
