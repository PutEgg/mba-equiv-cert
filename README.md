# mba-equiv-cert

**Certifying Mixed Boolean-Arithmetic Rewrites with Carry Potentials and Minimum Test Sets**

He-Yu Zhang · Independent Researcher

[Paper](paper/main.pdf) · [Reproduction guide](docs/REPRODUCIBILITY.md) · [Certificate specification](docs/CERTIFICATE_FORMAT.md) · [Lean proofs](formal/) · [Numerical records](paper/data/) · [Public-program experiments](experiments/programs/)

This project checks a proposed replacement for a fixed-width mixed Boolean-arithmetic expression. Supply two expressions and a bit width. The default command returns a checked proof, a counterexample, or an unresolved result. It does not have to trust the method that proposed the replacement.

Release `0.3.1` adds ordinary Clang driver comparisons, the distinction between poison returns and immediate undefined behavior, and certificates for sharing tests across two traces. A test suite that characterizes every affine identity can still miss a change of shift signedness. We compute exact joint hit profiles for signedness and exactness, and the minimum increase needed to make every future basis cover each occupied class. See the [worked example](#what-a-minimum-set-can-miss), [latest protocol](experiments/programs/ORDINARY.md) and [post-study checks](experiments/programs/SUPPLEMENT.md).

## Verify an example without installing a prover

From the checkout root, use Python 3.11 or Node.js 22.22.2. Each checker uses only built-in modules. This example splits the bits of a sum by a mask and its complement.

```sh
python3 -B tools/verify_cert_standalone.py --width 4 \
  --obf '((x+y)&z)+((x+y)&~z)' --out 'x+y' \
  --cert docs/examples/a6_w4_carry_split.cert.json

node tools/verify_cert_standalone.mjs --width 4 \
  --obf '((x+y)&z)+((x+y)&~z)' --out 'x+y' \
  --cert docs/examples/a6_w4_carry_split.cert.json
```

## Try the minimum test set

The following standard-library example displays four assignments, their evaluation matrix and the separating columns for the lower bound. Rechecking a file of points does not run the selection algorithm.

```sh
run_dir=$(mktemp -d)
python3 -B experiments/minimum.py --save "$run_dir/points.json"
python3 -B experiments/minimum.py --points "$run_dir/points.json" \
  --column 0 -1 -1 1 1 --column 0 -1 -1 1 0
python3 -B experiments/local.py --delayed 63 --save "$run_dir/suffix.json"
python3 -B experiments/local.py --delayed 63 --check "$run_dir/suffix.json"
```

The first column of coefficients expresses the identity above. The second omits one mask. It fails at `x=1, y=0, z=0` with residue 15 modulo 16. The delayed-bit example has 63 atoms and computes 64 points in 4,034 extensions without building the product graph.

## What a minimum set can miss

Consider a logical right shift `x >> c` with `0 <= c < 64`. Four inputs suffice to test every affine identity on the source trace `(1,x,c,x >> c)`. An arithmetic right shift agrees on all four. One additional input, `(2^63,63)`, separates the results 1 and `2^64-1`. Five is the exact minimum for the extended trace, even though its binary rank is four. Try the two independent consumers on the same proof.

```sh
d=$(mktemp -d)
python3 -B -m experiments.shift_example --width 64
python3 -B -m experiments.shift_example --width 64 --certificate > "$d/min.jsonl"
python3 -B -O tools/verify_increment.py < "$d/min.jsonl"
node tools/verify_increment.mjs < "$d/min.jsonl"
```

Both should print `VERIFIED`.

The same source also admits minimum sets with four mismatches. A single certificate can verify the source, each separate extension and the entire reachable interval. At width four there are 204,800 unordered minimum sets of actual assignments. This example checks the claim and retrieves set number zero without looking at the changed program. The sampling utility uses the Linux research environment described below.

```sh
d=$(mktemp -d)
python3 -B -m experiments.shift_example --width 4 --bundle > "$d/sample.jsonl"
python3 -B -O tools/verify_trace.py < "$d/sample.jsonl"
node tools/verify_trace.mjs < "$d/sample.jsonl"
python3 -B -m experiments.programs.sample_basis "$d/sample.jsonl" --ticket 0
```

Omit `--ticket 0` to sample uniformly from the minimum sets. A complete set for one dictionary need not detect a change outside that dictionary.

For [constant shifts](docs/SHIFT_FORMAT.md), try an identity that requires the carry out of the three discarded bits.

```sh
d=$(mktemp -d)
a='((x+y)>>3)'
b='(((x>>3)+(y>>3)+(((x&7)+(y&7))>>3))&31)'
python3 -B -m shiftcert --width 8 --left "$a" --right "$b" --cert "$d/proof.json"
python3 -B -O tools/verify_shift.py --width 8 --left "$a" --right "$b" --cert "$d/proof.json"
node tools/verify_shift.mjs --width 8 --left "$a" --right "$b" --cert "$d/proof.json"
```

The [window](docs/WINDOW_FORMAT.md) and [projection](docs/PRECISION_FORMAT.md) rules extend this language. The frozen CLI below keeps its original grammar.

## Generate a certificate

The batch harness targets Linux. The measured environment used WSL2, CPython 3.11.18 and Node.js 22.22.2. Run these commands in a fresh checkout with the pinned packages available.

```sh
python3.11 -m venv .venv
. .venv/bin/activate
python -m pip install -r requirements-lock.txt
python scripts/mba_equiv_cli.py prove --width 64 \
  --obf '(x ^ y) + 2 * (x & y)' --out 'x + y' --cert-out example.cert.json
node tools/verify_cert_standalone.mjs --width 64 \
  --obf '(x ^ y) + 2 * (x & y)' --out 'x + y' --cert example.cert.json
python scripts/run_small_repro.py --workers 4
```

The standard positive path invokes the Python checker inline. Independently replay the certificate on the intended pair before relying on it. The development flags that permit unverified results are documented in [the CLI contract](docs/CLI.md). A refutation must be checked on the original pair. `UNKNOWN` carries no implication about equality.

## What the method checks

- **Scalar carry proofs** attach a residue to each reachable state at each bit position. Coefficients outside the atom machines contribute weights without introducing new state variables.
- **Two minterm proofs and falling factorials** handle formal polynomial identities and null polynomials modulo powers of two.
- **Layered submodules** check that polynomial residuals stay within explicit generator spans and terminate at zero.
- **Equational trees** combine leaves, instantiation, context replacement, symmetry and transitivity on shared syntax.

A separate [minimum test-set experiment](experiments/characteristic.py) returns actual assignments for a fixed atom list. The minimum accounts for nonunit pivots over the word ring. [A second check](experiments/check_sets.py) validates the selected rows against all reachable states. A [suffix construction](experiments/suffix.py) uses the sum of the local state counts to avoid enumerating joint states. Its [local checker](experiments/local_verify.py) needs only the original atom tables and a witness. An [application](experiments/synthesis.py) searches for affine rewrites using at most two terms from the source, with no supplied reference answer. The experiments leave the frozen prover unchanged.

## Evidence and scope

| Data | Query rows | Checked equalities | Interpretation |
|---|---:|---:|---|
| Held-out 64-bit pairs | 2,770 | 2,770 | Positive pairs from three sources, with repeated targets |
| Previously seen regression | 93,809 | 93,731 | Also one exact refutation and 77 unresolved queries |
| Public A and B subsets | 14,211 | 14,210 | Included in the regression above |
| Generator subset | 770 | 770 | Included in the held-out set above |

The held-out corpus is biased toward valid identities. On those same inputs, the enlarged Bitwright native comparison proves 2,717. The paper separates the two original SMT baselines from retrospective controls. In the program-derived slice, Z3 covered 127 of 136 queries and the original checker certified 123. Without using the reference answers, a separate restricted search found smaller rewrites for 211 of 330 recursive generator sources. The other 119 sources have no solution in that particular two-term grammar. All of these numbers refer to the selected queries.

All held-out pairs can be reconstructed from the bundled generator subset and two local upstream sources. The full historical regression is only partially redistributable. The [separate benchmark repository](https://github.com/PutEgg/mba-equiv-cert-benchmarks/tree/b4e084b71c9af2e488ae4f595d09316cb6e36224) retains its original licensing and historical labels. Re-run the current checker to obtain current labels.

## What happened on public programs

Each prospective sample was selected by the author and frozen before acquisition. Results informed later choices. The projects are purposive and there was no independent blinder. The [program guide](experiments/programs/README.md) gives the timing of those decisions, the commands and the numerical records.

| Evaluation | Unit | Frozen result |
|---|---|---|
| I–IV in the paper, A–D in the artifact | 4,294 distinct compiler comparisons, including 115 complete bodies | IV certifies 260/262 value equalities involving logical right shift |
| V (E) | 557 complete literal-count pairs and eight runtime pairs | 553/557 pass the joint check and 7/8 pass full runtime replay |
| VI (F) | 74 literal pairs and one runtime pair without forced retention | 72/74 pass the joint check and the runtime pair exceeds the diagram budget |
| VII (G) | Six changed complete bodies with a runtime logical shift | Both consumers accept 5/6, all against local passes |
| LLVM test suite (H) | Three distinct ordinary driver comparisons with a runtime logical shift | Both consumers accept 2/3, two sources have branches |
| Confirmation (I) | Ten distinct complete comparisons from 30 more repositories | 9/10, including the sole ordinary driver pair |
| Applications (J) | 27 new projects, 1,079 of 1,893 units compiled, four distinct optimization pairs | 1/4, all four from local passes in two projects |
| GCC torture tests (K) | Clang compiled 3,483 of 3,634 files, yielding 14 comparisons including eight ordinary driver pairs | 14/14, including all ten remaining after dropping files shared with H |
| [Clang pipeline L](experiments/programs/PIPELINE.md) | 37 changed pairs in 14 repositories, one ordinary driver comparison | 34/37 forward checks and 29/37 paired suites |
| [Intermediate states M](experiments/programs/MILESTONES.md) | 20 comparisons before name loss, no eligible new driver pair | 15/20 direct proofs, 19/20 Alive2, 14/20 paired suites after the scheduled extension |
| [Retention N](experiments/programs/ROOTS.md) | Six optimizations, two ordinary and four with retained names | 6/6 forward checks, 12/12 suite views and 21/30 controlled profiles |
| [Ordinary driver O](experiments/programs/ORDINARY.md) | 7,713 C units in 464 repositories yield 15 changed pairs in 11 repositories | 14/15 isolated forward checks, 12/12 strict, 22/30 dedicated suite views, 29/38 controlled profiles |

The [J and K protocol](https://github.com/PutEgg/mba-equiv-cert/tree/4e7365cef549df14c4e0e02d1151732061687027/experiments/programs/LOCKED.md) measures verification of complete returns. All three matched strategies accepted the same 15 of 18 transformations. Alive2 verified all 18. A clean repeat reproduced all seven selection and statement files byte for byte. In a **follow-up**, separating count conditions from data normalization recovered the three product cases. A width lemma admitted one additional ordinary driver comparison in JPEG XR. The original misses and exclusions remain in the tables. These checks cover an acyclic integer fragment. They do not cover memory, loops or general source-language semantics.

### Ordinary optimization and refinement

The latest study found ten variable logical shifts only at the optimized endpoint. The 20 positions across both endpoints admit 695 of 719 in-range distance choices with checked witnesses and upper bounds. Alive2 proves 15 forward and 14 reverse comparisons of unmodified modules from the chosen SSA stage to driver output. One byte helper changes from poison to a value on 65,536 inputs. The original raw stack queries all encounter tool errors. The private-slot TBAA control is a separate experiment.

[First results](experiments/programs/holdout-O/first/) and the [repeat](experiments/programs/holdout-O/repeat/) agree on all outcomes and suite sizes. The [ten changed fields](experiments/programs/holdout-O/differences.csv) concern one successful proof schedule and associated sizes and digests. The separate [follow-up](experiments/programs/SUPPLEMENT.md) completes the two missing outcome counts and nine remaining intervention views. Keep the original 29/38 score distinct from the eventual 38/38.

### Deliberate changes to shifts

The second experiment changes one runtime logical right shift to arithmetic, keeping all operands, guards and control flow. A detected difference concerns this deliberate intervention. The original compiler is not responsible for the substitution.

* Earlier traces from F–H require 288 new coverage equations for the changed words, compared with 1,864 on rebuilding the triangular constraints. The chosen sets detect 51 of 99 changes. Four are detected by every minimum. Retrospective replay on those 288 traces and all 19 complete controls from I verifies 306/307 full certificates automatically and one with a manual cut.
* In J and K the two consumers jointly verify the source minimum, the minima after adding the new word or the failure bit separately, and the hit interval on **4/9 and 24/26** controls. Follow-up checks close the seven misses. Ordinary Lean proofs check the word-level comparisons on the 18 transformations, 35 controls and two additional cases. Neither extraction nor the computation of sampling probabilities is formalized end to end.
* **Detection can go either way.** In the 22 differing returns a uniform minimum is more likely than an equal-sized uniform random subset to expose 14 changes, and less likely to expose eight. Seventeen comparisons use exact probabilities and five use deterministic intervals. For four rare changes an equal-sized random subset has probability below `2.2e-8`. Matching branch counts explains most of the difference. The analysis is retrospective.

In the earlier four-block `doMask256` example, only about one in 17 million legal inputs reveals a change. A uniform 12-point minimum detects it with probability **93.973%**. Random tests matched on the branch quotas reach **88.917%**. An unrestricted uniform set of 12 distinct inputs has probability `6.9290e-7`. The [hit distribution](experiments/programs/holdout-JK/followup/field/distribution.csv) counts actual sets at every number of hits. Each probability assumes the stated sampling law.

Recount the published results using only Python 3.11 and the checkout. The last command is the slower independent check of the probability calculations.

```sh
python3 -B paper/verify_claims.py
python3 -B -m experiments.programs.law_report
python3 -B -m experiments.programs.audit_law
```

## Version and provenance

This public software revision is `0.3.1`. The research snapshot identifier is `v2.1-frozen`, internal revision `4c3004ac69f3`. [The file manifest](docs/FROZEN_FILES.sha256) identifies the exported producer, checkers, specification and generator input independently of the public Git commit. The Lean work, minimum-set construction, comparisons and reporting scripts are later additions. The [previous public revision](https://github.com/PutEgg/mba-equiv-cert/tree/d7ba2d24c83ee074c88f3af3fb53a9320f1b7215) remains available for historical comparisons.

See [the spec-level soundness discussion](docs/SOUNDNESS.md), [the theory notes](docs/THEORY.md) and [the glossary](docs/GLOSSARY.md). The author used AI-assisted development and writing as described in the paper. The project code is [MIT licensed](LICENSE). See [third-party notices](THIRD_PARTY_NOTICES.md) for data and dependency terms.
