# mba-equiv-cert

**Certifying Mixed Boolean-Arithmetic Rewrites with Carry Potentials and Minimum Test Sets**

He-Yu Zhang · Independent Researcher

[Paper](paper/main.pdf) · [Reproduction guide](docs/REPRODUCIBILITY.md) · [Certificate specification](docs/CERTIFICATE_FORMAT.md) · [Lean proofs](formal/) · [Numerical records](paper/data/)

This project checks a proposed replacement for a fixed-width mixed Boolean-arithmetic expression. Supply two expressions and a bit width. The default command returns a checked proof, a counterexample, or an unresolved result. It does not have to trust the method that proposed the replacement.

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

The held-out corpus is biased toward valid identities. On those same inputs, the enlarged Bitwright native comparison proves 2,717. The paper separates the two original SMT baselines from retrospective controls. In the program-derived slice, Z3 covered 127 of 136 queries and the current checker certified 123. Without using the reference answers, a separate restricted search found smaller rewrites for 211 of 330 recursive generator sources. The other 119 sources have no solution in that particular two-term grammar. These are query counts, not a guarantee on new programs.

All held-out pairs can be reconstructed from the bundled generator subset and two local upstream sources. The full historical regression is only partially redistributable. The [separate benchmark repository](https://github.com/PutEgg/mba-equiv-cert-benchmarks/tree/b4e084b71c9af2e488ae4f595d09316cb6e36224) retains its original licensing and historical labels. Re-run the current checker to obtain current labels.

## Version and provenance

This public software revision is `0.2.0`. The research snapshot identifier is `v2.1-frozen`, internal revision `4c3004ac69f3`. [The file manifest](docs/FROZEN_FILES.sha256) identifies the exported producer, checkers, specification and generator input independently of the public Git commit. The Lean work, minimum-set construction, comparisons and reporting scripts are later additions. The [previous public revision](https://github.com/PutEgg/mba-equiv-cert/tree/7755260336ca51e5dbfed5c8b573271545dd1090) remains available for historical comparisons.

See [the spec-level soundness discussion](docs/SOUNDNESS.md), [the theory notes](docs/THEORY.md) and [the glossary](docs/GLOSSARY.md). The author used AI-assisted development and writing as described in the paper. The project code is [MIT licensed](LICENSE). See [third-party notices](THIRD_PARTY_NOTICES.md) for data and dependency terms.
