# mba-equiv-cert

Software, certificate format specification, and standalone certificate checkers accompanying the paper *"Certified Modular Equivalence Checking for Mixed Boolean-Arithmetic Simplifiers via Layered Carry Automata and Canonical Polynomials"*.

- **Author**: He-Yu Zhang (Independent Researcher)
- **Version**: `0.1.0`
- **Repository**: `https://github.com/PutEgg/mba-equiv-cert`
- **Origin-Licensed Benchmark Subset Repository**: `https://github.com/PutEgg/mba-equiv-cert-benchmarks`
- **License**: MIT ([`LICENSE`](LICENSE); bundled data and prototype notices in [`THIRD_PARTY_NOTICES.md`](THIRD_PARTY_NOTICES.md))

## Overview

This repository provides a non-SMT modular equivalence checker and **two standalone zero-dependency certificate checkers** (one in Python using only the Python standard library, and one in Node.js using only built-in Node.js modules) for fixed-width $w$-bit Mixed Boolean-Arithmetic (MBA) expressions over $(\mathbb{Z}/2^w\mathbb{Z})^t$:

1. **Carry Automaton + Backward Potential (`A6_CARRY_AUTOMATON_POTENTIAL`)**: Layered deterministic Mealy bit-automata verified via local bisimulation maps and a backward potential recurrence $U[i][q] \pmod{2^{w-i}}$.
2. **Minterm-Polynomial Normal Form (`RULE1_SYNTACTIC_MINTERM_POLY` & `RULE1_ATOM_SIMP_MINTERM_POLY`)**: Outer polynomial expansion over 1-bit Boolean minterms, opaque bitwise subtrees, and carry-automaton-simplified bitwise sub-DAGs.
3. **Falling-Factorial Normal Form (`RULE2_FALLING_FACTORIAL`)**: Exact Stirling conversion from power monomials to multivariate falling factorials verified via Singmaster / Hungerbühler–Specker 2-adic valuation bounds.

Every query that the CLI answers receives one of three verdicts (the exit codes shown are those of the `prove` subcommand; `batch` writes one verdict per output row and has its own exit codes, and a run that ends in an error reports no verdict for the affected query; see [`docs/CLI.md`](docs/CLI.md), Section 1):
- `PROVED_EQUAL` (exit `0`) — accompanied by a machine-checked proof certificate in certified mode,
- `REFUTED` (exit `10`) — accompanied by a concrete counterexample confirmed on the original pair,
- `UNKNOWN` (exit `20`) — accompanied by an explicit reason string.

## Status and Scope

- **Research prototype**: This package is version `0.1.0` of a research prototype accompanying the paper above; command-line options, Python interfaces, and internal modules may change in future revisions.
- **Certified fragment**: Certificates cover the fixed-width operator fragment defined in Section 2 of the paper (`+`, `-`, unary `-`, `*`, `~`, `&`, `|`, `^`, constant left shifts `<<` whose constant shift subexpression evaluates in exact integers into $[0, 2^w - 1]$, and constant-exponent integer powers `**`), provided variable-by-variable products do not occur beneath bitwise operators.
- **Out of scope**: Variable-by-variable products nested inside bitwise operators; logical or arithmetic right shifts (`>>`), bitwise rotations, and division or remainder (`//`, `%`); and mixed-bitwidth or memory-array formulas. Performance on real-program slices is reported in Limitation 1 (Section 7) of the paper.
- **What counts as a certified verdict**: Certified equivalence is defined by the standalone certificate checkers—a result counts as certified only when **both** `tools/verify_cert_standalone.py` and `tools/verify_cert_standalone.mjs` accept the certificate (as a library module, only `verify_certificate`/`verifyCertificate`, `parse_standalone`/`parseStandalone`, and the CLI are public entry points). In default mode, the CLI (`scripts/mba_equiv_cli.py`) requires both expressions to be accepted by `parse_standalone(expr, w)` and verifies the emitted certificate with the standalone Python checker before reporting `PROVED_EQUAL` (`"certified": true`). Under `--no-verify-cert` / `--no-verify-certs` (which skip online certificate verification), `PROVED_EQUAL` always sets `"certified": false`; under `--allow-uncertified`, `PROVED_EQUAL` from an uncertified fallback stage carries no certificate and sets `"certified": false`, whereas `PROVED_EQUAL` from a certified stage is still verified as usual and sets `"certified": true` unless `--no-verify-cert(s)` is also passed (each output's `"certified"` field is authoritative); even under those flags, any `PROVED_EQUAL` on a pair rejected by `parse_standalone(expr, w)` is downgraded to `UNKNOWN` (`outside_certificate_language:...`), whereas `REFUTED` counterexamples are confirmed on the original pair by the reference modular evaluator modulo $2^w$ (see [`docs/CLI.md`](docs/CLI.md) for full details and worker error reasons `prover_internal_error:*` and `worker_died:*`). Calling `prove_joint_pair` in `src/` directly as a Python library bypasses the CLI language gate and certificate check and does not produce a certified verdict.
- **Unmechanized checkers and adversarial review**: Neither standalone checker has been verified inside a proof-assistant kernel. Two rounds of pre-release adversarial review tested both standalone checkers and the CLI: the first round found and repaired two checker defects that allowed non-equivalent inputs to be accepted, and the second round found zero accepted non-equivalent pairs on either checker while identifying specification-consistency and polynomial-addition cap tightenings on the checkers plus non-default CLI flag bypasses on out-of-language inputs, all of which have been repaired (see Section 4 of the paper, [`docs/CLI.md`](docs/CLI.md), and [`docs/SOUNDNESS.md`](docs/SOUNDNESS.md)). Adversarial testing does not guarantee the absence of remaining bugs.

## Quick Start

```bash
# 1. Create virtual environment and install pinned dependencies
python3 -m venv .venv
.venv/bin/pip install -r requirements-lock.txt

# 2. Prove a pair and write a JSON certificate
.venv/bin/python scripts/mba_equiv_cli.py prove \
  --obf "(x ^ y) + 2 * (x & y)" \
  --out "x + y" \
  --width 64 \
  --cert-out example.cert.json

# 3. Verify the certificate with both zero-dependency certificate checkers
python3 tools/verify_cert_standalone.py \
  --obf "(x ^ y) + 2 * (x & y)" --out "x + y" --width 64 --cert example.cert.json

node tools/verify_cert_standalone.mjs \
  --obf "(x ^ y) + 2 * (x & y)" --out "x + y" --width 64 --cert example.cert.json

# 4. Run the out-of-the-box reproduction, unit tests, and paper claim check
.venv/bin/python scripts/run_small_repro.py --workers 4
.venv/bin/pytest -q
.venv/bin/python paper/verify_claims.py
```

Note: `run_small_repro.py`, `pytest`, `verify_claims.py`, and the standalone certificate checkers run in any directory without `.git`, whereas scripts that regenerate summary JSON artifacts record commit provenance via `git rev-parse HEAD` and must be run inside a git clone.

## Documentation

- CLI commands & exit codes: [`docs/CLI.md`](docs/CLI.md)
- Self-contained certificate format & verification algorithms: [`docs/CERTIFICATE_FORMAT.md`](docs/CERTIFICATE_FORMAT.md)
- Carry-automaton & backward-potential mathematical theory and proofs: [`docs/THEORY.md`](docs/THEORY.md)
- Checker-level soundness argument & lemma proof-status table: [`docs/SOUNDNESS.md`](docs/SOUNDNESS.md)
- Worked 4-bit carry-automaton certificate example: [`docs/examples/a6_w4_carry_split.cert.json`](docs/examples/a6_w4_carry_split.cert.json)
- Small-scale & benchmark-subset reproduction guide: [`docs/REPRODUCIBILITY.md`](docs/REPRODUCIBILITY.md)
- Source code provenance & 8-line similarity scan: [`docs/CODE_PROVENANCE.md`](docs/CODE_PROVENANCE.md)
- Glossary of internal stage, file, and JSON identifiers: [`docs/GLOSSARY.md`](docs/GLOSSARY.md)
- Evaluation hardware & pinned package snapshot: [`docs/ENVIRONMENT.txt`](docs/ENVIRONMENT.txt)
- Third-party notices & dataset provenance: [`THIRD_PARTY_NOTICES.md`](THIRD_PARTY_NOTICES.md) and [`data/third_party/MANIFEST.json`](data/third_party/MANIFEST.json)
