# Reproducibility Guide

## 1. Environment and Pinned Dependencies

- **OS**: Linux (`x86_64` / WSL2 tested; exact kernel, CPU, solver versions, and `uv pip freeze` snapshot recorded in `docs/ENVIRONMENT.txt`)
- **Python**: `3.11+` (`3.11.18` tested)
- **Node.js**: `v20.12+` / `v22+` (`v22.22.2` tested; required for lossless `JSON.parse` `context.source` in `tools/verify_cert_standalone.mjs`, zero npm packages)

Install pinned Python dependencies from `requirements-lock.txt`:

```bash
python3 -m venv .venv
.venv/bin/pip install -r requirements-lock.txt
```

> **Note on Standalone Certificate Checkers**:
> Both `tools/verify_cert_standalone.py` (2,690 lines, Python stdlib only) and `tools/verify_cert_standalone.mjs` (3,861 lines, Node.js built-in modules only) require **zero** third-party packages.

---

## 2. Command 1 — Out-of-the-Box Small-Scale Reproduction (`< 1` minute)

Runs directly inside this package without external downloads using the bundled `MIT`-licensed `MBA-Obfuscator` samples and synthetic test pairs (`benchmarks/permissive_repro_sample.jsonl`, `120` queries), covering all three verdict classes (`PROVED_EQUAL`, `REFUTED`, `UNKNOWN`), all four certified `cert_type` schemas, and cross-checking every emitted certificate plus tampered controls across **both** standalone Python and Node.js certificate checkers:

```bash
.venv/bin/python scripts/run_small_repro.py --workers 4
.venv/bin/pytest -q
.venv/bin/python paper/verify_claims.py
```

---

## 3. Command 2 — Origin-Licensed Subset and Rebuilt Suite C Reproduction (`~9` minutes on 8 workers)

Because `scripts/run_j2_eval.py --mode full_j2` enforces SHA-256 locks over all primary-evaluation query files—which include upstream sources without original-creator open-source licenses or extracted from commercial binaries (`SaMBA`, `MBA-Blast`, `cobra_oses_all`, `real_cobra_obfuscatorx`, `NeuReduce`, `QSynth`, `MBA-Flatten`)—external users **cannot** run `run_j2_eval.py --mode full_j2` from this package alone.

Instead, `scripts/run_subset_repro.py` reproduces:
1. **Rebuilt Suite C (`69,872` held-out repository test pairs)** after fetching the 55 pinned upstream datasets from their public Git repositories (`scripts/fetch_third_party_datasets.py`) and deterministically rebuilding `data/third_party/splits.jsonl` (`scripts/rebuild_redacted_benchmarks.py`, SHA-256 `5e7e855275f96200043cb2306c66fe8750be3a13509d8325f0712af0ec30cb5e`).
2. **Origin-licensed redistributable subsets of Suites A and B** (`5,193/5,228 = 99.33%` Certified across `6/12` Suite A datasets; `8,491/8,983 = 94.52%` Certified across `6/10` Suite B1 datasets; `8,155/8,523 = 95.68%` Certified on Suite B2) by cloning the separate data-only repository from `https://github.com/PutEgg/mba-equiv-cert-benchmarks` into `../mba-equiv-cert-benchmarks` alongside this package and verifying `MANIFEST.json`:

```bash
# 1. Fetch all 8 pinned upstream repositories & verify all 55 dataset SHA-256 digests,
#    then rebuild data/third_party/splits.jsonl (SHA-256 prefix 5e7e855275f96200)
.venv/bin/python scripts/fetch_third_party_datasets.py
.venv/bin/python scripts/rebuild_redacted_benchmarks.py

# 2. Evaluate rebuilt Suite C (69,872 test rows; 8 isolated workers, 4 GiB RLIMIT_AS, 10.0s budget)
nice -n 10 .venv/bin/python scripts/run_subset_repro.py --suite-c --workers 8 --timeout-s 10.0

# 3. Clone the separate origin-licensed data repository alongside this directory,
#    verify MANIFEST.json SHA-256, and evaluate the Suite A & Suite B subsets
#    (run_subset_repro.py defaults to ../mba-equiv-cert-benchmarks automatically)
git clone https://github.com/PutEgg/mba-equiv-cert-benchmarks.git ../mba-equiv-cert-benchmarks
sha256sum ../mba-equiv-cert-benchmarks/MANIFEST.json
# Expected SHA-256: see results/d06/d06b_sec2_1_subset_manifest.json (/bench_manifest_sha256)
nice -n 10 .venv/bin/python scripts/run_subset_repro.py --workers 8 --timeout-s 10.0
```

> **Clean-Copy Verification Summary (`results/d06/d06c_sec1_12_isolated_repro.json`)**:
> Executed inside a `.git`-free clean package copy (`8` workers, `nice -n 10`, `4 GiB` `RLIMIT_AS`, `409.59 s` total prover runtime, live network clone of all 8 upstream repositories verifying `55/55` dataset SHA-256 digests and `splits.jsonl` SHA-256 `5e7e855275f96200043cb2306c66fe8750be3a13509d8325f0712af0ec30cb5e`):
> - **Suite A redistributable subset (`5,228` rows)**: `5,193/5,228` (`99.33%`) Certified (`5,227/5,228 = 99.98%` Total non-SMT) — `0` certified flips, `0` verdict flips (`18.76 s`).
> - **Suite B1 redistributable subset (`8,983` rows)**: `8,491/8,983` (`94.52%`) Certified (`8,730/8,983 = 97.18%` Total non-SMT; `8,155/8,523 = 95.68%` Certified and `8,270/8,523 = 97.03%` Total non-SMT on Suite B2) — `0` certified flips, `0` verdict flips (`27.67 s`).
> - **Rebuilt Suite C (`69,872` test rows)**: `68,768/69,872` (`98.42%`) Certified (`63,757/63,757` on in-fragment `test_IN`, `5,011/6,115` on out-of-fragment `test_OUT`) — `0` certified flips, `0` certificate verification failures, `0` semantic contradictions, and `8` uncertified Stage 7 (`A4x`) `80 ms` wall-clock cutoff flips (`5` `PROVED_EQUAL -> UNKNOWN` and `3` `UNKNOWN -> PROVED_EQUAL`, giving `5,862/6,115 = 95.86%` Total non-SMT on `test_OUT`, `362.44 s`).

---

## 4. Table-by-Table and Headline-Number Reproducibility Matrix

Requirement tiers:
1. **`Package only`**: Reproducible directly from this exported code package alone (`6` items).
2. **`Package + fetched upstream data`**: Reproducible from this package plus `scripts/fetch_third_party_datasets.py` / public upstream artifacts (`8` items).
3. **`Package + mba-equiv-cert-benchmarks`**: Reproducible from this package plus the separate origin-licensed data repository (`3` items).
4. **`Not externally reproducible as-is`**: Depends on unlicensed/commercial upstream expressions, re-running four external simplifiers (whose outputs can drift near timeouts), or raw certificate shards withheld for license hygiene (`9` items).

| # | Paper Table / Headline Number | Printed Value(s) | Requirement Tier | Clean-Copy Status | Notes / Boundary |
|---:|---|---|---|---|---|
| 1 | `Table 1` (`tab:stages`) & `Table 3` (`tab:sec4-tcb`) — Checker SLOC & SHA-256 | Py `2,712`/`2,367` (`389b563e6ec1`); Node `3,930`/`3,550` (`589bb9c09a3a`) | `Package only` | **Verified** | Checked by `verify_claims.py`, `pytest`, and `run_small_repro.py` |
| 2 | `Table 2` (`tab:worked-example`) — 4-bit carry-automaton certificate | `docs/examples/a6_w4_carry_split.cert.json` (`7` atoms, `7` derivations, `7` potential rows) | `Package only` | **Verified** | Rebuilt & checked by `scripts/build_worked_example.py` |
| 3 | §4 — `364`-case regression, `28`-check mutation analysis, `1,000,000` parser diff & `105,000` small-width oracle | `364/364` (`0` false accepts, `0` divergences); `25/28` mutations detected (`13` non-equal, `12` equal-only, `3` verdict-equivalent); `588,607` shared AST accepts (`0` mismatches); `32,634` accepted pairs exhaustively verified | `Package only` | **Verified** | `scripts/run_d06d_adversarial_eval.py --mode regression --attempts-dir tests/forgery_regression --out-json results/d06/d06f_a6_regression.json`, `scripts/run_checker_mutation_analysis.py --workers 8 --out-json results/d06/d06f_c_mutation_analysis.json`, `scripts/run_parser_differential.py` & `scripts/run_small_width_exhaustive.py` |
| 4 | Out-of-the-box dual-checker & tamper check (`run_small_repro.py`) | `120` permissive/synthetic pairs + tampers (`0` disagreements) | `Package only` | **Verified** | Runs out-of-the-box in `< 30 s` |
| 5 | `Table 9` (`tab:sec1-7-simplifiers`) — 4 simplifier configs | Commits, entry points, flags, `10.0 s` timeout | `Package only` | **Verified** | Generated from `results/d06/d06b_sec1_7_simplifier_invocations.json` |
| 6 | `MANIFEST.json` license tally (`summarize_manifest_licenses.py`) | `55` datasets (`2` permissive MIT, `53` non-redistributable) | `Package only` | **Verified** | Checked directly from `data/third_party/MANIFEST.json` |
| 7 | `Table 4` (`tab:j2-main`) — Suite C `test_IN` | `63,757 / 63,757` (`100.00%`) Certified | `Package + fetched upstream data` | **Verified** | `0` certified flips, `0` verdict flips in clean copy |
| 8 | `Table 4` (`tab:j2-main`) — Suite C `test_OUT` | `5,011 / 6,115` (`81.95%`) Cert; `5,864` (`95.90%`) Total non-SMT | `Package + fetched upstream data` | **Verified** | `0` certified flips (`5,011/6,115`); `8` uncertified `80 ms` Stage 7 flips (`5,862` Total) |
| 9 | `Table 8` (`tab:sec2-4-gt`) — 55-dataset held-out test (`= Suite C`) | `68,768 / 69,872` (`98.42%`) Cert; `69,621` (`99.64%`) Total | `Package + fetched upstream data` | **Verified** | Identical rows to Suite C (`0` certified flips) |
| 10 | `Table 8` (`tab:sec2-4-gt`) — 55-dataset development split | `17,332 / 17,653` (`98.18%`) Cert; `17,585` (`99.61%`) Total | `Package + fetched upstream data` | Unverified | Reconstructible from `splits.jsonl` `split=="dev"`; not re-run in clean copy |
| 11 | `Table 7` (`tab:sec2-2-ablation`) — Suite C (`IN` & `OUT`) ablation | `85.03%` semi-linear + `14.97 pp` carry (`IN`); `97.42%` stateless share (`OUT`) | `Package + fetched upstream data` | Unverified | Per-stage standalone ablation not re-run in clean copy |
| 12 | §6.4 — `cobra_oses_all` 50-row multi-width audit | `44` equal at `4/8`-bit, `6` unequal across `4..64`-bit | `Package + fetched upstream data` | Unverified | Uses `CoBRA` `test/datasets/oses/oses_all.txt`; not re-run in clean copy |
| 13 | §5 — `qsynth_ea_full:232:gamba` CLI reproduction | `GAMBA` `96691c0f1c7f` default flags emit `0 != 1` at `(d=1,e=1)` | `Package + fetched upstream data` | Unverified | Requires cloning `GAMBA` + `qsynth_ea.txt`; not re-run in clean copy |
| 14 | `Table 10` (`tab:sec2-3-census`) — 11 public external corpora rows | `MBA-Solver` `3,019` (`98.64%`) & `59/62` Z3 log; `Alive2`; `lean-mlir`; `SMT-LIB`; `BB-DSE`; `XSmir` | `Package + fetched upstream data` | Unverified | Read-only census over public upstream repos/artifacts; not re-run in clean copy |
| 15 | `Table 5` (`tab:subset-baselines`) — Suite A origin-licensed subset | `5,193 / 5,228` (`99.33%`) Certified (`6/12` datasets) | `Package + mba-equiv-cert-benchmarks` | **Verified** | `0` certified flips, `0` verdict flips in clean copy |
| 16 | `Table 5` (`tab:subset-baselines`) — Suite B1 origin-licensed subset | `8,491 / 8,983` (`94.52%`) Certified (`6/10` datasets) | `Package + mba-equiv-cert-benchmarks` | **Verified** | `0` certified flips, `0` verdict flips in clean copy |
| 17 | `Table 5` (`tab:subset-baselines`) — Suite B2 origin-licensed subset | `8,155 / 8,523` (`95.68%`) Certified (`out != obf`) | `Package + mba-equiv-cert-benchmarks` | **Verified** | `0` certified flips, `0` verdict flips in clean copy |
| 18 | `Table 4` (`tab:j2-main`) — Full Suite A (`11,926` dedup pairs) | `10,477` (`87.85%`) Cert; `96.03%` Total; `32.36%` Bitwuzla | `Not externally reproducible as-is` | Unverified | 6/12 datasets lack origin licenses; requires upstream fetch + re-running 4 simplifiers |
| 19 | `Table 4` (`tab:j2-main`) — Full Suite B1 (`12,011`) & B2 (`11,420`) | B1 `87.74%` Cert vs `57.68%` Z3; B2 `88.22%` Cert | `Not externally reproducible as-is` | Unverified | Includes `cobra_oses_all`, commercial `ObfuscatorX`, `SaMBA`, `qsynth_ea_full` |
| 20 | `Table 4` (`tab:j2-main`) — Full Suite D (`19,590` non-equal mutants) | `0` false `PROVED_EQUAL`, `19,528` (`99.68%`) refuted | `Not externally reproducible as-is` | Unverified | `D1` (`11,926`) & `D2` (`4,667`) mutate full Suites A & B; `D3` (`3,000`) comes from `splits.jsonl` |
| 21 | `Table 3` (`tab:sec4-tcb`) — Full `92,864` dual-checker checks | `90,336` primary + `183` dev genuine + `2,345` tamper/edge (`0` disagreements) | `Not externally reproducible as-is` | Unverified | Raw `90,336` primary certificate `.jsonl.gz` shards embed non-permissive `obf`/`out` strings and are withheld |
| 22 | §5 — `30,087` calibration mutants & `38,668` simplifier-run audit | `0` false `PROVED_EQUAL`; `41` CoBRA internal `FullWidthCheck` rejections | `Not externally reproducible as-is` | Unverified | Uses full four-simplifier run logs |
| 23 | §1, `Table 10` (`50` real-program slices), §7 — Negative results | Neural `60.5%`/`62.5%` vs `89.5%`; `symbolic_v3` `+11/4,667`; real slices `22.0%` vs Z3 `96.0%` | `Not externally reproducible as-is` | Unverified | Real-program cohort includes 7 commercial `ObfuscatorX` binary slices |
| 24 | `Table 6` (`tab:sec2-1-smt300s`) — `300 s` SMT & BDD scaling (`n=400`) | Bw `34.25%->43.75%`, Z3 `40.50%->44.25%`, union `54.25%`, Cert `85.75%` | `Not externally reproducible as-is` | Unverified | Stratified 400-pair sample draws from full Suites A & B (includes unlicensed rows) |
| 25 | `Table 7` (`tab:sec2-2-ablation`) — Full Suites A & B ablation | Stateless share `70.29%` (A), `92.48%` (B1), `92.04%` (B2), `98.20%` (B 7-undecided); `+26.19 pp` / `+6.71 pp` carry | `Not externally reproducible as-is` | Unverified | Evaluated over full Suites A & B (includes unlicensed/commercial rows) |
| 26 | `Table 8` (`tab:sec2-4-gt`) — Hard-instance `obf == tgt` (`3,664` rows) | `3,330` (`90.88%`) Cert vs `9.80%` Bw / `33.22%` Z3 | `Not externally reproducible as-is` | Unverified | Includes `cobra_oses_all`, `real_cobra_obfuscatorx`, and `qsynth_ea_full` |

---

## 5. Measured Wall-Clock Summary (8 Workers, Single-Threaded per Query)

> **Wall-clock note (`1,131.67 s`)**: `results/j2/j2_master_summary.json` records `total_elapsed_s = 1,131.67 s` (`124.58 s` Suite A + `171.69 s` Suite B + `587.82 s` Suite C + `242.00 s` Suite D = `1,126.09 s` worker-pool execution plus `5.58 s` input SHA-256 verification and shard finalization) across `19,590` confirmed Suite D mutants.

| Stage | Scope | Measured Wall-Clock |
|---|---|---:|
| Out-of-the-box small reproduction (`run_small_repro.py`) | `120` queries + dual-checker & tamper checks | `< 1 min` |
| Clean-copy subset + rebuilt Suite C (`run_subset_repro.py`) | Suites A (`5,228`) + B1 (`8,983`) subsets + rebuilt Suite C (`69,872`) | `6 min 50 s` (`409.59 s`) |
| Primary full evaluation (`run_j2_eval.py`, archival workspace) | Suites A (`11,926`), B (`12,011`), C (`69,872`), D (`19,590` confirmed mutants) | `18 min 52 s` (`1,131.67 s`) |
| Dual-checker cross-verification (`run_d06_sec4_4_cross_verify.py`) | `90,336` primary certs + `183` dev certs + `2,345` tamper/edge cases | `24 min 45 s` (`1,485 s`) |
| §6.2 Carry-automaton & stage ablation (`run_d06_sec2_2_ablation.py`) | Suites A, B, C (`test_OUT` + supplemental `test_IN` run) | `29 min 16 s` (`1,756 s`) |
| §6.4 Direct `obf == gt` + hard-instance 10 s SMT (`run_d06_sec2_4_gt_eval.py`) | `87,525` repo rows + `3,664` hard-instance `tgt` rows | `2 h 03 min 39 s` (`7,419 s`) |
| §6.1 Single-run `300 s` SMT scaling + ROBDD (`run_d06_sec2_1_smt_300s.py`) | `400` stratified pairs x (`bitwuzla`, `z3`, `CUDD` ROBDD) | `4 h 43 min 57 s` (`17,037 s`) |
