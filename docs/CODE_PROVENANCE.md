# Scope of the archived comparison

The scan below was reported for the [previous public tree](https://github.com/PutEgg/mba-equiv-cert/tree/7755260336ca51e5dbfed5c8b573271545dd1090). Its file counts and findings apply only to that snapshot. It does not cover the subsequent software additions or the current manuscript. Current snapshot hashes are in [FROZEN_FILES.sha256](FROZEN_FILES.sha256).

---

**Scan result: Across all exported code files (`102` files), mechanical comparison against eight upstream MBA repositories (`98,897` indexed 8-line windows) found `0` contiguous 8-line verbatim matches, `0` fuzzy (`>= 0.85`) matches, and `2` token-skeleton 8-line matches (`2` against GPL-3.0 repositories, `0` against other upstream repositories); every token-skeleton match was inspected line-by-line by human review and confirmed to be an incidental idiom coincidence (listed below), and this package is distributed under the MIT License.**

# Source Code Provenance and Mechanical Similarity Scan

## 1. Mechanical 8-Line Similarity Scan Summary

- **Scope**: Every code file shipped in this package (`src/`, `tools/`, `scripts/`, `tests/`, `explore/`, `paper/`, and `third_party/mba_neurosym_snapshot/`).
- **Method**: Comments, standalone docstrings, and formatting whitespace are stripped from both target and upstream files. Every non-boilerplate 8-line sliding window is checked against all eight upstream MBA repositories below via (1) exact normalized 8-line equality, (2) identifier/literal-skeleton 8-line equality (minimum skeleton length `64` characters, with no raw-identifier similarity filter), and (3) position-independent candidate retrieval (sharing `>= 3` normalized lines, `>= 4` skeleton lines, or `>= 4` whitespace-token 3-grams) followed by `difflib.SequenceMatcher(..., autojunk=False).ratio() >= 0.85`.
- **Live control verification**: `6/6` positive controls (verbatim copy, full identifier renaming with added comments and altered whitespace, middle-line replacement, middle-line insertion, and `>200`-character windows under both full identifier renaming and middle-line replacement across `GAMBA` and `SiMBA`) matched and `1/1` unrelated negative control produced `0` matches in the same scan pass.
- **Total upstream 8-line windows indexed**: `98,897` (`73,827` windows = `74.65%` have length `>= 200` chars, evaluated with `autojunk=False`).
- **Matches found across exported code files**: `2` (`0` verbatim 8-line, `0` fuzzy `>= 0.85`, `2` token-skeleton: `2` against GPL-3.0 repositories, `0` against other upstream repositories; all `2` manually inspected and confirmed incidental).
- **External runtime packages (installed separately via `pip` or system packages, not bundled in source)**: `z3-solver` (MIT), `bitwuzla` (MIT), `cvc5` (BSD-3-Clause), `egglog` (MIT), `dd` (BSD-3-Clause; optional `dd.cudd` bindings use CUDD BSD-3-Clause), and `numpy` (BSD-3-Clause).

## 2. What This Scan Cannot Detect

An 8-line sliding-window comparison over normalized lines and token skeletons has three inherent boundaries:

1. **Cross-language translations**: `Simplifier` and `MSiMBA` are written primarily in C#, and `CoBRA` is written primarily in C++/Rust, whereas this package is written in Python and JavaScript. Rewriting C# or C++ logic into idiomatic Python produces different token skeletons and will not match an 8-line syntax/skeleton comparison.
2. **Conceptual re-implementations**: Implementing a published mathematical algorithm or rewrite strategy from its paper description without copying source lines is outside the scope of textual or token-skeleton matching.
3. **Short fragments (`< 8` lines)**: Expressions, single-line identities, or helper idioms shorter than eight substantive normalized lines are not flagged by an 8-line sliding window.

## 3. Upstream Repositories Scanned

| Upstream Repository | Pinned Commit | Upstream License | Source Files Scanned | Normalized Code Lines | Indexed 8-Line Windows | Matches Found |
|---|---|---|---:|---:|---:|---:|
| `GAMBA` | `96691c0f1c7f` | GPL-3.0-only | 12 | 6504 | 6388 | 2 |
| `SiMBA` | `228179970f59` | GPL-3.0-only | 3 | 780 | 751 | 0 |
| `Simplifier` | `813cdc7cdb34` | GPL-3.0-only | 89 | 36589 | 31470 | 0 |
| `MSiMBA` | `7a0fa6d24f21` | GPL-3.0-only | 72 | 10603 | 8363 | 0 |
| `CoBRA` | `af44b8ad7c8e` | Apache-2.0 | 227 | 50362 | 45590 | 0 |
| `MBA-Blast` | `ceb12c28ac25` | UNSPECIFIED (no LICENSE file in upstream repository) | 21 | 2358 | 2175 | 0 |
| `MBA-Solver` | `c76231aadb8b` | GPL-3.0 (paper/license file in repository) | 38 | 3730 | 3389 | 0 |
| `SaMBA` | `74ccd067f9d0` | UNSPECIFIED (no LICENSE file in upstream repository) | 7 | 837 | 771 | 0 |

### Detected Matches (`>= 8` Lines; Manually Inspected)

| Kind | Similarity | Target File | Target Lines | Upstream Repo | Upstream File | Upstream Lines | Human-Review Explanation |
|---|---:|---|---|---|---|---|---|
| `skeleton_8line` | 0.4292 | `scripts/run_d06c_recomputations.py` | `100-107` | `GAMBA` | `experiments/tests.py` | `61-68` | Eight consecutive integer counter initializations to zero (`var = 0`) with no shared variable names or surrounding logic; manually inspected and confirmed incidental. |
| `skeleton_8line` | 0.2949 | `scripts/run_subset_repro.py` | `82-90` | `GAMBA` | `experiments/tests.py` | `61-68` | Eight consecutive integer counter initializations to zero (`var = 0`) with no shared variable names or surrounding logic; manually inspected and confirmed incidental. |

## 4. Exported File-by-File Provenance Table

| File Path | SHA-256 (12) | Lines | Provenance | `>=8`-Line Matches | Notes |
|---|---:|---:|---|---:|---|
| `src/__init__.py` | `12fbc990fd06` | 1 | Original to this project | 0 | Project-authored equivalence checker, parser, evaluator, or SMT-baseline wrapper module. |
| `src/a4x_wrapper.py` | `cd7e571eecef` | 206 | Original to this project | 0 | Adapter invoking non-SMT algebraic checks in `third_party/mba_neurosym_snapshot/` with SMT entry points disabled. |
| `src/automata.py` | `4c1c4eab01cd` | 1310 | Original to this project | 0 | Layered carry Mealy determinization, backward quotient minimization, and modulo-2^{w-i} potential dynamic programming (implements mathematical framework citing Zhou 2007 and Skees 2024 for stateless special cases; zero upstream code). |
| `src/bdd_prover.py` | `e39f3f7869a8` | 452 | Original to this project | 0 | Baseline ROBDD prover built on the Python `dd` / `dd.cudd` packages. |
| `src/cert_verify/__init__.py` | `08490a9bf567` | 14 | Original to this project | 0 | Modular Python certificate checker package implementing `docs/CERTIFICATE_FORMAT.md`. |
| `src/cert_verify/common_parse.py` | `4f6ccf2ac1d2` | 528 | Original to this project | 0 | Modular Python certificate checker package implementing `docs/CERTIFICATE_FORMAT.md`. |
| `src/cert_verify/verify_a6.py` | `fd7980528f8a` | 983 | Original to this project | 0 | Modular Python certificate checker package implementing `docs/CERTIFICATE_FORMAT.md`. |
| `src/cert_verify/verify_cert.py` | `c44a7a224882` | 64 | Original to this project | 0 | Modular Python certificate checker package implementing `docs/CERTIFICATE_FORMAT.md`. |
| `src/cert_verify/verify_rule1.py` | `8c8f2e6741b7` | 539 | Original to this project | 0 | Modular Python certificate checker package implementing `docs/CERTIFICATE_FORMAT.md`. |
| `src/cert_verify/verify_rule2.py` | `7fb3e70c5e67` | 272 | Original to this project | 0 | Modular Python certificate checker package implementing `docs/CERTIFICATE_FORMAT.md`. |
| `src/eval_ref.py` | `a386c7170eba` | 278 | Original to this project | 0 | Project-authored equivalence checker, parser, evaluator, or SMT-baseline wrapper module. |
| `src/ir.py` | `bf26f963d452` | 405 | Original to this project | 0 | Project-authored equivalence checker, parser, evaluator, or SMT-baseline wrapper module. |
| `src/joint/__init__.py` | `44d6bb07ce1d` | 8 | Original to this project | 0 | Project-authored equivalence checker, parser, evaluator, or SMT-baseline wrapper module. |
| `src/joint/a4x_stage.py` | `9fd2d9d90484` | 55 | Original to this project | 0 | Project-authored equivalence checker, parser, evaluator, or SMT-baseline wrapper module. |
| `src/joint/a6_cert.py` | `b9023c0b6adc` | 1223 | Original to this project | 0 | Project-authored equivalence checker, parser, evaluator, or SMT-baseline wrapper module. |
| `src/joint/common.py` | `ac8c0618ffae` | 287 | Original to this project | 0 | Project-authored equivalence checker, parser, evaluator, or SMT-baseline wrapper module. |
| `src/joint/dispatcher.py` | `d65e19e24ea8` | 304 | Original to this project | 0 | Project-authored equivalence checker, parser, evaluator, or SMT-baseline wrapper module. |
| `src/joint/howell.py` | `4d4a2eb993f3` | 184 | Original to this project | 0 | Howell normal form modulo 2^w from algebraic specification (Storjohann 2000; Muller-Olm and Seidl 2007). |
| `src/joint/n1_fallback.py` | `81e1fd599b6e` | 539 | Original to this project | 0 | Project-authored equivalence checker, parser, evaluator, or SMT-baseline wrapper module. |
| `src/joint/n1d_local.py` | `4e6850081979` | 823 | Original to this project | 0 | Project-authored equivalence checker, parser, evaluator, or SMT-baseline wrapper module. |
| `src/joint/rule1.py` | `b97f896ec961` | 596 | Original to this project | 0 | 1-bit Boolean minterm-polynomial normalization from mathematical specification. |
| `src/joint/rule2.py` | `60ba299093ff` | 291 | Original to this project | 0 | Univariate and multivariate falling-factorial canonical reduction modulo 2^w (implements mathematical criterion of Singmaster 1974 and Hungerbuhler-Specker 2006; zero upstream code). |
| `src/parser.py` | `9caaac1e76c4` | 205 | Original to this project | 0 | Project-authored equivalence checker, parser, evaluator, or SMT-baseline wrapper module. |
| `src/slow_ref.py` | `9ca2622a8ea5` | 301 | Original to this project | 0 | Project-authored equivalence checker, parser, evaluator, or SMT-baseline wrapper module. |
| `src/smt.py` | `491013571f34` | 335 | Original to this project | 0 | Project-authored equivalence checker, parser, evaluator, or SMT-baseline wrapper module. |
| `tools/verify_cert_standalone.mjs` | `589bb9c09a3a` | 3930 | Original to this project | 0 | Single-file zero-dependency Node.js certificate checker implementing `docs/CERTIFICATE_FORMAT.md` (initially written from the specification and 20 sample certificates; repaired alongside the Python checker from the revised specification). |
| `tools/verify_cert_standalone.py` | `389b563e6ec1` | 2712 | Original to this project | 0 | Single-file zero-dependency Python certificate checker implementing `docs/CERTIFICATE_FORMAT.md`. |
| `scripts/build_redistributable_bench_data.py` | `60574bfce4ad` | 549 | Original to this project | 0 | Project-authored CLI, dataset-fetch/rebuild, benchmark evaluation, or reproducibility script. |
| `scripts/build_splits_and_classify.py` | `fa52909c979d` | 171 | Original to this project | 0 | Project-authored CLI, dataset-fetch/rebuild, benchmark evaluation, or reproducibility script. |
| `scripts/build_track2_readonly_benchmarks.py` | `70778b08685d` | 337 | Original to this project | 0 | Project-authored CLI, dataset-fetch/rebuild, benchmark evaluation, or reproducibility script. |
| `scripts/build_worked_example.py` | `533c8a23f0f8` | 248 | Original to this project | 0 | Project-authored CLI, dataset-fetch/rebuild, benchmark evaluation, or reproducibility script. |
| `scripts/fetch_third_party_datasets.py` | `0b32aef779d6` | 177 | Original to this project | 0 | Project-authored CLI, dataset-fetch/rebuild, benchmark evaluation, or reproducibility script. |
| `scripts/joint_cli.py` | `9c84d09786fb` | 119 | Original to this project | 0 | Project-authored CLI, dataset-fetch/rebuild, benchmark evaluation, or reproducibility script. |
| `scripts/mba_equiv_cli.py` | `efa0fc4e91b6` | 789 | Original to this project | 0 | Project-authored CLI, dataset-fetch/rebuild, benchmark evaluation, or reproducibility script. |
| `scripts/prove_cli.py` | `cf1abddf8f3f` | 113 | Original to this project | 0 | Project-authored CLI, dataset-fetch/rebuild, benchmark evaluation, or reproducibility script. |
| `scripts/rebuild_redacted_benchmarks.py` | `a7adb84772ed` | 83 | Original to this project | 0 | Project-authored CLI, dataset-fetch/rebuild, benchmark evaluation, or reproducibility script. |
| `scripts/run_checker_mutation_analysis.py` | `562497f2c09a` | 1514 | Original to this project | 0 | Project-authored CLI, dataset-fetch/rebuild, benchmark evaluation, or reproducibility script. |
| `scripts/run_d06_sec2_1_smt_300s.py` | `a7d5cc09562b` | 1065 | Original to this project | 0 | Project-authored CLI, dataset-fetch/rebuild, benchmark evaluation, or reproducibility script. |
| `scripts/run_d06_sec2_2_ablation.py` | `02198d40aaa0` | 1191 | Original to this project | 0 | Project-authored CLI, dataset-fetch/rebuild, benchmark evaluation, or reproducibility script. |
| `scripts/run_d06_sec2_3_realworld_census.py` | `e779b3a89f97` | 1468 | Original to this project | 0 | Project-authored CLI, dataset-fetch/rebuild, benchmark evaluation, or reproducibility script. |
| `scripts/run_d06_sec2_4_gt_eval.py` | `4700349a9e2b` | 1201 | Original to this project | 0 | Project-authored CLI, dataset-fetch/rebuild, benchmark evaluation, or reproducibility script. |
| `scripts/run_d06_sec3_unsound_audit.py` | `533a0fb6154f` | 452 | Original to this project | 0 | Project-authored CLI, dataset-fetch/rebuild, benchmark evaluation, or reproducibility script. |
| `scripts/run_d06_sec4_4_cross_verify.py` | `191c21a4ebc8` | 596 | Original to this project | 0 | Project-authored CLI, dataset-fetch/rebuild, benchmark evaluation, or reproducibility script. |
| `scripts/run_d06b_sec1_3_1_4_1_7.py` | `94d2ea97d94b` | 854 | Original to this project | 0 | Project-authored CLI, dataset-fetch/rebuild, benchmark evaluation, or reproducibility script. |
| `scripts/run_d06c_recomputations.py` | `cc2799da0645` | 425 | Original to this project | 1 | Project-authored CLI, dataset-fetch/rebuild, benchmark evaluation, or reproducibility script. |
| `scripts/run_d06d_a8_corpus_and_reverify.py` | `8924838b5a46` | 1176 | Original to this project | 0 | Project-authored CLI, dataset-fetch/rebuild, benchmark evaluation, or reproducibility script. |
| `scripts/run_d06d_adversarial_eval.py` | `13be8084143d` | 443 | Original to this project | 0 | Project-authored CLI, dataset-fetch/rebuild, benchmark evaluation, or reproducibility script. |
| `scripts/run_d06d_sec1_6_accounting.py` | `d541fa849254` | 190 | Original to this project | 0 | Project-authored CLI, dataset-fetch/rebuild, benchmark evaluation, or reproducibility script. |
| `scripts/run_j1_eval.py` | `a0bda2395bb5` | 1375 | Original to this project | 0 | Project-authored CLI, dataset-fetch/rebuild, benchmark evaluation, or reproducibility script. |
| `scripts/run_j2_eval.py` | `fe377edb3c43` | 2675 | Original to this project | 0 | Project-authored CLI, dataset-fetch/rebuild, benchmark evaluation, or reproducibility script. |
| `scripts/run_parser_differential.py` | `397d9e04b2a8` | 878 | Original to this project | 0 | Project-authored CLI, dataset-fetch/rebuild, benchmark evaluation, or reproducibility script. |
| `scripts/run_s1_dev_audit.py` | `5f60aadab30e` | 520 | Original to this project | 0 | Project-authored CLI, dataset-fetch/rebuild, benchmark evaluation, or reproducibility script. |
| `scripts/run_s1g_mutated_64bit.py` | `9da0c69d2a06` | 485 | Original to this project | 0 | Project-authored CLI, dataset-fetch/rebuild, benchmark evaluation, or reproducibility script. |
| `scripts/run_s2_eval.py` | `d8dd08b7607b` | 900 | Original to this project | 0 | Project-authored CLI, dataset-fetch/rebuild, benchmark evaluation, or reproducibility script. |
| `scripts/run_small_repro.py` | `a6e8b6f1f073` | 290 | Original to this project | 0 | Project-authored CLI, dataset-fetch/rebuild, benchmark evaluation, or reproducibility script. |
| `scripts/run_small_width_exhaustive.py` | `26896139ba33` | 816 | Original to this project | 0 | Project-authored CLI, dataset-fetch/rebuild, benchmark evaluation, or reproducibility script. |
| `scripts/run_subset_repro.py` | `e92c41935076` | 386 | Original to this project | 1 | Project-authored CLI, dataset-fetch/rebuild, benchmark evaluation, or reproducibility script. |
| `scripts/scan_code_provenance.py` | `b780fbb91eb4` | 1148 | Original to this project | 0 | Project-authored CLI, dataset-fetch/rebuild, benchmark evaluation, or reproducibility script. |
| `scripts/summarize_d06c_isolated_repro.py` | `1b0525920ced` | 198 | Original to this project | 0 | Project-authored CLI, dataset-fetch/rebuild, benchmark evaluation, or reproducibility script. |
| `scripts/summarize_manifest_licenses.py` | `e20d5278a8cd` | 85 | Original to this project | 0 | Project-authored CLI, dataset-fetch/rebuild, benchmark evaluation, or reproducibility script. |
| `scripts/upstream_repos.py` | `6fe178783710` | 104 | Original to this project | 0 | Project-authored CLI, dataset-fetch/rebuild, benchmark evaluation, or reproducibility script. |
| `tests/test_checker_r3_tightening.py` | `8aa60f3fa170` | 196 | Original to this project | 0 | Project-authored unit and regression test suite. |
| `tests/test_cli_hardening_matrix.py` | `fb7dcce2aad9` | 374 | Original to this project | 0 | Project-authored unit and regression test suite. |
| `tests/test_core.py` | `b36348a0383e` | 161 | Original to this project | 0 | Project-authored unit and regression test suite. |
| `tests/test_d06_cli_and_tcb.py` | `6654c7681e52` | 292 | Original to this project | 0 | Project-authored unit and regression test suite. |
| `tests/test_forgery_regression.py` | `2c6bf22194cc` | 181 | Original to this project | 0 | Project-authored unit and regression test suite. |
| `tests/test_joint_j1.py` | `ea4fa2b73b5f` | 800 | Original to this project | 0 | Project-authored unit and regression test suite. |
| `tests/test_small_width_exhaustive.py` | `35fbce2835ca` | 31 | Original to this project | 0 | Project-authored unit and regression test suite. |
| `tests/test_upstream_repos.py` | `12fc26a50cc8` | 115 | Original to this project | 0 | Project-authored unit and regression test suite. |
| `explore/n1_regular/bruteforce_ref.py` | `6ea98ea1933c` | 100 | Original to this project | 0 | Project-authored exploratory prototype script. |
| `explore/n1_regular/linear_rep.py` | `1e042b6f368b` | 1162 | Original to this project | 0 | Project-authored exploratory prototype script. |
| `explore/n1_regular/make_n1_summary.py` | `35d42322faa3` | 123 | Original to this project | 0 | Project-authored exploratory prototype script. |
| `explore/n1_regular/run_n1_2_small_width.py` | `e03d42841bb4` | 380 | Original to this project | 0 | Project-authored exploratory prototype script. |
| `explore/n1_regular/run_n1_3_dev_census.py` | `db7074ee990c` | 192 | Original to this project | 0 | Project-authored exploratory prototype script. |
| `explore/n1_regular/run_n1_4_ablation_mut64.py` | `82a7699c9f40` | 138 | Original to this project | 0 | Project-authored exploratory prototype script. |
| `explore/n1_regular/run_n1_4_dev64.py` | `4fa743fc1382` | 296 | Original to this project | 0 | Project-authored exploratory prototype script. |
| `explore/n1_regular/test_howell_exhaustive.py` | `45c6377dcae7` | 178 | Original to this project | 0 | Project-authored exploratory prototype script. |
| `explore/n1b/falling_factorial.py` | `0f6a01155258` | 537 | Original to this project | 0 | Project-authored exploratory prototype script. |
| `explore/n1b/make_n1b_summary.py` | `c62453f850a4` | 115 | Original to this project | 0 | Project-authored exploratory prototype script. |
| `explore/n1b/run_n1b_dev_full.py` | `f7854a170c10` | 630 | Original to this project | 0 | Project-authored exploratory prototype script. |
| `explore/n1b/run_n1b_mut64.py` | `ee4a50342e58` | 326 | Original to this project | 0 | Project-authored exploratory prototype script. |
| `explore/n1b/run_n1b_real_small_width.py` | `1fa6bea5ff6d` | 243 | Original to this project | 0 | Project-authored exploratory prototype script. |
| `explore/n1b/test_howell_vs_echelon.py` | `e71a09e012a7` | 565 | Original to this project | 0 | Project-authored exploratory prototype script. |
| `explore/n1c/run_n1c_all.py` | `af7928d4e307` | 694 | Original to this project | 0 | Project-authored exploratory prototype script. |
| `explore/n1d/local_simplify.py` | `d7134981e2da` | 625 | Original to this project | 0 | Project-authored exploratory prototype script. |
| `explore/n1d/run_n1d_all.py` | `7e1368dc6d28` | 555 | Original to this project | 0 | Project-authored exploratory prototype script. |
| `paper/generate_tables.py` | `3ab5ee581ee4` | 1223 | Original to this project | 0 | Project-authored table generator or claim-verification script for the accompanying paper. |
| `paper/verify_claims.py` | `73e9f83b3b96` | 305 | Original to this project | 0 | Project-authored table generator or claim-verification script for the accompanying paper. |
| `third_party/mba_neurosym_snapshot/diag_s0_pipe_and_oracle.py` | `bb52ffa3a71a` | 244 | Original to author's earlier prototype (`third_party/mba_neurosym_snapshot/`) | 0 | Author's earlier IR, parser, or evaluation module bundled under the same license; zero third-party code. |
| `third_party/mba_neurosym_snapshot/diag_s6_vs_oracle.py` | `d5afccf6fe3e` | 294 | Original to author's earlier prototype (`third_party/mba_neurosym_snapshot/`) | 0 | Author's earlier IR, parser, or evaluation module bundled under the same license; zero third-party code. |
| `third_party/mba_neurosym_snapshot/diag_s7_classical_frontier.py` | `769902de7038` | 254 | Original to author's earlier prototype (`third_party/mba_neurosym_snapshot/`) | 0 | Author's earlier IR, parser, or evaluation module bundled under the same license; zero third-party code. |
| `third_party/mba_neurosym_snapshot/egglog_engine.py` | `6d82fdd0fb18` | 250 | Original to author's earlier prototype (`third_party/mba_neurosym_snapshot/`) | 0 | Author's earlier IR, parser, or evaluation module bundled under the same license; zero third-party code. |
| `third_party/mba_neurosym_snapshot/egglog_lemma_engine.py` | `d7a55b5addf9` | 322 | Original to author's earlier prototype (`third_party/mba_neurosym_snapshot/`) | 0 | Author's earlier IR, parser, or evaluation module bundled under the same license; zero third-party code. |
| `third_party/mba_neurosym_snapshot/external_parser.py` | `54ec2aa60bd5` | 150 | Original to author's earlier prototype (`third_party/mba_neurosym_snapshot/`) | 0 | Author's earlier IR, parser, or evaluation module bundled under the same license; zero third-party code. |
| `third_party/mba_neurosym_snapshot/mba_ir.py` | `10e923d66e9d` | 302 | Original to author's earlier prototype (`third_party/mba_neurosym_snapshot/`) | 0 | Author's earlier IR, parser, or evaluation module bundled under the same license; zero third-party code. |
| `third_party/mba_neurosym_snapshot/obfuscator_scrambler.py` | `63971f9187b4` | 368 | Original to author's earlier prototype (`third_party/mba_neurosym_snapshot/`) | 0 | Author's earlier IR, parser, or evaluation module bundled under the same license; zero third-party code. |
| `third_party/mba_neurosym_snapshot/obfuscator_tier2.py` | `54a4d7196e15` | 249 | Original to author's earlier prototype (`third_party/mba_neurosym_snapshot/`) | 0 | Author's earlier IR, parser, or evaluation module bundled under the same license; zero third-party code. |
| `third_party/mba_neurosym_snapshot/obfuscator_tier3_nonsubtree.py` | `e541d34a73da` | 322 | Original to author's earlier prototype (`third_party/mba_neurosym_snapshot/`) | 0 | Author's earlier IR, parser, or evaluation module bundled under the same license; zero third-party code. |
| `third_party/mba_neurosym_snapshot/proof_cert.py` | `febdc2387b6e` | 667 | Original to author's earlier prototype (`third_party/mba_neurosym_snapshot/`) | 0 | Author's earlier IR, parser, or evaluation module bundled under the same license; zero third-party code. |
| `third_party/mba_neurosym_snapshot/proof_chain.py` | `94948d35cd93` | 490 | Original to author's earlier prototype (`third_party/mba_neurosym_snapshot/`) | 0 | Author's earlier IR, parser, or evaluation module bundled under the same license; zero third-party code. |
| `third_party/mba_neurosym_snapshot/sentinels.py` | `edab2920edab` | 413 | Original to author's earlier prototype (`third_party/mba_neurosym_snapshot/`) | 0 | Author's earlier NumPy/egglog implementation of linear-MBA Mobius transform, 1-3 variable Boolean tables, and algebraic rewrite rules; zero third-party code. |
| `third_party/mba_neurosym_snapshot/symbolic_v3_engine.py` | `d35fd5a14ed9` | 1148 | Original to author's earlier prototype (`third_party/mba_neurosym_snapshot/`) | 0 | Author's earlier NumPy/egglog implementation of linear-MBA Mobius transform, 1-3 variable Boolean tables, and algebraic rewrite rules; zero third-party code. |
