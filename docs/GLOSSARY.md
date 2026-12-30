# Glossary of Code, File, and JSON Identifiers

The [file manifest](FROZEN_FILES.sha256) identifies the frozen implementation for the present release. The historical logs in `results/` use earlier meanings for some stage names. See [the data dictionary](../paper/data/README.md) for the numbered columns in the current paper.

## 1. Stage and Baseline Identifiers (`src/` and `results/`)

| Identifier in Code / JSON | Meaning in the Paper | Produces Certificate? |
|---|---|---|
| `A6`, `A6_cert`, `A6_CARRY_AUTOMATON_POTENTIAL` | **Stage 1 — Carry automaton**: layered LSB-to-MSB deterministic Mealy determinization paired with modulo-$2^{w-i}$ backward potential dynamic programming (`src/automata.py`, `src/joint/a6_cert.py`). | Yes |
| `RULE1_SYNTACTIC`, `RULE1_SYNTACTIC_MINTERM_POLY` | **Stage 2 — Minterm polynomial**: syntactic 1-bit Boolean truth-table minterm expansion of bitwise atoms per outer variable monomial (`src/joint/rule1.py`). | Yes |
| `RULE1_ATOM_SIMP`, `RULE1_ATOM_SIMP_MINTERM_POLY` | **Stage 3 — Atom-simplified minterm polynomial**: simplifies carry- or mask-coupled bitwise atoms to 1-bit Boolean atoms with embedded Stage 1 sub-certificates before checking minterm cancellation (`src/joint/rule1.py`). | Yes |
| `RULE2_FF`, `RULE2_FALLING_FACTORIAL` | **Stage 4 — Falling-factorial normal form**: Stirling basis conversion and 2-adic factorial valuation check over $\mathbb{Z}/2^w\mathbb{Z}$ (`src/joint/rule2.py`). | Yes |
| `N1D_*`, `N1F_CERT`, `N1F_N1`, `REFL` | Equational proof trees for local rewrites, replacement and composition in the current release. | Yes |
| `N1d`, `N1D_uncertified` | Local simplifier in the historical four-type run. | No |
| `N1` | Layered submodule proof in the six-type run (`src/joint/n1_cert.py`). | Yes |
| `N1_uncertified`, historical `N1` | Uncertified Howell fallback in the four-type run. | No |
| `A4x`, `A4X`, `A4X_<rule>` | **Stage 7 — Prototype non-SMT fallback**: symmetric two-sided wrapper around non-SMT algebraic checks in `third_party/mba_neurosym_snapshot/`, including one 80 ms `egglog` pass per side when both DAGs have at most 400 nodes (`src/a4x_wrapper.py`, `src/joint/a4x_stage.py`). | No |
| `A3` | **Stateless 1-bit linear baseline** (ablation only): layer-invariant 1-state truth-table check without constant masks or subterm abstraction (`src/automata.py`). | No |
| `A4` | **Stateless semi-linear baseline** (ablation only): `A3` extended with constant bitmasks and shared out-of-fragment subterm abstraction; identical to `A6` except carry determinization (`enable_carry_det`) is disabled (`src/automata.py`). | No |
| `A0` (`default`, `no_abstr`), `A1` (`default`, `intblast`), `A2` (`default`, `intblast`) | SMT solver baselines in `src/smt.py`: Bitwuzla (`A0`), Z3 (`A1`), and cvc5 (`A2`). | N/A (baseline) |
| `A7a`, `A7b` | Shared ROBDD baselines in `src/bdd_prover.py` (pure Python `dd` vs. CUDD `dd.cudd` bindings). | N/A (baseline) |
| `proofcert_nosmt` (`Prior proto.`), `proofcert_full` | Configurations of the author's earlier uncertified prototype checker: `proofcert_nosmt` runs one-sided non-SMT rewriting without a 400-node gate (up to three 80 ms `egglog` passes), and `proofcert_full` allows up to two Bitwuzla fallback calls within 10 s. | No |

## 2. Evaluation Suites, Milestones, and Result Prefixes

| Identifier in Filenames / JSON / Comments | Meaning |
|---|---|
| `j1`, `j1-frozen`, `j1_certified_nosmt`, `j1_total_nosmt` | Historical four-type milestone. The first count requires a checked proof. The second also includes fallback claims. |
| `j2`, `results/j2/j2_suite_{a,b,c,d}*` | Historical runs including the earlier simplifier candidates, references and mutations. The paper uses A, B and the C splits as regression inputs. |
| `s0`, `s1`, `s2`, `s2-frozen` | **Earlier calibration and stratified-sample evaluations** prior to adding Stages 2–6; `results/s2_test_sampled_competitors_summary.json` stores the 2,098-pair stratified SMT/ROBDD comparison. |
| `d06`, `d06b`, `d06c` (`results/d06/*`) | **Post-hoc analysis and release-audit summaries**: 300 s SMT/ROBDD scaling (`sec2_1_*`), per-stage ablations (`sec2_2_*`), 12-corpus operator census (`sec2_3_*`), direct `obf == gt` evaluation (`sec2_4_*`), simplifier output audits (`sec3_*`, `d06c_sec1_1_*`), and dual-checker cross-verification (`sec4_4_*`). |
| `track2`, `track4` (`track2_readonly`, `track4_bucket`) | Historical workspace labels separating the earlier candidate-simplification experiments (`track2`, snapshotted in `third_party/mba_neurosym_snapshot/` and `benchmarks/track2_readonly/`) from the equivalence-checking codebase (`track4`, this repository). |
| `REAL_50`, `real_50_track2_slices` | The **50 real-program slices** cohort in Suite B (43 Tigress-obfuscated C slices from `real_samba_tigress_c` and 7 binary slices from `real_cobra_obfuscatorx`). |
| `DIRECTIVE_*` in older comments | Development identifiers. The [certificate specification](CERTIFICATE_FORMAT.md) defines the public format. |
