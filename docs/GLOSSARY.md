# Glossary of Code, File, and JSON Identifiers

Because the core equivalence checker (`src/`), evaluation scripts (`scripts/`), and logged result summaries (`results/`) are byte-frozen to preserve exact commit and SHA-256 provenance, several internal stage names and historical milestone prefixes remain in filenames, JSON keys, and `src/` code comments. This glossary maps each identifier to the terminology used in the accompanying paper and public documentation.

## 1. Stage and Baseline Identifiers (`src/` and `results/`)

| Identifier in Code / JSON | Meaning in the Paper | Produces Certificate? |
|---|---|---|
| `A6`, `A6_cert`, `A6_CARRY_AUTOMATON_POTENTIAL` | **Stage 1 — Carry automaton**: layered LSB-to-MSB deterministic Mealy determinization paired with modulo-$2^{w-i}$ backward potential dynamic programming (`src/automata.py`, `src/joint/a6_cert.py`). | Yes |
| `RULE1_SYNTACTIC`, `RULE1_SYNTACTIC_MINTERM_POLY` | **Stage 2 — Minterm polynomial**: syntactic 1-bit Boolean truth-table minterm expansion of bitwise atoms per outer variable monomial (`src/joint/rule1.py`). | Yes |
| `RULE1_ATOM_SIMP`, `RULE1_ATOM_SIMP_MINTERM_POLY` | **Stage 3 — Atom-simplified minterm polynomial**: simplifies carry- or mask-coupled bitwise atoms to 1-bit Boolean atoms with embedded Stage 1 sub-certificates before checking minterm cancellation (`src/joint/rule1.py`). | Yes |
| `RULE2_FF`, `RULE2_FALLING_FACTORIAL` | **Stage 4 — Falling-factorial normal form**: Stirling basis conversion and 2-adic factorial valuation check over $\mathbb{Z}/2^w\mathbb{Z}$ (`src/joint/rule2.py`). | Yes |
| `N1d`, `N1D_uncertified` | **Stage 5 — Local minterm simplifier**: non-destructive bottom-up DAG-memoized Rule-1 sub-DAG simplifier run prior to re-routing inner-product pairs (`src/joint/n1d_local.py`). | No |
| `N1`, `N1_uncertified` | **Stage 6 — Layered Howell fallback**: 2-regular / layered Howell linear-representation propagation modulo $2^w$ (`src/joint/n1_fallback.py`, `src/joint/howell.py`). | No |
| `A4x`, `A4X`, `A4X_<rule>` | **Stage 7 — Prototype non-SMT fallback**: symmetric two-sided wrapper around non-SMT algebraic checks in `third_party/mba_neurosym_snapshot/`, including one 80 ms `egglog` pass per side when both DAGs have at most 400 nodes (`src/a4x_wrapper.py`, `src/joint/a4x_stage.py`). | No |
| `A3` | **Stateless 1-bit linear baseline** (ablation only): layer-invariant 1-state truth-table check without constant masks or subterm abstraction (`src/automata.py`). | No |
| `A4` | **Stateless semi-linear baseline** (ablation only): `A3` extended with constant bitmasks and shared out-of-fragment subterm abstraction; identical to `A6` except carry determinization (`enable_carry_det`) is disabled (`src/automata.py`). | No |
| `A0` (`default`, `no_abstr`), `A1` (`default`, `intblast`), `A2` (`default`, `intblast`) | SMT solver baselines in `src/smt.py`: Bitwuzla (`A0`), Z3 (`A1`), and cvc5 (`A2`). | N/A (baseline) |
| `A7a`, `A7b` | Shared ROBDD baselines in `src/bdd_prover.py` (pure Python `dd` vs. CUDD `dd.cudd` bindings). | N/A (baseline) |
| `proofcert_nosmt` (`Prior proto.`), `proofcert_full` | Configurations of the author's earlier uncertified prototype checker: `proofcert_nosmt` runs one-sided non-SMT rewriting without a 400-node gate (up to three 80 ms `egglog` passes), and `proofcert_full` allows up to two Bitwuzla fallback calls within 10 s. | No |

## 2. Evaluation Suites, Milestones, and Result Prefixes

| Identifier in Filenames / JSON / Comments | Meaning |
|---|---|
| `j1`, `j1-frozen`, `j1_certified_nosmt`, `j1_total_nosmt` | **Frozen checker milestone** (commit `6dd181245993`): `j1_certified_nosmt` indicates a pair proved by Stages 1–4 with a verified certificate (**Certified** in the paper); `j1_total_nosmt` indicates a pair proved by Stages 1–7 (**Total non-SMT** in the paper). |
| `j2`, `results/j2/j2_suite_{a,b,c,d}*` | **Primary evaluation**: single-run evaluation of the frozen checker across Suite A (deduplicated simplifier outputs), Suite B (`B1` all parseable hard-instance outputs; `B2` outputs syntactically differing from inputs), Suite C (held-out repository benchmark split: `test_IN` in-fragment and `test_OUT` out-of-fragment), and Suite D (confirmed non-equivalent mutants). |
| `s0`, `s1`, `s2`, `s2-frozen` | **Earlier calibration and stratified-sample evaluations** prior to adding Stages 2–6; `results/s2_test_sampled_competitors_summary.json` stores the 2,098-pair stratified SMT/ROBDD comparison. |
| `d06`, `d06b`, `d06c` (`results/d06/*`) | **Post-hoc analysis and release-audit summaries**: 300 s SMT/ROBDD scaling (`sec2_1_*`), per-stage ablations (`sec2_2_*`), 12-corpus operator census (`sec2_3_*`), direct `obf == gt` evaluation (`sec2_4_*`), simplifier output audits (`sec3_*`, `d06c_sec1_1_*`), and dual-checker cross-verification (`sec4_4_*`). |
| `track2`, `track4` (`track2_readonly`, `track4_bucket`) | Historical workspace labels separating the earlier candidate-simplification experiments (`track2`, snapshotted in `third_party/mba_neurosym_snapshot/` and `benchmarks/track2_readonly/`) from the equivalence-checking codebase (`track4`, this repository). |
| `REAL_50`, `real_50_track2_slices` | The **50 real-program slices** cohort in Suite B (43 Tigress-obfuscated C slices from `real_samba_tigress_c` and 7 binary slices from `real_cobra_obfuscatorx`). |
| `DIRECTIVE_01` .. `DIRECTIVE_04` (in `src/` comments) | Internal specification documents from staged development, retained verbatim inside `src/` docstrings because `src/` is byte-frozen at commit `6dd181245993`. |
