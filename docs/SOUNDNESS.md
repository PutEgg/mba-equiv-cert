# Checker-Level Soundness Argument for `docs/CERTIFICATE_FORMAT.md`

The [current specification](CERTIFICATE_FORMAT.md) has six certificate types in five families. The numbered arguments below detail the four original types retained from revision 3. Revision 4 adds the following two arguments. The complete mathematical statements are in the [manuscript](../paper/main.pdf) and [source](../paper/systems.tex). The code implementations have not been verified end to end.

**Layered submodule.** The verifier reconstructs the outer difference and reads each monomial as a product of residual outputs. Given the current input bits, each residual atom is its emitted bit plus twice the successor atom, with a zero successor in the last column. Simultaneous substitution preserves the value on that suffix and acts linearly on polynomial coefficient vectors. Successful reduction of a vector to zero by subtracting generator multiples witnesses membership over the word ring, including at nonunit pivots. The initial difference belongs to the first span. Every letter maps every generator to the next span. By induction every residual is in its prescribed span and the terminal span is zero. Resource or membership failures give no contrary conclusion.

**Equational tree.** Each leaf certifies its own ordered roots at the common width. The DAG and backward-reference checks give a valid induction order. Reflexivity, symmetry and transitivity preserve equality. Substituting expressions into a universally valid equation evaluates it under the corresponding assignment. Replacing equal expressions in a context preserves the result because the operators are total on the checked language. Thus every accepted step is sound given the leaves, and the last ordered pair must match the two caller-supplied roots. Fresh variables are universally quantified. A separating assignment to a fresh variable is not automatically a witness on the original expressions.

The [Lean proofs](../formal/) cover abstract rules. They do not implement the concrete parsers, DAG checks or sparse reductions. The existing deletion experiments in section 8 concern the earlier checker.

For each certificate schema, the goal is the implication:

> **Target Soundness Property.** If a conforming standalone certificate checker returns `ok = true` on inputs `(obf, out, w, cert)`, then `obf` and `out` belong to the format of Section 1 of `docs/CERTIFICATE_FORMAT.md` at bitwidth $1 \le w \le 4096$, and for every assignment $\mathbf{x} = (x_0, \dots, x_{t-1}) \in (\mathbb{Z}/2^w\mathbb{Z})^t$ over the sorted union $V = (v_0, \dots, v_{t-1})$ of variables occurring in `obf` or `out`,
> $$\llbracket \text{obf} \rrbracket_w(\mathbf{x}) \equiv \llbracket \text{out} \rrbracket_w(\mathbf{x}) \pmod{2^w}.$$

Every lemma in this document is labeled with one of three proof statuses:
- **`Proved here`**: Proved mathematically in full within this document (and `docs/THEORY.md`) without unproved external assumptions beyond standard mathematics.
- **`Proved under stated assumptions`**: Proved mathematically here given the explicit trust-boundary assumptions A1--A3 below.
- **`Not proved (tested only)`**: Empirical alignment between two software implementations that is tested rather than mathematically or mechanically proved.

---

## 1. Explicit Trust Boundary and External Assumptions

Neither `tools/verify_cert_standalone.py` nor `tools/verify_cert_standalone.mjs` has been mechanically verified in a proof assistant. All theorems below rest on three explicit external assumptions about the checker runtime and parser:

- **Assumption A1 (Grammar and AST parser conformance).** Given a valid UTF-8 expression string `s` without BOM and $1 \le w \le 4096$, `parse_standalone(s, w)` (`docs/CERTIFICATE_FORMAT.md` Section 3) terminates only if `s` conforms to the ASCII-4 lexer, operator-precedence grammar, shift-range check, and `**` binary-exponentiation expansion of Sections 3.1--3.4, returning a hash-consed `ParsedGraph` `g` whose node semantics at `g.root` equals $\llbracket s \rrbracket_w$ as defined in Section 1.
- **Assumption A2 (Host exact integer and bitwise arithmetic).** Host-language arbitrary-precision integers (Python `int` and JavaScript `BigInt`), bounded safe integers, and bitwise operators (`&`, `|`, `^`, `~`, `<<`, `>>`, bit-length, and trailing-zero count) compute exact mathematical integer and two's-complement operations.
- **Assumption A3 (Strict UTF-8 and lossless integer-only JSON parsing).** `_decode_utf8_no_bom` / `decodeUtf8StrictNoBom` and `_parse_json_strict` / `parseJsonLossless` (`docs/CERTIFICATE_FORMAT.md` Section 2) reject a leading `U+FEFF` UTF-8 BOM, invalid UTF-8 byte sequences (`[UTF8_INVALID]`), JSON floating-point tokens (`[JSON_FLOAT]`), non-standard JSON constants, and integers exceeding `MAX_INT_DIGITS = 4096` (`[INT_DIGITS]`), while decoding every JSON integer token losslessly; `\uD800`--`\uDFFF` escape sequences inside JSON string literals are lexically permitted and cannot affect verification verdicts because every string field interpreted during verification is matched against or parsed as strict ASCII (`docs/CERTIFICATE_FORMAT.md` Section 2, item 6). In Node.js, `parseJsonLossless` runs a raw-text JSON number scanner (`scanRawJsonNumbers`) over the input text before `JSON.parse` in addition to `jsonLosslessReviver`, guaranteeing that every numeric token in the JSON text—including values under duplicate object keys discarded before the `JSON.parse` reviver executes—is checked against `[JSON_FLOAT]` and `MAX_INT_DIGITS = 4096`.

**Boundary B1 (Alignment with `src/parser.py` and `src/eval_ref.py`) — Status: `Not proved (tested only)`.**
Equivalence between the standalone checker parser (`parse_standalone` under Spec Sections 1 and 3) and the repository's reference evaluator (`src/parser.py:parse_pair` composed with `src/eval_ref.py:eval_dag_scalar` and `src/smt.py`) on accepted inputs is not mechanically proved; it is tested across: (i) a `1,000,000`-string three-way parser differential (`scripts/run_parser_differential.py`, `seed = 20261208`), where `588,607` strings were accepted by `src/parser.py` and both standalone parsers with identical normalized syntax trees, `198,867` were rejected by all three, `212,526` were accepted only by `src/parser.py` under the documented shift-range, ASCII-4 whitespace, and literal-bound restrictions, and `0` disagreements or syntax-tree mismatches occurred; (ii) the `364`-case regression suite (`tests/forgery_regression/`) and `28`-point check-deletion mutation analysis (`scripts/run_checker_mutation_analysis.py`, `25` of `28` single-check deletions detected in both checkers and `3` verdict-equivalent at the public entry points; Section 8); and (iii) `105,000` randomized small-width inputs (`w in {1,2,3,4}`, `t <= 3`, `seed = 20261207`), where all `32,634` accepted pairs were exhaustively verified equal across all $2^{w\cdot t}$ truth-table assignments via `src/parser.py:parse_pair` + `src/eval_ref.py:eval_dag_scalar`.

---

## 2. Shared Cross-Schema Lemmas (Constant Bridging and Canonical AST Matching)

### Lemma L1 (Constant subexpression bridging and shift-reading agreement; Hard Step 1)
- **Spec & Checker Functions:** `docs/CERTIFICATE_FORMAT.md` Sections 1, 3.3, 3.4, and 4 (`eval_const_graph_z`, `eval_cert_dag_const_z`, `validate_shl_shift_z`, `eval_pow_exp_z`, `parse_standalone`).
- **Status:** `Proved under stated assumptions` (Assumptions A1, A2).

*Statement.* Let $1 \le w \le 4096$ and let $r$ be a subtree of a `ParsedGraph` or validated `cert_dag` on which `eval_const_graph_z(g, r, w)` (respectively `eval_cert_dag_const_z`) succeeds and returns an integer $v \in \mathbb{Z}$ without raising `[SHIFT_RANGE]` or `[CONST_OVERFLOW]`. Then:
1. $r$ contains no variables and no unsupported operators, and for every assignment $\mathbf{x} \in (\mathbb{Z}/2^w\mathbb{Z})^t$, $v \equiv \llbracket r \rrbracket_w(\mathbf{x}) \pmod{2^w}$.
2. If $r$ is the right-hand side of any `SHL(a, r)` node and passes `validate_shl_shift_z(v, w)`, then $0 \le v \le 2^w - 1$ and $v = \llbracket r \rrbracket_w(\mathbf{x})$ as exact integers; consequently, the integer-shift reading ($0$ if $v \ge w$, else $(a \cdot 2^v) \bmod 2^w$) and the $w$-bit bit-vector `bvshl` reading ($0$ if $\llbracket r \rrbracket_w \ge w$, else $(a \cdot 2^{\llbracket r \rrbracket_w}) \bmod 2^w$) coincide identically.
3. For any syntactic power `a ** r` accepted by `parse_standalone`, `eval_pow_exp_z` returns an exact integer $k \in [0, 1024]$ and the binary-exponentiation `MUL`/`CONST` DAG constructed in Section 3.4 step 5 evaluates modulo $2^w$ to $1 \bmod 2^w$ when $k = 0$ and $\llbracket a \rrbracket_w(\mathbf{x})^k \bmod 2^w$ when $k \ge 1$.

*Proof.*
(1) By structural induction on the constant subtree $r$:
- `CONST(c)`: returns $c \in \mathbb{Z}$ with $|c| < 2^{16384}$, and $\llbracket \text{CONST}(c) \rrbracket_w = c \bmod 2^w \equiv c \pmod{2^w}$.
- `NEG(a)`, `ADD(a, b)`, `SUB(a, b)`, `MUL(a, b)`: ring homomorphisms $\mathbb{Z} \to \mathbb{Z}/2^w\mathbb{Z}$ preserve congruence modulo $2^w$.
- `NOT(a)`: in two's-complement integer arithmetic, $\sim v_a = -v_a - 1 \equiv -(v_a \bmod 2^w) - 1 \equiv (2^w - 1) - \llbracket a \rrbracket_w = \llbracket \text{NOT}(a) \rrbracket_w \pmod{2^w}$.
- `AND(a, b)`, `OR(a, b)`, `XOR(a, b)`: for any $u \in \mathbb{Z}$ and bit index $i \in \{0, \dots, w-1\}$, bit $i$ of the infinite two's-complement representation of $u$ equals $\lfloor (u \bmod 2^w) / 2^i \rfloor \bmod 2$. Because bitwise `&`, `|`, `^` act independently on each bit position, the lowest $w$ bits of $v_a \mathbin{\mathrm{op}} v_b$ depend only on $(v_a \bmod 2^w, v_b \bmod 2^w)$, so $(v_a \mathbin{\mathrm{op}} v_b) \bmod 2^w = \llbracket a \rrbracket_w \mathbin{\mathrm{op}} \llbracket b \rrbracket_w$.
- `SHL(a, b)`: `eval_const_graph_z` first evaluates $v_b$ and runs `validate_shl_shift_z(v_b, w)`, enforcing $0 \le v_b \le 2^w - 1$. By the induction hypothesis on $b$, $v_b \equiv \llbracket b \rrbracket_w \pmod{2^w}$; since both $v_b$ and $\llbracket b \rrbracket_w$ lie in $[0, 2^w - 1]$, $v_b = \llbracket b \rrbracket_w$. If $v_a = 0$, $0 \equiv \llbracket \text{SHL}(a, b) \rrbracket_w \pmod{2^w}$. Otherwise $v_a \ll v_b = v_a \cdot 2^{v_b}$: when $v_b \ge w$, $2^w \mid v_a \cdot 2^{v_b}$ so $(v_a \cdot 2^{v_b}) \bmod 2^w = 0 = \llbracket \text{SHL}(a, b) \rrbracket_w$; when $0 \le v_b < w$, $(v_a \cdot 2^{v_b}) \bmod 2^w = (\llbracket a \rrbracket_w \cdot 2^{v_b}) \bmod 2^w = \llbracket \text{SHL}(a, b) \rrbracket_w$.

(2) Immediate from (1): for any `SHL(a, r)` anywhere in an expression (validated eagerly during `apply_top` in `parse_standalone` even inside `x ** 0` or opaque subtrees) or in `cert_dag` (validated across all `topo` nodes in `parse_cert_dag_and_match`), $v \equiv \llbracket r \rrbracket_w \pmod{2^w}$ and $0 \le v, \llbracket r \rrbracket_w \le 2^w - 1$ imply $v = \llbracket r \rrbracket_w$.

(3) `eval_pow_exp_z` permits only `CONST`, `NEG`, `NOT`, `ADD`, `SUB`, `MUL` (after inner `**` expansion) over exact $\mathbb{Z}$, returning exact integer $k \in [0, 1024]$. Standard binary exponentiation multiplies $\llbracket a \rrbracket_w^{2^j}$ factors for each set bit $j$ of $k$, whose product in the commutative ring $\mathbb{Z}/2^w\mathbb{Z}$ equals $\llbracket a \rrbracket_w^{\sum_{j : k_j=1} 2^j} = \llbracket a \rrbracket_w^k \pmod{2^w}$. $\square$

### Lemma L2 (Certificate DAG acyclicity, shift validity, and canonical AST structural identity)
- **Spec & Checker Functions:** `docs/CERTIFICATE_FORMAT.md` Section 4 (`CanonicalAstInterner`, `canonical_ast_key`, `parse_cert_dag_and_match`).
- **Status:** `Proved under stated assumptions` (Assumptions A1--A3).

*Statement.* If `parse_cert_dag_and_match(cert_dag, var_names, g, w)` returns `(node_map, topo)`, then `cert_dag` is a finite acyclic single-root DAG with all nodes reachable from `cert_dag.root`, every `SHL` node in `cert_dag` has a constant shift count $v \in [0, 2^w - 1]$, and for every assignment $\mathbf{x} \in (\mathbb{Z}/2^w\mathbb{Z})^t$, evaluating `cert_dag` at `cert_dag.root` yields $\llbracket g \rrbracket_w(\mathbf{x})$.

*Proof.* Iterative 3-color DFS verifies operator arities, child existence in `node_map`, absence of directed cycles, post-order topological ordering `topo`, and `len(topo) == len(node_map)`. Step 4 checks every `SHL` node via Lemma L1. In `CanonicalAstInterner`, keys are injective tuples `("VAR", name)`, `("CONST", exact_Z_int)`, `(op, child_id)` (with `NEG(CONST(v))` folded solely to `CONST(-v)`, matching Section 3.4 unary `-` folding and satisfying $(-v) \bmod 2^w \equiv -(v \bmod 2^w) \pmod{2^w}$), and `(op, lhs_id, rhs_id)`, with no commutativity or associativity normalization. Injectivity of `interner` keys guarantees that `cert_key[root] == exp_key` holds only when `cert_dag` and `g` unfold to the same normalized syntax tree up to `NEG(CONST(v)) == CONST(-v)`, hence define the exact same function on $(\mathbb{Z}/2^w\mathbb{Z})^t$. $\square$

---

## 3. Schema 1: `A6_CARRY_AUTOMATON_POTENTIAL`

### 3.1 Target Semantic Proposition

**Theorem T1 (Soundness of `A6_CARRY_AUTOMATON_POTENTIAL`).** *Under Assumptions A1--A3, if `verify_a6_certificate(obf, out, w, cert)` returns `ok = true`, then $1 \le w \le 4096$ and $\forall \mathbf{x} \in (\mathbb{Z}/2^w\mathbb{Z})^t,\; \llbracket \text{obf} \rrbracket_w(\mathbf{x}) \equiv \llbracket \text{out} \rrbracket_w(\mathbf{x}) \pmod{2^w}$.*

### 3.2 Checker Steps Table

| Step | Check Performed | Spec Section | `verify_cert_standalone.py` Function |
|---|---|---|---|
| 1 | `cert_type`, `1 <= width <= 4096`, sorted unique `var_names`, standalone parse of `obf` and `out`, exact variable-set match | §5.2 (1--4) | `verify_a6_certificate`, `parse_standalone` |
| 2 | `dag1` matches `obf` and `dag2` matches `out`; acyclicity, orphan-node check, and `[SHIFT_RANGE]` on all `SHL` nodes | §4, §5.2 (5) | `parse_cert_dag_and_match`, `eval_cert_dag_const_z`, `validate_shl_shift_z` |
| 3 | Atom structural table bounds (`outs`, `nexts`, `streams <= 25`, `outs[0].length == 1`, strict integer targets) | §5.3 Step A | `verify_atoms_and_derivations` |
| 4 | Constructive derivation verification (`VAR`, `CONST`, `NOT`, `BITWISE`, `TRUNC`, `SHL_CONST`, `CARRY_DET`) + no-orphan-atom check | §5.3 Step B | `verify_atoms_and_derivations` |
| 5 | Bit-lowering proofs (`CACHE`, `CONST`, `IDENTITY`, `NOT`, `CARRY_DET`, `FACTOR2_ZERO`, `FACTOR2_SHL`, `FACTOR2_SHL_ADDK`) | §5.4 | `_verify_lowering_proof` |
| 6 | Topological node-by-node weighted-form proof on `dag1` (`w1`) and `dag2` (`w2`) | §5.4 | `verify_dag_node_proofs`, `_parse_weighted`, `_w_add`, `_w_scale` |
| 7 | Root difference `diff_w == w1 - w2`, potential header match, initial tuple `(0,...,0)` at index `0`, transition closure, backward recurrence mod $2^{w-i}$, and `(diff_w.K + U[0][0]) & mask == 0` | §5.5 | `verify_a6_certificate` |

### 3.3 Step-by-Step Lemmas (Including Hard Steps 3 and 4)

#### Lemma L3 (Well-defined total semantics of Step-A atoms, unreachable states, and multiple derivations; Hard Step 4a--4b)
- **Spec & Checker Functions:** `docs/CERTIFICATE_FORMAT.md` Section 5.3 (`verify_atoms_and_derivations`).
- **Status:** `Proved under stated assumptions` (Assumptions A2, A3).

*Statement.* Every atom $a$ passing Section 5.3 Step A defines a unique total function $\llbracket \mathcal{A}_a \rrbracket : (\mathbb{Z}/2^w\mathbb{Z})^t \to \mathbb{Z}/2^{a.\text{width}}\mathbb{Z}$ given by starting at $q_0 = 0 \in \{0\}$ (since `a.outs[0].length == 1`), advancing $q_{i+1} = a.\text{nexts}[i][q_i][\sigma_{a,i}(\mathbf{x})]$ for $0 \le i < a.\text{width} - 1$ (where $\sigma_{a,i}(\mathbf{x}) \in \{0, \dots, 2^{|a.\text{streams}|}-1\}$ projects bit $i$ of $\mathbf{x}$ onto `a.streams`), and summing $\sum_{i=0}^{a.\text{width}-1} 2^i \, b_a(i, q_i, \sigma_{a,i}(\mathbf{x}))$. States in `a.outs[i]` unreachable from $q_0 = 0$ do not affect $\llbracket \mathcal{A}_a \rrbracket$, and permitting multiple derivations in Step B to target the same `atom_id` is sound.

*Proof.* Step A verifies that `a.outs[0]` has length $1$, every `a.outs[i][q]` is an integer in $[0, 2^{2^k}-1]$, and every `a.nexts[i][q][s]` is an exact integer in $[0, |a.\text{outs}[i+1]| - 1]$. Thus deterministic execution from $q_0 = 0$ is total and depends exclusively on states reachable from $q_0 = 0$. Furthermore, `atoms` is read-only during Step B: each derivation $d$ with $d.\text{atom\_id} = \text{aid}$ proves an invariant of the fixed table `atoms[aid]` establishing $\llbracket \mathcal{A}_{\text{aid}} \rrbracket = F_d$. Whenever a later step (`_verify_lowering_proof` or `verify_dag_node_proofs`) references a specific `deriv_id = did`, it checks both `derivs[did].atom_id == aid` and the exact operator and operands of `derivs[did]`, relying solely on $\llbracket \mathcal{A}_{\text{aid}} \rrbracket = F_{\text{derivs}[\text{did}]}$. Additional derivations targeting `aid` prove additional true equalities about the same fixed table and cannot invalidate `derivs[did]`. Finally, `len(verified_atom_ids) == len(atoms)` ensures every atom has at least one valid derivation. $\square$

#### Lemma L4 (`SHL_CONST` buffer invariant and unreachable `buf` entries; Hard Step 3a)
- **Spec & Checker Functions:** `docs/CERTIFICATE_FORMAT.md` Section 5.3 Step B item 6 (`verify_atoms_and_derivations`, `"SHL_CONST"`).
- **Status:** `Proved under stated assumptions` (Assumptions A2, A3).

*Statement.* Suppose derivation $d$ of kind `"SHL_CONST"` with source `sa = atoms[d.src]`, target `out_a = atoms[d.atom_id]`, width $dw = \text{out\_a.width}$, and shift $0 < s < dw$ ($e := dw - s \le \text{sa.width}$) is accepted. Then for every $\mathbf{x} \in (\mathbb{Z}/2^w\mathbb{Z})^t$,
$$\llbracket \mathcal{A}_{\text{out\_a}} \rrbracket(\mathbf{x}) \equiv 2^s \cdot \big(\llbracket \mathcal{A}_{\text{sa}} \rrbracket(\mathbf{x}) \bmod 2^e\big) \pmod{2^{dw}},$$
even though unreachable triples `[qb, buf, qo]` in `d.state_map[i]` may contain arbitrary non-negative integers `buf`.

*Proof.* Fix $\mathbf{x}$ and let $b_m \in \{0,1\}$ denote bit $m$ ($0 \le m < e$) of $\llbracket \mathcal{A}_{\text{sa}} \rrbracket(\mathbf{x})$ along its deterministic run $qb_0 = 0, qb_1, \dots, qb_{e-1}$ in `sa` (and define $qb_i := -1$ for $i \ge e$). Let $qo_0 = 0, qo_1, \dots, qo_{dw-1}$ be the run of `out_a` on $\mathbf{x}$. For each $i \in \{0, \dots, dw - 1\}$, set $\text{lo}(i) = \max(0, i - s)$ and $\text{hi}(i) = \min(i, e)$, and define
$$\text{buf}_i^* := \sum_{m=\text{lo}(i)}^{\text{hi}(i)-1} b_m \, 2^{m - \text{lo}(i)}.$$
Notice $0 \le \text{buf}_i^* < 2^{\max(0, \text{hi}(i) - \text{lo}(i))} \le 2^{\min(s, e)}$. We prove by induction on $i = 0, \dots, dw - 1$ that $(qb_i, \text{buf}_i^*) \in \mathrm{dom}(R_{\text{sh}}[i])$, $R_{\text{sh}}[i](qb_i, \text{buf}_i^*) = qo_i$, and bit $i$ emitted by `out_a` equals $0$ if $i < s$ and $b_{i-s}$ if $i \ge s$:
- *Base $i = 0$:* $\text{lo}(0) = \text{hi}(0) = 0 \implies \text{buf}_0^* = 0$, $qb_0 = 0$ (since $e = dw - s \ge 1$), and the checker verifies $R_{\text{sh}}[0](0, 0) = 0 = qo_0$.
- *Step $i \to i + 1$:* Since $(qb_i, \text{buf}_i^*) \in \mathrm{dom}(R_{\text{sh}}[i])$ maps to $qo_i$, the checker's loop over all pairs in $R_{\text{sh}}[i]$ includes $(qb_i, \text{buf}_i^*)$:
  1. If $i < s$, then $\text{lo}(i) = 0$, `exp_bit = 0` (verified to equal bit $i$ of `out_a`), `popped = buf_i^*`, and $\text{lo}(i+1) = \max(0, i + 1 - s) = 0$.
  2. If $i \ge s$, then $\text{lo}(i) = i - s \le dw - 1 - s = e - 1 < e$, while $\text{hi}(i) = \min(i, e) \ge \min(s, e)$ and $\text{hi}(i) \ge \text{lo}(i) + 1$ (since $i \ge i - s + 1$ as $s \ge 1$, and $e \ge i - s + 1$). Hence the $m = i - s$ term is the $2^0$ term of $\text{buf}_i^*$, so `exp_bit = buf_i^* & 1 = b_{i-s}` (verified to equal bit $i$ of `out_a`), and `popped = buf_i^* >> 1 = \sum_{m=i+1-s}^{\text{hi}(i)-1} b_m 2^{m - (i+1-s)} = \sum_{m=\text{lo}(i+1)}^{\text{hi}(i)-1} b_m 2^{m - \text{lo}(i+1)}$.
  3. In both cases, `rem_after_pop = min(i, e) - max(0, i + 1 - s) = hi(i) - lo(i + 1)`. When $i < e$, $\text{hi}(i+1) = i + 1 = \text{hi}(i) + 1$, `bit_in = b_i`, and `nbuf = popped | (b_i << (hi(i) - lo(i+1))) = buf_{i+1}^*` (since `popped < 2^{hi(i) - lo(i+1)}`), with `nqb = qb_{i+1}` (or `-1` when $i = e - 1$, matching $qb_e = -1$). When $i \ge e$, $\text{hi}(i+1) = e = \text{hi}(i)$, `nbuf = popped = buf_{i+1}^*`, and `nqb = -1 = qb_{i+1}`. The checker verifies $R_{\text{sh}}[i+1](\text{nqb}, \text{nbuf}) = qo_{i+1}$.

Summing bit $i$ of `out_a` over $i = 0, \dots, dw - 1$ gives $\sum_{i=s}^{dw-1} b_{i-s} 2^i = 2^s \sum_{m=0}^{e-1} b_m 2^m$. Unreachable entries in $R_{\text{sh}}[i]$ with larger `buf` values are never visited along the trajectory starting at $(0, 0)$ and therefore cannot alter $\llbracket \mathcal{A}_{\text{out\_a}} \rrbracket(\mathbf{x})$. $\square$

#### Lemma L5 (`CARRY_DET` layer-by-layer carry invariant; Hard Step 3b)
- **Spec & Checker Functions:** `docs/CERTIFICATE_FORMAT.md` Section 5.3 Step B item 7 (`verify_atoms_and_derivations`, `"CARRY_DET"`).
- **Status:** `Proved under stated assumptions` (Assumptions A2, A3).

*Statement.* Suppose derivation $d$ of kind `"CARRY_DET"` with width $dw$, constant $K \in [0, 2^{dw}-1]$, verified width-$dw$ input atoms $A_0, \dots, A_{m-1}$, coefficients $c_0, \dots, c_{m-1} \in [0, 2^{dw}-1]$, and target `out_a = atoms[d.atom_id]` is accepted. Then for every $\mathbf{x} \in (\mathbb{Z}/2^w\mathbb{Z})^t$,
$$\llbracket \mathcal{A}_{\text{out\_a}} \rrbracket(\mathbf{x}) \equiv K + \sum_{j=0}^{m-1} c_j \, \llbracket \mathcal{A}_{A_j} \rrbracket(\mathbf{x}) \pmod{2^{dw}}.$$

*Proof.* Fix $\mathbf{x}$. For each $i \in \{0, \dots, dw - 1\}$, let $k_i = \lfloor K / 2^i \rfloor \bmod 2 \in \{0,1\}$ and let $b_{j,i} \in \{0,1\}$ be bit $i$ emitted by $A_j$ on $\mathbf{x}$ along its state trajectory $q_{j,0} = 0, \dots, q_{j,dw-1}$. For $-1 \le r < dw$, define the truncated exact-integer partial sum
$$S_{\le r} := \sum_{m=0}^{r} 2^m \Big(k_m + \sum_{j=0}^{m_{\text{in}}-1} c_j \, b_{j,m}\Big) \in \mathbb{Z} \qquad (m_{\text{in}} := m,\; S_{\le -1} := 0).$$
Note that $S_{\le dw-1} \equiv K + \sum_{j=0}^{m-1} c_j \llbracket \mathcal{A}_{A_j} \rrbracket(\mathbf{x}) \pmod{2^{dw}}$ because $K = \sum_{m=0}^{dw-1} 2^m k_m$ and $\llbracket \mathcal{A}_{A_j} \rrbracket(\mathbf{x}) = \sum_{m=0}^{dw-1} 2^m b_{j,m}$.

We prove by induction on $i = 0, \dots, dw - 1$ that for $q_{\text{tup}, i} = (q_{j,i})_{j \in \text{stateful\_pos}}$ and
$$\text{carry}_i^* := \left\lfloor \frac{S_{\le i-1}}{2^i} \right\rfloor \bmod 2^{dw - i} \in [0, 2^{dw-i} - 1],$$
the pair $(q_{\text{tup}, i}, \text{carry}_i^*)$ belongs to $\mathrm{dom}(R_{\text{cd}}[i])$ with $R_{\text{cd}}[i](q_{\text{tup}, i}, \text{carry}_i^*) = qo_i$ (the layer-$i$ state of `out_a` on $\mathbf{x}$), and bit $i$ emitted by `out_a` equals $\lfloor S_{\le dw-1} / 2^i \rfloor \bmod 2$:
- *Base $i = 0$:* $S_{\le -1} = 0 \implies \text{carry}_0^* = 0$, $q_{\text{tup}, 0} = (0, \dots, 0)$, and the checker verifies $R_{\text{cd}}[0]((0,\dots,0), 0) = 0 = qo_0$.
- *Step $i$:* Write $S_{\le i-1} = 2^i Q_i + R_i$ with $Q_i = \lfloor S_{\le i-1} / 2^i \rfloor$ and $0 \le R_i < 2^i$. Let $\Delta_i = k_i + \sum_{j=0}^{m-1} c_j b_{j,i}$, so $S_{\le i} = S_{\le i-1} + 2^i \Delta_i = 2^i(Q_i + \Delta_i) + R_i$. Since $0 \le R_i < 2^i$, $\lfloor S_{\le i} / 2^i \rfloor = Q_i + \Delta_i$. Moreover, for $S_{\le dw-1} = S_{\le i} + \sum_{m=i+1}^{dw-1} 2^m (\cdots)$, all terms $m \ge i + 1$ are multiples of $2^{i+1}$, so $\lfloor S_{\le dw-1} / 2^i \rfloor \equiv \lfloor S_{\le i} / 2^i \rfloor = Q_i + \Delta_i \pmod{2}$.
  In the checker, $\text{tot}_i = \text{carry}_i^* + k_i + \sum_{j : b_{j,i}=1} (c_j \bmod 2^{dw-i})$ as an exact integer. Because $\text{carry}_i^* \equiv Q_i \pmod{2^{dw-i}}$ and $(c_j \bmod 2^{dw-i}) \equiv c_j \pmod{2^{dw-i}}$, we have
  $$\text{tot}_i \equiv Q_i + \Delta_i = \left\lfloor \frac{S_{\le i}}{2^i} \right\rfloor \pmod{2^{dw - i}}.$$
  1. Since $dw - i \ge 1$, $2 \mid 2^{dw - i}$, so $\text{tot}_i \bmod 2 = (Q_i + \Delta_i) \bmod 2 = \lfloor S_{\le dw-1} / 2^i \rfloor \bmod 2$, which the checker verifies equals bit $i$ emitted by `out_a` at $qo_i$.
  2. When $i < dw - 1$, writing $\text{tot}_i = (Q_i + \Delta_i) + r \cdot 2^{dw-i}$ ($r \in \mathbb{Z}$) gives $\lfloor \text{tot}_i / 2 \rfloor = \lfloor (Q_i + \Delta_i) / 2 \rfloor + r \cdot 2^{dw-i-1} \equiv \lfloor \lfloor S_{\le i} / 2^i \rfloor / 2 \rfloor = \lfloor S_{\le i} / 2^{i+1} \rfloor \pmod{2^{dw-i-1}}$. Thus `c_next = (tot_i >> 1) & (2^{dw-i-1} - 1)` equals $\text{carry}_{i+1}^*$, and the checker verifies $R_{\text{cd}}[i+1](q_{\text{tup}, i+1}, \text{carry}_{i+1}^*) = qo_{i+1}$.

Summing bit $i$ of `out_a` over $i = 0, \dots, dw - 1$ yields $S_{\le dw-1} \bmod 2^{dw}$. $\square$

#### Lemma L6 (Inductive soundness of all seven derivation kinds)
- **Spec & Checker Functions:** `docs/CERTIFICATE_FORMAT.md` Section 5.3 Step B (`verify_atoms_and_derivations`).
- **Status:** `Proved under stated assumptions` (Assumptions A2, A3).

*Statement.* Every derivation `d = derivs[did]` accepted in Step B establishes its exact bit-vector equation on `out_a = atoms[d.atom_id]` at width $dw = d.\text{width} = \text{out\_a.width}$:
- `"VAR"`: $\llbracket \mathcal{A}_{\text{out\_a}} \rrbracket(\mathbf{x}) = x_{d.\text{stream}} \bmod 2^{dw}$ (`outs[i] = [2]` outputs bit $0$ for input bit $0$ and bit $1$ for input bit $1$).
- `"CONST"`: $\llbracket \mathcal{A}_{\text{out\_a}} \rrbracket(\mathbf{x}) = d.\text{val} \in [0, 2^{dw}-1]$.
- `"NOT"`: $\llbracket \mathcal{A}_{\text{out\_a}} \rrbracket(\mathbf{x}) = (2^{dw} - 1) - \llbracket \mathcal{A}_{d.\text{src}} \rrbracket(\mathbf{x})$ (XORing every output mask with $2^S - 1$ complements every bit at identical transitions).
- `"BITWISE"`: `R[0](0,0) = 0`, output-bit equality across all $\sigma \in \{0,1\}^{|U|}$, and transition preservation `(nq1, nq2) -> nqo` in `R[i+1]` imply by induction on $i = 0, \dots, dw - 1$ that $\llbracket \mathcal{A}_{\text{out\_a}} \rrbracket(\mathbf{x}) = \llbracket \mathcal{A}_{\text{lhs}} \rrbracket(\mathbf{x}) \mathbin{\mathrm{op}} \llbracket \mathcal{A}_{\text{rhs}} \rrbracket(\mathbf{x})$.
- `"TRUNC"` ($1 \le dw \le \text{sa.width}$): `R_tr[0](0) = 0`, bit equality on layers $0 \dots dw - 1$, and transition preservation imply $\llbracket \mathcal{A}_{\text{out\_a}} \rrbracket(\mathbf{x}) = \llbracket \mathcal{A}_{\text{src}} \rrbracket(\mathbf{x}) \bmod 2^{dw}$.
- `"SHL_CONST"` and `"CARRY_DET"`: proved in Lemmas L4 and L5. $\square$

#### Lemma L7 (Soundness of bit-lowering proofs, DAG node weighted forms, and implicit atom-width preservation; Hard Step 4c)
- **Spec & Checker Functions:** `docs/CERTIFICATE_FORMAT.md` Section 5.4 (`_parse_weighted`, `_w_add`, `_w_scale`, `_verify_lowering_proof`, `verify_dag_node_proofs`).
- **Status:** `Proved under stated assumptions` (Assumptions A1--A3).

*Statement.* Suppose `verify_dag_node_proofs(node_map, topo, node_proofs, w, atoms, derivs)` returns `(w_root, bit_root)`. Then for every node $u \in \text{topo}$:
1. Every atom ID `aid` occurring with nonzero coefficient in `w_map[u]` satisfies `atoms[aid].width == w` (even though `_parse_weighted` itself does not inspect `atoms[aid].width`).
2. $\llbracket w_{\text{map}}[u] \rrbracket_w(\mathbf{x}) := \big(K_u + \sum_{\text{aid}} c_{u,\text{aid}} \llbracket \mathcal{A}_{\text{aid}} \rrbracket(\mathbf{x})\big) \bmod 2^w = \llbracket u \rrbracket_w(\mathbf{x})$, and whenever `bit_map[u] = ba` is recorded, `atoms[ba].width == w` and $\llbracket \mathcal{A}_{ba} \rrbracket(\mathbf{x}) = \llbracket u \rrbracket_w(\mathbf{x})$.

*Proof.* First check `_verify_lowering_proof(low, child_w, child_bit_atom, w, atoms, derivs)` assuming (1)--(2) hold for `child_w`: the function explicitly checks `atoms[aid].width == w` at entry (`tools/verify_cert_standalone.py` line 1214). In `"CACHE"`, `aid == child_bit_atom`; in `"CONST"`, `terms == {}` and `derivs[did]` proves $\mathcal{A}_{\text{aid}} = K$; in `"IDENTITY"`, `child_w = (0, {aid: 1})`; in `"NOT"`, `child_w = (2^w - 1, {src: 2^w - 1}) \equiv -\mathcal{A}_{\text{src}} - 1 \equiv \sim \mathcal{A}_{\text{src}} \pmod{2^w}$ matched by a `"NOT"` derivation; in `"CARRY_DET"`, matched directly by Lemma L5; and in `"FACTOR2_ZERO"`, `"FACTOR2_SHL"`, `"FACTOR2_SHL_ADDK"` ($0 < s < w$, $e = w - s$), every coefficient $c$ in `child_w` is divisible by $2^s$, so $c \cdot \mathcal{A}_{\text{src}} \equiv 2^s \cdot ((c \gg s) \bmod 2^e) \cdot (\mathcal{A}_{\text{src}} \bmod 2^e) \pmod{2^w}$. By Lemma L6 (`"TRUNC"` to width $e$), Lemma L5 (`"CARRY_DET"` at width $e$), and Lemma L4 (`"SHL_CONST"` by $s$ back to width $w$, plus optional `"CARRY_DET"` adding $K$ at width $w$), $\llbracket \mathcal{A}_{\text{aid}} \rrbracket(\mathbf{x}) \equiv \llbracket \text{child\_w} \rrbracket_w(\mathbf{x}) \pmod{2^w}$.

Now proceed by structural induction along `topo`: in `verify_dag_node_proofs`, `wu` is parsed by `_parse_weighted` and then required to equal `exp` (`wu == exp`, comparing `K` and the exact `dict` of nonzero `aid -> coeff` pairs):
- `"VAR"`: `d.kind == "VAR"`, `d.width == w`, `d.atom_id == ba` (so `atoms[ba].width == w`), and `wu == (0, {ba: 1})`.
- `"CONST"`: `c = nd.val & mask`, `d.kind == "CONST"`, `d.width == w`, `d.atom_id == ba` (so `atoms[ba].width == w`), and `wu == (c, {})` (no atom keys).
- `"NEG"`, `"NOT"`, `"ADD"`, `"SUB"`, `"MUL"` (requiring at least one child to have empty `terms`, i.e., a pure constant modulo $2^w$), and `"SHL"` (requiring `wr.terms == {}`, validating `0 <= sv_z <= 2^w - 1` via Lemma L1, returning `(0, {})` if `sv_z >= w` and `_w_scale(wl, 1 << sv_z, mask)` otherwise): in every case `exp` is built from `w_map[lhs]` and `w_map[rhs]` by `_w_add` and `_w_scale`, so `keys(wu.terms) \subseteq keys(w_map[lhs].terms) \cup keys(w_map[rhs].terms)`, preserving `atoms[aid].width == w` and modular semantics. (If `"NOT"` also supplies `bit_atom = ba`, `d.kind == "NOT"` with `d.src == bit_map[lhs]` enforces `atoms[ba].width == atoms[bit_map[lhs]].width == w`.)
- `"AND"`, `"OR"`, `"XOR"`: `_verify_lowering_proof` produces width-$w$ atoms `lhs_aid`, `rhs_aid` equal to the left and right children; `d.kind == "BITWISE"` enforces `atoms[ba].width == w` and $\llbracket \mathcal{A}_{ba} \rrbracket = \llbracket \text{lhs} \rrbracket_w \mathbin{\mathrm{op}} \llbracket \text{rhs} \rrbracket_w$; and `exp` is either `(at.const_val & mask, {})` (when `at.is_const`, where bit-sum definition gives `at.const_val == \llbracket \mathcal{A}_{ba} \rrbracket`) or `(0, {ba: 1})`, so all atom keys in `wu` have `width == w`. $\square$

#### Lemma L8 (Potential closure over reachable product states and telescoping cancellation; Hard Step 4a)
- **Spec & Checker Functions:** `docs/CERTIFICATE_FORMAT.md` Section 5.5 (`verify_a6_certificate`).
- **Status:** `Proved here` (given Lemma L7 and `docs/THEORY.md` Theorem 4).

*Statement.* If Section 5.5 succeeds on `diff_w = w1 - w2` and `pot = cert.potential`, then $\llbracket w_1 \rrbracket_w(\mathbf{x}) - \llbracket w_2 \rrbracket_w(\mathbf{x}) \equiv 0 \pmod{2^w}$ for all $\mathbf{x} \in (\mathbb{Z}/2^w\mathbb{Z})^t$.

*Proof.* By Lemma L7, every atom in `diff_w` has `width == w`, and $\llbracket \text{diff\_w} \rrbracket_w(\mathbf{x}) \equiv \llbracket \text{dag1} \rrbracket_w(\mathbf{x}) - \llbracket \text{dag2} \rrbracket_w(\mathbf{x}) \pmod{2^w}$. Section 5.5 verifies `pot.K == diff_w.K`, `pot.terms == sorted(diff_w.terms)`, `pot.streams` is the exact sorted union of streams of `term_atoms`, `pot.stateful_pos` lists all non-stateless atoms in `term_atoms`, `layer_maps[0]` maps `(0, ..., 0)` to index `0`, and for every `0 <= i < w`, every state tuple `qt` in `pot.layers[i]`, and every $\sigma \in \{0,1\}^{|\text{pot.streams}|}$:
1. when $i < w - 1$, the successor tuple `nq_tup` belongs to `layer_maps[i + 1]` (so `pot.layers` contains the initial tuple and is closed under all transitions, hence contains all forward-reachable product states $R_i \subseteq \mathrm{dom}(\text{layer\_maps}[i])$); and
2. $U[i][q_{\text{idx}}] \equiv g_i(qt, \sigma) + 2 \, U[i+1][\text{next}] \pmod{2^{w-i}}$ (with $U_w := 0$ at $i = w - 1$).

Restricting $U[i]$ to $R_i$ satisfies all hypotheses of the sufficiency direction ($\Leftarrow$) of `docs/THEORY.md` Theorem 4, yielding $W_0((0,\dots,0), \mathbf{x}) \equiv U[0][0] \pmod{2^w}$ for every $\mathbf{x}$. Finally, `(diff_w.K + U[0][0]) & mask == 0` implies $\llbracket \text{diff\_w} \rrbracket_w(\mathbf{x}) \equiv \text{diff\_w.K} + U[0][0] \equiv 0 \pmod{2^w}$. Combining Lemmas L1--L8 proves Theorem T1. $\square$

### 3.4 External Assumptions Used
Assumptions A1--A3 (plus Boundary B1 when transferring from Spec Section 1 semantics to `src/eval_ref.py`).

---

## 4. Schema 2: `RULE1_SYNTACTIC_MINTERM_POLY`

### 4.1 Target Semantic Proposition

**Theorem T2 (Soundness of `RULE1_SYNTACTIC_MINTERM_POLY`).** *Under Assumptions A1--A3, if `_verify_rule1_syntactic(obf, out, w, cert)` returns `ok = true`, then $1 \le w \le 4096$ and $\forall \mathbf{x} \in (\mathbb{Z}/2^w\mathbb{Z})^t,\; \llbracket \text{obf} \rrbracket_w(\mathbf{x}) \equiv \llbracket \text{out} \rrbracket_w(\mathbf{x}) \pmod{2^w}$.*

### 4.2 Checker Steps Table

| Step | Check Performed | Spec Section | `verify_cert_standalone.py` Function |
|---|---|---|---|
| 1 | `1 <= width <= 4096`, standalone parse of `obf` and `out`, `var_names` match with `t <= 25`, `expanded_poly == []`, `minterm_basis` formula check | §6.1, §6.2 (1) | `_verify_rule1_syntactic`, `parse_standalone`, `_verify_minterm_basis`, `_minterm_formula` |
| 2 | `opaque_atoms` parsing, variable subset check, unique canonical AST keys `sym_id = S + idx` | §6.2 (2) | `_verify_rule1_syntactic`, `canonical_ast_key` |
| 3 | `atom_expansions` validation against freshly computed 1-bit pure-Boolean truth tables | §6.1, §6.2 (3) | `_pure_bool_tts`, `_tt_to_minterm_poly`, `_parse_poly_list` |
| 4 | Independent outer-skeleton traversal and formal polynomial expansion of `obf` (`p1`) and `out` (`p2`) without Boolean idempotence, enforcing `[SHIFT_RANGE]`, `MAX_MONOMIAL_EXP` (checked in `_poly_mul`/`polyMul` before skipping zero-coefficient products mod $2^w$), and `POLY_CAP` (checked during multiplication and after cancellation in `_poly_add`/`polyAdd`) | §6.1, §6.2 (4) | `_outer_nodes`, `expand_graph`, `_poly_add`, `_poly_scale`, `_poly_mul` |
| 5 | `diff = p1 - p2 == {}`, `used_sigs_actual == declared_sigs`, and `used_opaque_sids == all opaque_atoms` | §6.2 (5) | `_verify_rule1_syntactic` |

### 4.3 Step-by-Step Lemmas (Including Hard Step 2)

#### Lemma L9 (Pointwise partition of unity and 1-bit pure-Boolean minterm expansion; Hard Step 2a)
- **Spec & Checker Functions:** `docs/CERTIFICATE_FORMAT.md` Section 6.1 (`_pure_bool_tts`, `_minterm_formula`, `_tt_to_minterm_poly`).
- **Status:** `Proved under stated assumptions` (Assumptions A1, A2).

*Statement.* Let $t \le 25$, $S = 2^t$, and for each $\sigma \in \{0, \dots, S-1\}$ let $M_\sigma(\mathbf{x}) \in [0, 2^w - 1]$ be the $w$-bit value of `_minterm_formula(sig, var_names)` (with $M_0(\mathbf{x}) = (\sim x_0) \& \dots \& (\sim x_{t-1})$, and $M_0 := 2^w - 1$ when $t = 0$). Then:
1. For every $\mathbf{x} \in (\mathbb{Z}/2^w\mathbb{Z})^t$ and every bit position $i \in \{0, \dots, w-1\}$, bit $i$ of $M_\sigma(\mathbf{x})$ equals $1$ for the unique signature $\sigma = \sigma_i(\mathbf{x}) := \sum_{k=0}^{t-1} x_{k,i} 2^k$ and $0$ for all $\tau \neq \sigma$; hence $\sum_{\sigma=0}^{S-1} M_\sigma(\mathbf{x}) = 2^w - 1 \equiv -1 \pmod{2^w}$.
2. For any node $u$ where `_pure_bool_tts` returns a non-`null` tuple $b = (b_0, \dots, b_{S-1}) \in \{0,1\}^S$, bit $i$ of $\llbracket u \rrbracket_w(\mathbf{x})$ equals $b_{\sigma_i(\mathbf{x})}$ for every $0 \le i < w$, and
$$\llbracket u \rrbracket_w(\mathbf{x}) \equiv (-b_0) + \sum_{\sigma=1}^{S-1} (b_\sigma - b_0)\, M_\sigma(\mathbf{x}) \pmod{2^w}.$$

*Proof.* (1) Bitwise `&` and `~` act independently on each bit $i \in \{0, \dots, w-1\}$, and the conjunction of literals matching $\sigma$ evaluates to $1$ at bit $i$ iff $(x_{0,i}, \dots, x_{t-1,i})$ equals the binary representation of $\sigma$. Thus at each bit $i$, exactly one $M_\sigma(\mathbf{x})$ has bit $i$ equal to $1$, so their integer sum has no carries between bits and equals $\sum_{i=0}^{w-1} 2^i = 2^w - 1 \equiv -1 \pmod{2^w}$.
(2) Structural induction on `VAR`, `CONST(0)`, `CONST(2^w - 1)`, `NOT`, `AND`, `OR`, `XOR` in `_pure_bool_tts` shows that bit $i$ of $\llbracket u \rrbracket_w(\mathbf{x})$ is $b_{\sigma_i(\mathbf{x})}$. Therefore $\llbracket u \rrbracket_w(\mathbf{x}) = \sum_{i=0}^{w-1} 2^i b_{\sigma_i(\mathbf{x})} = \sum_{\sigma=0}^{S-1} b_\sigma M_\sigma(\mathbf{x})$. Substituting $M_0(\mathbf{x}) \equiv -1 - \sum_{\sigma=1}^{S-1} M_\sigma(\mathbf{x}) \pmod{2^w}$ yields $(-b_0) + \sum_{\sigma=1}^{S-1} (b_\sigma - b_0) M_\sigma(\mathbf{x}) \pmod{2^w}$, which matches `_tt_to_minterm_poly(b, mask)` term-for-term. $\square$

#### Lemma L10 (Formal polynomial ring homomorphism without Boolean idempotence; Hard Step 2b)
- **Spec & Checker Functions:** `docs/CERTIFICATE_FORMAT.md` Sections 6.1--6.2 (`_poly_add`, `_poly_scale`, `_poly_mul`, `_outer_nodes`, `_verify_rule1_syntactic`).
- **Status:** `Proved under stated assumptions` (Assumptions A1--A3).

*Statement.* Let $P = (\mathbb{Z}/2^w\mathbb{Z})[Y_0, \dots, Y_{S-2}, Z_0, \dots, Z_{r-1}]$ be the commutative polynomial ring in formal indeterminates $Y_{\sigma-1}$ (for $1 \le \sigma \le S - 1$, symbol ID $\sigma - 1$) and $Z_j$ (for `opaque_atoms[j]`, symbol ID $S + j$). Define the evaluation map
$$\Phi : P \longrightarrow \mathrm{Func}\big((\mathbb{Z}/2^w\mathbb{Z})^t,\, \mathbb{Z}/2^w\mathbb{Z}\big)$$
sending $Y_{\sigma-1} \mapsto \llbracket M_\sigma \rrbracket_w$ and $Z_j \mapsto \llbracket \text{opaque\_atoms}[j].\text{expr} \rrbracket_w$. Then $\Phi$ is a unital ring homomorphism, and in `_verify_rule1_syntactic`, $\Phi(p_1) = \llbracket \text{obf} \rrbracket_w$ and $\Phi(p_2) = \llbracket \text{out} \rrbracket_w$; hence `poly_add(p1, p2, mask, -1) == {}` implies $\llbracket \text{obf} \rrbracket_w(\mathbf{x}) = \llbracket \text{out} \rrbracket_w(\mathbf{x})$ for all $\mathbf{x}$.

*Proof.* In `Poly`, a monomial is a sorted multiset tuple of symbol IDs (`[2] * [2] = [2, 2]`) with no idempotence reduction $Y^2 = Y$ and no orthogonality reduction $Y_a Y_b = 0$ (indeed, on $w$-bit masks with $w \ge 2$, $(-1)^2 = 1 \not\equiv -1 \pmod{2^w}$, so imposing $Y^2 = Y$ would be unsound). Because $(\mathbb{Z}/2^w\mathbb{Z})^t \to \mathbb{Z}/2^w\mathbb{Z}$ under pointwise $+, -, \cdot \bmod 2^w$ is a commutative unital ring, the universal property of the free commutative polynomial ring $P$ guarantees that $\Phi$ is a well-defined unital ring homomorphism regardless of algebraic relations satisfied by the images $\Phi(Y_{\sigma-1}), \Phi(Z_j)$ (such relations only enlarge $\ker(\Phi)$, never invalidating $p = 0 \implies \Phi(p) = 0$).

Now verify $\Phi(\text{pmemo}[u]) = \llbracket u \rrbracket_w$ by bottom-up induction on `u in outer_nodes(g, w)`:
- `CONST`: constant polynomial $v \bmod 2^w$.
- `VAR`, or `AND`/`OR`/`XOR` with `tts[u] != null`: $\Phi(\text{pmemo}[u]) = \llbracket u \rrbracket_w$ by Lemma L9(2).
- `AND`/`OR`/`XOR` with `tts[u] == null`: matched via `canonical_ast_key` in the shared `CanonicalAstInterner` to `sid = S + j`, where Lemma L2 guarantees $\llbracket u \rrbracket_w = \llbracket \text{opaque\_atoms}[j].\text{expr} \rrbracket_w = \Phi(Z_j)$.
- `NEG`, `NOT` ($\sim a \equiv -a - 1 \pmod{2^w}$), `ADD`, `SUB` (checking `len(out) <= 200000` after cancellation in `_poly_add`/`polyAdd`), `MUL` (checking `m1.length + m2.length <= 2048` before skipping zero-coefficient products mod $2^w$, and checking `len(out) <= 200000`), and `SHL` (validating $0 \le sv \le 2^w - 1$ via Lemma L1 and scaling by $0$ if $sv \ge w$ else $2^{sv} \bmod 2^w$): preserved because $\Phi$ is a ring homomorphism.

Thus $\Phi(p_1 - p_2) = \Phi(p_1) - \Phi(p_2) = \llbracket \text{obf} \rrbracket_w - \llbracket \text{out} \rrbracket_w$. Since `diff == {}` means $p_1 - p_2 = 0 \in P$, $\Phi(p_1 - p_2) = 0$, proving Theorem T2. $\square$

### 4.4 External Assumptions Used
Assumptions A1--A3 (and Boundary B1 for `src/eval_ref.py` alignment).

---

## 5. Schema 3: `RULE1_ATOM_SIMP_MINTERM_POLY`

### 5.1 Target Semantic Proposition

**Theorem T3 (Soundness of `RULE1_ATOM_SIMP_MINTERM_POLY`).** *Under Assumptions A1--A3, if `_verify_rule1_atom_simp(obf, out, w, cert)` returns `ok = true`, then $1 \le w \le 4096$ and $\forall \mathbf{x} \in (\mathbb{Z}/2^w\mathbb{Z})^t,\; \llbracket \text{obf} \rrbracket_w(\mathbf{x}) \equiv \llbracket \text{out} \rrbracket_w(\mathbf{x}) \pmod{2^w}$.*

### 5.2 Checker Steps Table

| Step | Check Performed | Spec Section | `verify_cert_standalone.py` Function |
|---|---|---|---|
| 1 | `1 <= width <= 4096`, standalone parse of `obf` and `out`, `var_names` match with `t <= 25`, `expanded_poly == []`, `minterm_basis` validation | §6.1, §6.3 (1) | `_verify_rule1_atom_simp`, `parse_standalone`, `_verify_minterm_basis` |
| 2 | Full verification of embedded carry-automaton `atoms` and `derivations` | §5.3, §6.3 (2) | `verify_atoms_and_derivations` |
| 3 | `symbolic_atoms` validation (`sym_id = S + idx`, unique `aid`, `atoms[aid].width == width`, non-constant and non-1-state-invariant) | §6.3 (3) | `_verify_rule1_atom_simp`, `_atom_full_tt_if_1state_inv` |
| 4 | `simplified_subtrees` validation: `subdag` matches `ent.expr`, `verify_dag_node_proofs` yields `root_ba == result_atom_id`, and `ent.poly` equals the constant, minterm, or symbolic-atom polynomial of `atoms[root_ba]` | §4, §5.4, §6.3 (4) | `parse_cert_dag_and_match`, `verify_dag_node_proofs`, `_atom_full_tt_if_1state_inv`, `_tt_to_minterm_poly` |
| 5 | Independent outer polynomial expansion of `obf` (`p1`) and `out` (`p2`), substituting `simp_key_to_poly[ck]` at non-pure-Boolean bitwise subtrees, and checking `p1 - p2 == {}` | §6.3 (5--6) | `expand_graph`, `_outer_nodes`, `_poly_add`, `_poly_mul` |

### 5.3 Step-by-Step Lemmas (Including Hard Step 2 for Symbolic Carry Atoms)

#### Lemma L11 (Equivalence of simplified bitwise subtrees and symbolic carry-automaton atoms; Hard Step 2c)
- **Spec & Checker Functions:** `docs/CERTIFICATE_FORMAT.md` Section 6.3 (`_atom_full_tt_if_1state_inv`, `_verify_rule1_atom_simp`).
- **Status:** `Proved under stated assumptions` (Assumptions A1--A3).

*Statement.* Define the evaluation homomorphism $\Phi_{\text{simp}} : (\mathbb{Z}/2^w\mathbb{Z})[Y_0, \dots, Y_{S-2}, Z_0, \dots, Z_{r-1}] \to \mathrm{Func}((\mathbb{Z}/2^w\mathbb{Z})^t, \mathbb{Z}/2^w\mathbb{Z})$ by sending $Y_{\sigma-1} \mapsto \llbracket M_\sigma \rrbracket_w$ and, for each `symbolic_atoms[j]` with `aid = symbolic_atoms[j].atom_id` (symbol ID $S + j$), sending $Z_j \mapsto \llbracket \mathcal{A}_{\text{aid}} \rrbracket$ (which has `width == w` by Step 3). Then for every entry `ent` validated in `simplified_subtrees` with canonical key `ck` and verified polynomial `true_p`, and for every node $u$ in `g1` or `g2` with `canonical_ast_key(g, u) == ck`, $\Phi_{\text{simp}}(\text{true\_p}) = \llbracket u \rrbracket_w$.

*Proof.* By Lemmas L3--L6, every atom `at` in `atoms` has verified total semantics $\llbracket \mathcal{A}_{\text{at}} \rrbracket$. For each `ent` in `simplified_subtrees`, Lemma L2 proves that `ent.subdag` has the same semantics as `gs = parse_standalone(ent.expr, w)` (and as any subtree $u$ with matching canonical AST key `ck`), while Lemma L7 proves `root_ba = ent.result_atom_id` has `atoms[root_ba].width == w` and $\llbracket \mathcal{A}_{\text{root\_ba}} \rrbracket(\mathbf{x}) = \llbracket \text{ent.subdag} \rrbracket_w(\mathbf{x}) = \llbracket u \rrbracket_w(\mathbf{x})$. Three mutually exclusive cases construct `true_p`:
1. `at.is_const`: `at.streams == []` and `at.is_stateless`, so $\llbracket \mathcal{A}_{\text{root\_ba}} \rrbracket(\mathbf{x}) = \text{at.const\_val} \bmod 2^w = \Phi_{\text{simp}}(\text{true\_p})(\mathbf{x})$.
2. `_atom_full_tt_if_1state_inv(at, t)` returns $b \in \{0,1\}^S$: `at` has 1 state at every layer $0 \le i < w$ and the exact same output mask $o_0$ at every layer, so bit $i$ of $\llbracket \mathcal{A}_{\text{root\_ba}} \rrbracket(\mathbf{x})$ equals $b_{\sigma_i(\mathbf{x})}$ for all $0 \le i < w$. By Lemma L9(2), $\Phi_{\text{simp}}(\text{tt\_to\_minterm\_poly}(b, \text{mask})) = \llbracket \mathcal{A}_{\text{root\_ba}} \rrbracket = \llbracket u \rrbracket_w$.
3. Otherwise: `root_ba` is mapped to $Z_j$ (`sym_id = S + j`), `true_p = {[S + j]: 1}`, and $\Phi_{\text{simp}}(Z_j) = \llbracket \mathcal{A}_{\text{root\_ba}} \rrbracket = \llbracket u \rrbracket_w$ (note that two distinct subtrees reducing to the *same* verified `root_ba` soundly map to the same indeterminate $Z_j$ because both compute $\llbracket \mathcal{A}_{\text{root\_ba}} \rrbracket$).

Applying the homomorphism argument of Lemma L10 with $\Phi_{\text{simp}}$ gives $\Phi_{\text{simp}}(p_1) = \llbracket \text{obf} \rrbracket_w$ and $\Phi_{\text{simp}}(p_2) = \llbracket \text{out} \rrbracket_w$; hence $p_1 - p_2 = 0$ implies $\llbracket \text{obf} \rrbracket_w = \llbracket \text{out} \rrbracket_w$, proving Theorem T3. $\square$

### 5.4 External Assumptions Used
Assumptions A1--A3 (and Boundary B1 for `src/eval_ref.py` alignment).

---

## 6. Schema 4: `RULE2_FALLING_FACTORIAL`

### 6.1 Target Semantic Proposition

**Theorem T4 (Soundness of `RULE2_FALLING_FACTORIAL`).** *Under Assumptions A1--A3, if `verify_rule2_certificate(obf, out, w, cert)` returns `ok = true`, then $1 \le w \le 4096$ and $\forall \mathbf{x} \in (\mathbb{Z}/2^w\mathbb{Z})^t,\; \llbracket \text{obf} \rrbracket_w(\mathbf{x}) \equiv \llbracket \text{out} \rrbracket_w(\mathbf{x}) \pmod{2^w}$.*

### 6.2 Checker Steps Table

| Step | Check Performed | Spec Section | `verify_cert_standalone.py` Function |
|---|---|---|---|
| 1 | `cert_type`, `1 <= width <= 4096`, standalone parse of `obf` and `out`, sorted unique `var_names` match | §7.2 (1) | `verify_rule2_certificate`, `parse_standalone` |
| 2 | Independent expansion of `obf` and `out` in $(\mathbb{Z}/2^w\mathbb{Z})[x_0, \dots, x_{t-1}]$ with exact integer exponent vectors $e_i \in [0, 2048]$ (`MAX_MONOMIAL_EXP` checked in `_ep_mul`/`epMul` before skipping zero-coefficient products mod $2^w$), `[SHIFT_RANGE]`, and `POLY_CAP = 200000` (checked during multiplication and after cancellation in `_ep_add`/`epAdd`) | §7.2 (2) | `_graph_to_power_poly`, `_ep_add`, `_ep_scale`, `_ep_mul`, `validate_shl_shift_z` |
| 3 | Exact entry-by-entry match between `cert.monomial_poly` and `true_mon = p1 - p2` | §7.2 (3) | `verify_rule2_certificate` |
| 4 | Independent iterative exact-integer Stirling conversion from `true_mon` to falling-factorial basis `true_ff` modulo $2^w$ | §7.2 (4) | `_stirling2_row`, `_power_to_ff_exact` |
| 5 | Exact match `decl_ff == true_ff` and independent verification of $\nu_2(c_{\mathbf{d}}) + \sum_{j=0}^{t-1} \nu_2(d_j!) \ge w$ on every nonzero term | §7.2 (5) | `_v2_int`, `_v2_fact`, `verify_rule2_certificate` |

### 6.3 Step-by-Step Lemmas (Including Hard Step 5)

#### Lemma L12 (Exact power-monomial and falling-factorial polynomial identity; Hard Step 5a)
- **Spec & Checker Functions:** `docs/CERTIFICATE_FORMAT.md` Section 7.2 steps 2--4 (`_ep_mul`, `_graph_to_power_poly`, `_stirling2_row`, `_power_to_ff_exact`).
- **Status:** `Proved under stated assumptions` (Assumptions A1--A3).

*Statement.* If steps 1--4 of `verify_rule2_certificate` succeed without raising `[EXP_LIMIT]`, `[POLY_CAP]`, or `[SHIFT_RANGE]`, then `true_ff` satisfies, as an exact formal polynomial identity in $(\mathbb{Z}/2^w\mathbb{Z})[x_0, \dots, x_{t-1}]$ (and hence pointwise on $(\mathbb{Z}/2^w\mathbb{Z})^t$),
$$\llbracket \text{obf} \rrbracket_w(\mathbf{x}) - \llbracket \text{out} \rrbracket_w(\mathbf{x}) \equiv \sum_{\mathbf{d} \in \mathrm{dom}(\text{true\_ff})} c_{\mathbf{d}} \prod_{j=0}^{t-1} x_j^{\underline{d_j}} \pmod{2^w},$$
where $x^{\underline{d}} := \prod_{r=0}^{d-1} (x - r)$ ($x^{\underline{0}} := 1$).

*Proof.* Soundness requires exactness in three distinct places:
1. **Exact coefficients:** JSON float rejection (`[JSON_FLOAT]`) and arbitrary-precision integers (`Python int` / `BigInt`) keep all coefficients mod $2^w$ exact for $1 \le w \le 4096$.
2. **Exact exponent vectors:** Every variable unit vector has exponent $1$, and in `_ep_mul`/`epMul` every componentwise sum $e_k = e_{1,k} + e_{2,k}$ is checked against `MAX_MONOMIAL_EXP = 2048` (`[EXP_LIMIT]`) before skipping zero-coefficient products `(c1 * c2) & mask == 0` (and `_ep_add`/`epAdd` enforces `POLY_CAP = 200000` after coefficient cancellation as well as during `_ep_mul`/`epMul`). Because $0 \le e_{1,k}, e_{2,k} \le 2048$ implies $0 \le e_k \le 4096 \ll 2^{53} - 1$, exponent addition is exact in both Python `int` and IEEE-754 safe integers in JavaScript (preventing distinct high-degree monomials above $2^{53}$ from colliding). By structural induction on `CONST`, `VAR`, `NEG`, `NOT` ($\sim u \equiv -u - 1 \pmod{2^w}$), `ADD`, `SUB`, `MUL`, and `SHL` (validated by Lemma L1), `true_mon` evaluates to $\llbracket \text{obf} \rrbracket_w(\mathbf{x}) - \llbracket \text{out} \rrbracket_w(\mathbf{x}) \pmod{2^w}$.
3. **Exact Stirling numbers:** `_stirling2_row` computes $S(n, k)$ for $0 \le k \le n \le 2048$ iteratively via $S(n, k) = S(n-1, k-1) + k \, S(n-1, k)$ in arbitrary-precision integers before reducing $S(e_j, k_j) \bmod 2^w$. By the classical identity $X^e = \sum_{k=1}^{e} S(e, k) X^{\underline{k}}$ in $\mathbb{Z}[X]$ for $e \ge 1$ (and $X^0 = 1 = X^{\underline{0}}$), expanding the tensor product over all active variables $e_j > 0$ in `_power_to_ff_exact` preserves exact equality in $(\mathbb{Z}/2^w\mathbb{Z})[x_0, \dots, x_{t-1}]$. $\square$

#### Lemma L13 (2-adic falling-factorial valuation vanishing modulo $2^w$; Hard Step 5b)
- **Spec & Checker Functions:** `docs/CERTIFICATE_FORMAT.md` Section 7.2 step 5 (`_v2_int`, `_v2_fact`, `verify_rule2_certificate`).
- **Status:** `Proved here` (given Lemma L12).

*Statement.* If `decl_ff == true_ff` and every entry $(\mathbf{d}, c_{\mathbf{d}})$ in `true_ff` satisfies `_v2_int(c_d) + sum(_v2_fact(d_j)) >= w`, then $\sum_{\mathbf{d}} c_{\mathbf{d}} \prod_{j=0}^{t-1} x_j^{\underline{d_j}} \equiv 0 \pmod{2^w}$ for every $\mathbf{x} \in \mathbb{Z}^t$.

*Proof.* For any integer $x \in \mathbb{Z}$ and integer $d \ge 0$, the product of $d$ consecutive integers $x^{\underline{d}} = x(x - 1)\cdots(x - d + 1)$ equals $d! \binom{x}{d}$ (including $x < 0$ via $\binom{-m}{d} = (-1)^d \binom{m+d-1}{d} \in \mathbb{Z}$), so $d! \mid x^{\underline{d}}$ in $\mathbb{Z}$. By Legendre's theorem on the 2-adic valuation of factorials, $\nu_2(d!) = d - \mathrm{popcount}(d) = \text{\_v2\_fact}(d)$, while `_v2_int(c)` counts trailing zero bits of $c \in [1, 2^w - 1]$, which equals $\nu_2(c)$. Hence for each nonzero term $(\mathbf{d}, c_{\mathbf{d}})$ and any $\mathbf{x} \in \mathbb{Z}^t$:
- if $c_{\mathbf{d}} \prod_{j=0}^{t-1} x_j^{\underline{d_j}} = 0$, it is trivially divisible by $2^w$;
- otherwise, $\nu_2\!\Big(c_{\mathbf{d}} \prod_{j=0}^{t-1} x_j^{\underline{d_j}}\Big) = \nu_2(c_{\mathbf{d}}) + \sum_{j=0}^{t-1} \nu_2(x_j^{\underline{d_j}}) \ge \nu_2(c_{\mathbf{d}}) + \sum_{j=0}^{t-1} \nu_2(d_j!) \ge w$, so $2^w \mid c_{\mathbf{d}} \prod_{j=0}^{t-1} x_j^{\underline{d_j}}$.

Because `decl_ff == true_ff` ensures no nonzero falling-factorial term was omitted, every term vanishes modulo $2^w$, proving Theorem T4. $\square$

### 6.4 External Assumptions Used
Assumptions A1--A3 (and Boundary B1 for `src/eval_ref.py` alignment).

---

## 7. Summary Table of Lemmas and Proof Status

| ID | Lemma / Boundary | Schemas | Spec Section | `verify_cert_standalone.py` Function(s) | Proof Status |
|---|---|---|---|---|---|
| B1 | Standalone parser alignment with `src/parser.py` + `src/eval_ref.py` | All 4 | §1, §3 | `parse_standalone` | `Not proved (tested only)` |
| L1 | Constant subexpression bridging, shift-reading equality, and `**` expansion (Hard Step 1) | All 4 | §1, §3.3, §3.4 | `eval_const_graph_z`, `eval_cert_dag_const_z`, `validate_shl_shift_z`, `eval_pow_exp_z`, `parse_standalone` | `Proved under stated assumptions` |
| L2 | Certificate DAG acyclicity, orphan check, shift range, and canonical AST match | `A6`, `RULE1_ATOM_SIMP` | §4 | `CanonicalAstInterner`, `canonical_ast_key`, `parse_cert_dag_and_match` | `Proved under stated assumptions` |
| L3 | Total semantics of Step-A atoms, unreachable states, and multi-derivation safety (Hard Step 4a--4b) | `A6`, `RULE1_ATOM_SIMP` | §5.3 | `verify_atoms_and_derivations` | `Proved under stated assumptions` |
| L4 | `SHL_CONST` buffer invariant and harmlessness of unreachable `buf` values (Hard Step 3a) | `A6`, `RULE1_ATOM_SIMP` | §5.3 Step B (6) | `verify_atoms_and_derivations` | `Proved under stated assumptions` |
| L5 | `CARRY_DET` layer-by-layer carry invariant mod $2^{dw-i}$ (Hard Step 3b) | `A6`, `RULE1_ATOM_SIMP` | §5.3 Step B (7) | `verify_atoms_and_derivations` | `Proved under stated assumptions` |
| L6 | Inductive soundness of `VAR`, `CONST`, `NOT`, `BITWISE`, `TRUNC`, `SHL_CONST`, `CARRY_DET` | `A6`, `RULE1_ATOM_SIMP` | §5.3 Step B | `verify_atoms_and_derivations` | `Proved under stated assumptions` |
| L7 | Bit-lowering proofs, DAG node weighted forms, and inductive `width == w` guarantee (Hard Step 4c) | `A6`, `RULE1_ATOM_SIMP` | §5.4 | `_parse_weighted`, `_w_add`, `_w_scale`, `_verify_lowering_proof`, `verify_dag_node_proofs` | `Proved under stated assumptions` |
| L8 | Potential transition closure over reachable product states and telescoping zero check (Hard Step 4a) | `A6` | §5.5 | `verify_a6_certificate` | `Proved here` |
| L9 | Pointwise partition of unity and 1-bit pure-Boolean minterm expansion (Hard Step 2a) | `RULE1_SYNTACTIC`, `RULE1_ATOM_SIMP` | §6.1 | `_minterm_formula`, `_pure_bool_tts`, `_tt_to_minterm_poly` | `Proved under stated assumptions` |
| L10 | Formal polynomial ring homomorphism without Boolean idempotence (Hard Step 2b) | `RULE1_SYNTACTIC` | §6.1, §6.2 | `_poly_add`, `_poly_scale`, `_poly_mul`, `_outer_nodes`, `_verify_rule1_syntactic` | `Proved under stated assumptions` |
| L11 | Sub-DAG equivalence and homomorphism extension to symbolic carry-automaton atoms (Hard Step 2c) | `RULE1_ATOM_SIMP` | §6.3 | `_atom_full_tt_if_1state_inv`, `_verify_rule1_atom_simp` | `Proved under stated assumptions` |
| L12 | Exact integer coefficients, bounded exponent vectors, and iterative Stirling identity (Hard Step 5a) | `RULE2` | §7.2 (1--4) | `_ep_mul`, `_graph_to_power_poly`, `_stirling2_row`, `_power_to_ff_exact` | `Proved under stated assumptions` |
| L13 | 2-adic falling-factorial valuation vanishing modulo $2^w$ (Hard Step 5b) | `RULE2` | §7.2 (5) | `_v2_int`, `_v2_fact`, `verify_rule2_certificate` | `Proved here` |

---

## 8. Notes on Check-Deletion Equivalence and Witness-Only Checks

Single-check deletion testing (`scripts/run_checker_mutation_analysis.py`, `M01`--`M28`) deletes one guard at a time in temporary copies of `tools/verify_cert_standalone.py` and `tools/verify_cert_standalone.mjs`. All checks remain enabled in both checkers; this section records why `3` of the `28` deletions (`M04`, `M07`, `M09`) leave the boolean verdict unchanged on every input at the public entry points (`verify_certificate` / `verifyCertificate`, `parse_standalone` / `parseStandalone`, and the command-line interface), why `3` checks per checker (`M25`, `M27`, Python `M28`, and Node.js `M24`) can only flip `REJECT -> ACCEPT` on equivalent expression pairs, and the test-input scope of the remaining equal-only checks.

### 8.1 Verdict-Equivalent Check Deletions (`M04`, `M07`, `M09`)

1. **`M04` (Unary `lhs` `MAX_DAG_NODE_ID` bound in `parse_cert_dag_and_match` / `parseCertDagAndMatch`, `.py` L636, `.mjs` L875).**
   Before the DFS loop runs, `node_map` / `nodeMap` is populated exclusively with integer node IDs satisfying $0 \le \text{id} \le \text{MAX\_DAG\_NODE\_ID} = 1{,}000{,}000$ (`.py` L595--601; `.mjs` L832--842, stored as JavaScript `Number` keys). Deleting the range guard $0 \le \text{lhs} \le \text{MAX\_DAG\_NODE\_ID}$ on unary `lhs` while retaining integer validation leaves the immediately following membership test `if lhs not in node_map:` (`.py` L638) / `if (!nodeMap.has(lhs))` (`.mjs` L881). Any integer `lhs` outside $[0, 1{,}000{,}000]$ (including `BigInt` values in `.mjs`, since `Map` uses `SameValueZero` and `nodeMap` holds only `Number` keys in $[0, 1{,}000{,}000]$) is absent from `node_map` / `nodeMap` and immediately rejected (`ok = false`). Only the error string changes (`Missing unary child ...` instead of `[NODE_ID_RANGE] ...`), never the boolean verdict. When calling Python `verify_certificate` directly in-process with a Python `int` exceeding `4,300` decimal digits, the `M04`-deleted copy raises `ValueError` while formatting `{lhs}` at `.py` L639, which `verify_certificate`'s outer exception handler (`.py` L2549--2550) catches and still returns as `ok = false`; integers loaded from JSON are capped at `4,096` digits (`[INT_DIGITS]`) and never reach that path.

2. **`M07` (`BITWISE` initial bisimulation `R[0](0, 0) == 0` in `verify_atoms_and_derivations` / `verifyAtomsAndDerivations`, `.py` L895, `.mjs` L1430).**
   Step A checks that layer `0` of every atom has `len(outs[0]) == 1` (`.py` L780, `.mjs` L1173), so `len(a1.outs[0]) == len(a2.outs[0]) == len(out_a.outs[0]) == 1`. In `"BITWISE"`, `state_map[0]` is required to be non-empty (`.py` L882, `.mjs` L1389--1391), and every triple `[q1, q2, qo]` in `state_map[0]` must satisfy $0 \le q_1 < 1$, $0 \le q_2 < 1$, and $0 \le q_o < 1$ (`.py` L889, `.mjs` L1402--1404). Thus `[0, 0, 0]` is the unique admissible triple in `state_map[0]`, forcing `R[0](0, 0) == 0` whenever line 895 / line 1430 is reached.

3. **`M09` (`TRUNC` width upper bound `dw <= sa.width` in `verify_atoms_and_derivations` / `verifyAtomsAndDerivations`, `.py` L953, `.mjs` L1487).**
   Deleting `dw <= sa.width` while retaining `dw == out_a.width >= 1` and `len(state_map) == dw` (`.py` L953--955, `.mjs` L1487--1493) leaves all inputs with `dw <= sa.width` unchanged. Whenever `dw > sa.width >= 1`, the layer loop iterates $i = 0, \dots, dw - 1$ over non-empty `state_map[i]` layers (`.py` L958--960, `.mjs` L1498--1502); at $i = \text{sa.width} < dw$, indexing `len(sa.outs[i])` (`.py` L966) raises `IndexError` (caught by `verify_certificate` at `.py` L2549--2550 and returned as `ok = false`) and indexing `sa.outs[i].length` (`.mjs` L1503, where `sa.outs[sa.width]` is `undefined`) raises `TypeError` (caught by `verifyCertificate` at `.mjs` L3686--3688 and returned as `ok = false`). Hence no input produces a different boolean verdict at the public entry points; this equivalence relies on outer exception handling in `verify_certificate` / `verifyCertificate`, whereas calling the internal function `verify_a6_certificate` (or `verifyA6CarryAutomatonPotential`) directly allows the exception to propagate uncaught.

### 8.2 Checks Triggerable Only on Equivalent Pairs (`M25`, `M27`, Python `M28`, and Node.js `M24`)

- **`M25` (`symbolic_atoms` uniqueness and `atoms[aid].width == width` in `RULE1_ATOM_SIMP`, `.py` L2037, `.mjs` L3086--3092).**
  By Lemma L7, every `root_ba` verified by `verify_dag_node_proofs` at certificate width $w$ already satisfies `atoms[root_ba].width == w`. Consequently, any entry in `symbolic_atoms` with `atoms[aid].width != w` cannot equal `root_ba` for any simplified subtree and never appears in the expanded outer polynomials $p_1$ or $p_2$. Likewise, if a width-$w$ `aid` is listed more than once in `symbolic_atoms`, `atom_id_to_sym[aid]` / `atomIdToSym.set(aid, ...)` deterministically assigns one fixed symbol ID to `aid`, so every occurrence of `root_ba == aid` still maps to the same indeterminate $Z_j$ representing $\llbracket \mathcal{A}_{\text{aid}} \rrbracket$ in Lemma L11. Deleting `M25` can therefore accept malformed `symbolic_atoms` lists on equivalent pairs, never a non-equivalent pair.

- **`M27` (`monomial_poly` match against `true_mon` in `RULE2_FALLING_FACTORIAL`, `.py` L2424, `.mjs` L3568--3576).**
  Both checkers compute the falling-factorial expansion `true_ff` / `trueFf` directly from the independently expanded power-monomial difference `true_mon = p1 - p2` (`.py` L2428, `.mjs` L3579), not from `cert.monomial_poly`, and then verify `decl_ff == true_ff` and $\nu_2(c_{\mathbf{d}}) + \sum_j \nu_2(d_j!) \ge w$ on every nonzero term (Lemmas L12--L13). Thus `cert.monomial_poly` is purely a declared intermediate witness: deleting `M27` can accept an equivalent pair carrying an inaccurate `monomial_poly`, never a non-equivalent pair.

- **`M24` in Python vs. Node.js (`result_atom_id == root_ba` in `RULE1_ATOM_SIMP`, `.py` L2064, `.mjs` L3129) and `M28` in Python vs. Node.js (`MAX_MONOMIAL_EXP` in `_ep_mul` / `epMul`, `.py` L2245--2246, `.mjs` L3261).**
  For `M24`, Python subsequently indexes `atoms[res_aid]` (`.py` L2066), so deleting `M24` lets a certificate substitute another verified width-$w$ atom and accept a non-equivalent pair (`mk_M24_py_neq`); Node.js subsequently indexes `atoms[rootBitAtom]` (`.mjs` L3133), so deleting `M24` in Node.js only ignores a wrong declared `result_atom_id` on an equivalent pair. Conversely, for `M28`, Python stores exponent vectors as arbitrary-precision `int` tuples, so deleting `MAX_MONOMIAL_EXP` in `_ep_mul` only relaxes a resource cap on equivalent pairs, whereas Node.js adds exponent vectors in IEEE-754 `Number` (`x1[i] + x2[i]`), so deleting `MAX_MONOMIAL_EXP` in `epMul` permits precision loss above $2^{53} - 1$ on non-equivalent high-degree pairs (`6_01`--`6_03`).

### 8.3 Test-Input Scope of the Non-Equal vs. Equal-Only Split

`M11` (`SHL_CONST` transition check) and `M12` (`CARRY_DET` transition check) have 2-bit non-equivalent witnesses in the regression suite (`mk_M11_neq` and `mk_M12_neq`), so deleting either check allows a non-equivalent expression pair to pass. The `9` checks `M01`, `M02`, `M03`, `M05`, `M06`, `M16`, `M20`, `M21`, and `M22` are currently detected only via malformed certificates on equivalent pairs; neither a non-equivalent witness nor a soundness-independence argument is available for them, and this document makes no claim about whether deleting them could admit a non-equivalent pair. Being detected only on equivalent pairs therefore describes the current regression test inputs rather than an intrinsic property of a check.
