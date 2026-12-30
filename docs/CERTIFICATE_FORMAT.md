# MBA Equivalence Certificate Format and Verification Specification

This document is a complete, self-contained specification of the proof certificate formats for fixed-width Mixed Boolean-Arithmetic (MBA) equivalence over $(\mathbb{Z}/2^w\mathbb{Z})^t$. An engineer with no access to the prover source code can implement a compatible standalone certificate checker directly from this specification.

## Revision History

Changes in revision 2 relative to the initial specification, following adversarial review of the standalone certificate checkers:

- Added explicit resource limits (`MAX_WIDTH = 4096`, `MAX_STREAM_VARS = 25`, `MAX_INT_DIGITS = 4096`, `MAX_CONST_BITS = 16384`, `MAX_MONOMIAL_EXP = 2048`, and `MAX_DAG_NODE_ID = 1000000`, alongside existing `POLY_CAP = 200000`) with fixed error-category tags.
- Required every `SHL` node anywhere in an expression or certificate DAG to have a constant-subexpression right-hand side whose exact integer value satisfies $0 \le v \le 2^w - 1$ (`[SHIFT_RANGE]`), ensuring exact agreement between integer shift evaluation and $w$-bit modular evaluation.
- Stated explicitly that `**` exponents are exact integers in $[0, 1024]$ (not $w$-bit values) built only from `CONST`, `NEG`, `NOT`, `ADD`, `SUB`, `MUL`, and nested `**`.
- Required all certificate files, batch streams, and expression strings to be valid UTF-8 without a UTF-8 byte-order mark (`U+FEFF`), and restricted expression whitespace to space (`0x20`), horizontal tab (`0x09`), line feed (`0x0A`), and carriage return (`0x0D`).
- Required strict rejection of all JSON floating-point tokens (including `0.0`, `-0.0`, and `0e0`) at JSON parse time across all fields, including stateless `atom.nexts` tables.
- Required batch JSONL records that contain both `cert` and `cert_json` keys to be rejected (`[BATCH_AMBIGUOUS_CERT]`), and defined `"id": null` when a batch line fails UTF-8 or JSON parsing before `"id"` is read.
- Required single-certificate CLI option parsers to accept option values starting with `-` (such as `--obf "-x"`) identically whether passed as two arguments or with `=`.
- Specified explicit rules for duplicate JSON keys, `-0` integer tokens, extra unknown JSON keys, special property names, unused verified atoms and unreachable states, empty `atom_expansions`, and unused `symbolic_atoms`.
- Corrected the parenthetical sign explanation for $s_{\sigma-1} = M_\sigma$ in Section 6.1 and removed draft editorial notes.

Changes in revision 3, following a second adversarial review of the standalone certificate checkers:

- Required JavaScript / Node.js checkers to scan raw JSON text for number tokens before calling `JSON.parse`, because `JSON.parse` drops values under shadowed duplicate object keys prior to invoking the reviver callback (Section 2).
- Stated explicitly that `MAX_MONOMIAL_EXP` is checked before zero-coefficient skipping in polynomial multiplication, and that `POLY_CAP` is checked on the post-cancellation result after each polynomial addition or subtraction (`poly_add` and `ep_add`, Sections 6 and 7).
- Documented lexical permission of lone UTF-16 surrogate JSON escapes (`\uD800`–`\uDFFF`), corrupt batch byte-stream exit-code handling, and the public library/CLI entry-point boundary (Sections 2 and 10).

Changes in revision 4, consolidating the proof-tree and layered-submodule extensions into the unified standalone specification:

- Merged Family 4 (`N1_LAYERED_SUBMODULE`, `version = 1`, Section 8) and Family 5 (`EQUATIONAL_PROOF_TREE`, `version = 1`, Section 9) into this document while leaving the original three leaf certificate families (Sections 5–7) byte-for-byte unchanged.
- Added the twelve proof-tree and layered-submodule resource limits (`MAX_TREE_RAW_NODES` through `MAX_TRANS_TERMS`) to Section 2.3, and documented the restricted 11-operator language enforced by `N1_LAYERED_SUBMODULE` and `EQUATIONAL_PROOF_TREE` (Sections 1, 8, and 9).
- Unified the standalone verifiers `tools/verify_cert_standalone.py` and `tools/verify_cert_standalone.mjs` so `verify_cert_or_tree` (`verifyCertOrTree` in Node.js) and both CLI modes (`--obf --out --width --cert` and `--batch-jsonl`) verify all six `cert_type` values with mandatory explicit integer `width` (`--width` required in single-certificate CLI mode; `"width"` required on every batch JSONL record), while keeping `verify_certificate` (`verifyCertificate` in Node.js) scoped to the four Family 1–3 leaf certificate types (Section 10).
- Required explicit `cert.cert_type` checks at the entry of internal Family 4 and Family 5 verifiers, and prohibited `assert`-based validation checks in Python verifiers so `python -O` enforces identical checks.

---

## 1. Mathematical Proposition Certified

Given:
- two raw expression strings `obf` and `out`,
- a bit-width integer $w$ satisfying $1 \le w \le 4096$, and
- a JSON certificate object `cert`,

let $V = (v_0, v_1, \dots, v_{t-1})$ be the strictly increasing ASCII code-point sorted list of distinct variable identifiers occurring anywhere in `obf` or `out`.

A certificate is valid (`ok = true`) if and only if it is structurally well-formed according to this specification and establishes the universal bit-vector identity:

$$
\forall (x_0, \dots, x_{t-1}) \in (\mathbb{Z}/2^w\mathbb{Z})^t,\qquad
\llbracket \text{obf} \rrbracket_w(x_0, \dots, x_{t-1}) \equiv \llbracket \text{out} \rrbracket_w(x_0, \dots, x_{t-1}) \pmod{2^w},
$$

where $\llbracket \cdot \rrbracket_w$ denotes standard $w$-bit two's-complement (equivalently unsigned) modular evaluation on $[0, 2^w - 1]$:
- `CONST(c)`: $c \bmod 2^w$ (where $a \bmod M \in [0, M-1]$ for $M = 2^w$),
- `VAR(v_k)`: $x_k \in [0, 2^w - 1]$,
- `NEG(a)`: $(-a) \bmod 2^w$,
- `NOT(a)`: $(\sim a) \bmod 2^w = (2^w - 1 - (a \bmod 2^w)) = (-a - 1) \bmod 2^w$,
- `ADD(a, b)`, `SUB(a, b)`, `MUL(a, b)`: $(a + b) \bmod 2^w$, $(a - b) \bmod 2^w$, $(a \cdot b) \bmod 2^w$,
- `AND(a, b)`, `OR(a, b)`, `XOR(a, b)`: bitwise operations on $w$-bit unsigned integers in $[0, 2^w - 1]$,
- `SHL(a, r)`: the right-hand side `r` MUST be a pure-constant subexpression whose exact integer value $v \in \mathbb{Z}$ (evaluated per Section 3.3) satisfies $0 \le v \le 2^w - 1$; because $v \equiv \llbracket r \rrbracket_w \pmod{2^w}$ and both lie in $[0, 2^w - 1]$, $v = \llbracket r \rrbracket_w$, and the value of `SHL(a, r)` is $0$ if $v \ge w$, else $(a \cdot 2^v) \bmod 2^w$. Any `SHL` node whose right-hand side is non-constant or whose integer value $v$ falls outside $[0, 2^w - 1]$ is outside this format and MUST be rejected (`[SHIFT_RANGE]`).
- `a ** r`: syntactic exponentiation sugar where `r` MUST be a pure-constant subexpression built only from `CONST`, `NEG`, `NOT`, `ADD`, `SUB`, `MUL`, and nested `**` whose exact integer value $k \in \mathbb{Z}$ (not reduced modulo $2^w$) satisfies $0 \le k \le 1024$; its value is $1 \bmod 2^w$ if $k = 0$, else $a^k \bmod 2^w$.

Any input on which this specification, the reference modular evaluator, or standard fixed-width $\mathsf{QF\_BV}$ bit-vector semantics could disagree is excluded from the format and MUST be rejected by every conforming checker.

There are five certificate families comprising six `cert_type` values:
1. **Family 1 — Carry Automaton + Backward Potential (`A6_CARRY_AUTOMATON_POTENTIAL`, Section 5)**: Certifies in-fragment expressions (linear and nested bitwise-shift-arithmetic expressions without variable-by-variable products) by constructively verifying layered deterministic Mealy bit-automata via local bisimulation maps (`state_map`) and verifying a backward telescoping potential table $U[i][q] \in [0, 2^{w-i})$.
2. **Family 2 — Minterm-Polynomial Identity (Section 6)**:
   - `RULE1_SYNTACTIC_MINTERM_POLY`: Certifies outer polynomial combinations of pure-Boolean bitwise atoms (plus syntactically identical opaque bitwise subtrees) over $(\mathbb{Z}/2^w\mathbb{Z})[s_0, \dots, s_{2^t-2}, o_0, \dots]$.
   - `RULE1_ATOM_SIMP_MINTERM_POLY`: Extends `RULE1` by embedding Family-1 carry-automaton atoms, derivations, and sub-DAG node proofs to simplify inner bitwise subtrees before expanding the outer polynomial difference.
3. **Family 3 — Multivariate Falling-Factorial Valuation (`RULE2_FALLING_FACTORIAL`, Section 7)**: Certifies pure polynomial identities modulo $2^w$ via exact Stirling conversion from power monomials to the falling-factorial basis and checking the Hungerbühler–Specker 2-adic valuation bound $v_2(c_{\mathbf{d}}) + \sum_i v_2(d_i!) \ge w$ on every nonzero term.
4. **Family 4 — Layered Invariant Submodule (`N1_LAYERED_SUBMODULE`, `version = 1`, Section 8)**: Certifies outer polynomial combinations of bitwise subtrees ($t \le 8$) by verifying per-bit layered invariant $(\mathbb{Z}/2^w\mathbb{Z})$-submodules in reduced power-of-two echelon (Howell-echelon) form.
5. **Family 5 — Equational Proof Tree (`EQUATIONAL_PROOF_TREE`, `version = 1`, Section 9)**: Chains local sub-DAG rewrites, variable abstractions, and certified leaf lemmas (`A6_CARRY_AUTOMATON_POTENTIAL`, `RULE1_SYNTACTIC_MINTERM_POLY`, `RULE1_ATOM_SIMP_MINTERM_POLY`, `RULE2_FALLING_FACTORIAL`, or `N1_LAYERED_SUBMODULE`; nested `EQUATIONAL_PROOF_TREE` leaves are forbidden) over a canonical hash-consed expression DAG using six equational inference rules (`REFL`, `SYMM`, `TRANS`, `SUBST`, `CONG`, `LEAF`).

For `N1_LAYERED_SUBMODULE` and `EQUATIONAL_PROOF_TREE`, every expression (`obf`, `out`, all `nodes[*]` entries, all `LEAF` `lhs_expr` / `rhs_expr` strings, and all `simplified_subtrees[*].expr` strings) is further restricted to the **11-operator certificate language**: `VAR`, `CONST`, `NEG` (`-a`), `NOT` (`~a`), `ADD` (`+`), `SUB` (`-`), `MUL` (`*`), `AND` (`&`), `OR` (`|`), `XOR` (`^`), and constant-RHS `SHL` (`<<` with exact-$\mathbb{Z}$ shift in $[0, 2^w - 1]$), plus syntactic `a ** r` ($0 \le r \le 1024$) expanded at parse time into `CONST(1)` or balanced `MUL` trees; `LSHR` (`>>`), arithmetic right shift, rotations, `UDIV` (`//`), and `UREM` (`%`) are rejected (`[UNSUPPORTED_OP]`).

### Standalone Checker Architecture

Two standalone zero-dependency checkers implement this unified specification: `tools/verify_cert_standalone.py` (Python standard library only, zero `assert`-based validation checks so `python -O` enforces identical rules) and `tools/verify_cert_standalone.mjs` (Node.js built-in modules only). A certified equivalence verdict requires acceptance by both checkers, and both checkers MUST never terminate with an unhandled exception on any input.

---

## 2. Encoding, Strict JSON Types, Resource Limits, and Lenient Fields

1. **Strict UTF-8 without BOM**:
   - All certificate payloads (`.json`, `.json.gz`), batch streams (`.jsonl`, `.jsonl.gz`, `stdin`), and expression strings MUST be valid UTF-8 byte sequences and MUST NOT begin with a UTF-8 byte-order mark (`U+FEFF`, byte sequence `EF BB BF`). Invalid UTF-8 bytes or a leading `U+FEFF` MUST be rejected (`[UTF8_INVALID]`).
2. **Top-level object and strict JSON lexical rules**:
   - `cert` MUST be a JSON object (`{...}`), not an array, primitive, or `null`.
   - Non-standard JSON tokens (`NaN`, `Infinity`, `-Infinity`) MUST be rejected.
   - **No floating-point tokens anywhere in JSON**: Every JSON number token anywhere in a certificate or batch record MUST be an exact integer token matching `/^-?[0-9]+$/`. Any JSON number token containing a decimal point or exponent (`0.0`, `-0.0`, `0e0`, `1.5`, `4.0`, `1e2`) MUST be rejected at JSON parse time (`[JSON_FLOAT]`).
   - **Negative zero integer token (`-0`)**: Because `-0` matches `/^-?[0-9]+$/`, it is permitted and denotes the integer `0`.
   - **Strict integer check (`is_int`)**: Booleans (`true`, `false`), strings (`"0"`), `null`, arrays, objects, and non-integer numbers MUST be rejected wherever an integer is required.
3. **Resource limits and fixed error categories**:
   Every conforming checker MUST enforce the exact constants and error tags in the table below:

   | Constant | Value | Scope | Error Category Tag |
   |---|---:|---|---|
   | `MAX_WIDTH` | `4096` | Bit-width `width` (`1 <= width <= 4096`) | `[WIDTH_LIMIT]` |
   | `MAX_STREAM_VARS` | `25` | `atom.streams.length`, derivation union `U.length`, `potential.streams.length`, and Rule 1 `var_names.length` | `[STREAM_VARS]` |
   | `MAX_INT_DIGITS` | `4096` | ASCII digit count of every JSON integer token (excluding optional `-`), decimal expression literal (`[0-9]+`), and hexadecimal expression literal (`0[xX]` prefix excluded) | `[INT_DIGITS]` |
   | `MAX_CONST_BITS` | `16384` | Magnitude bound $|v| < 2^{16384}$ on every constant and intermediate value in exact-$\mathbb{Z}$ constant evaluation | `[CONST_OVERFLOW]` |
   | `MAX_MONOMIAL_EXP` | `2048` | Per-variable exponent $e_i \in [0, 2048]$ in Rule 2 (`ep_mul`, `monomial_poly`, `ff_terms`) and multiset monomial degree `mon.length <= 2048` in Rule 1 (`poly_mul`, `parse_poly_list`) | `[EXP_LIMIT]` |
   | `POLY_CAP` | `200000` | Maximum nonzero terms in any intermediate or final polynomial (`poly_mul`, `ep_mul`, `power_to_ff_exact`) | `[POLY_CAP]` |
   | `MAX_DAG_NODE_ID` | `1000000` | Integer range $0 \le \text{id} \le 1000000$ for `cert_dag.root`, `node.id`, and child references `lhs`, `rhs` | `[NODE_ID_RANGE]` |
   | `MAX_TREE_RAW_NODES` | `100000` | `cert.nodes.length` in `EQUATIONAL_PROOF_TREE` | `[TREE_RAW_NODES_LIMIT]` |
   | `MAX_TREE_INTERNED_NODES` | `200000` | Total distinct canonical interned DAG nodes in `TreeDag` (across `obf`, `out`, `nodes`, all `SUBST`/`CONG` instantiations, and all `LEAF` expressions) | `[TREE_INTERNED_NODES_LIMIT]` |
   | `MAX_STEP_NEW_NODES` | `50000` | Newly allocated canonical `TreeDag` nodes during a single `apply_subst_multi` call (one `SUBST` step, or one side of a `CONG` step) | `[STEP_NEW_NODES_LIMIT]` |
   | `MAX_TOTAL_NEW_NODES` | `150000` | Cumulative newly allocated canonical `TreeDag` nodes across all `SUBST` and `CONG` steps in `EQUATIONAL_PROOF_TREE` | `[TOTAL_NEW_NODES_LIMIT]` |
   | `MAX_PROOF_STEPS` | `20000` | `cert.steps.length` in `EQUATIONAL_PROOF_TREE` | `[PROOF_STEPS_LIMIT]` |
   | `MAX_LEAF_EXPR_CHARS` | `131072` | UTF-16 code-unit / character length of `step.lhs_expr` and `step.rhs_expr` in `LEAF` (`<= 131072`) | `[LEAF_EXPR_LEN_LIMIT]` |
   | `MAX_N1_VARS` | `8` | `var_names.length` ($t \le 8$) in `N1_LAYERED_SUBMODULE` | `[N1_VARS_LIMIT]` |
   | `MAX_N1_LAYERS` | `256` | `cert.layers.length <= 256` (in addition to `cert.layers.length <= width`) in `N1_LAYERED_SUBMODULE` | `[N1_LAYERS_LIMIT]` |
   | `MAX_LAYER_BASIS` | `4096` | `layers[i].basis.length <= 4096` in `N1_LAYERED_SUBMODULE` | `[N1_BASIS_LIMIT]` |
   | `MAX_LAYER_GENS` | `2048` | `layers[i].gens.length <= 2048` in `N1_LAYERED_SUBMODULE` | `[N1_GENS_LIMIT]` |
   | `MAX_COORD_LEN` | `64` | Multiset monomial degree in outer polynomial multiplication `_n1_poly_mul` (`len(m1) + len(m2) <= 64`) and `layers[i].basis[c].length <= 64` | `[N1_COORD_LEN_LIMIT]` |
   | `MAX_TRANS_TERMS` | `8192` | Maximum nonzero terms in intermediate factor product `nxt_tp` or generator transition accumulator `acc` during `N1_LAYERED_SUBMODULE` transition checks | `[N1_TRANS_TERMS_LIMIT]` |

4. **Arbitrary-precision integers (`BigInt` / Python `int`)**:
   - Bit-widths up to `4096`, 12-stream atom output masks up to $2^{4096} - 1$ ($\approx 1{,}234$ decimal digits), and Rule 2 Stirling numbers $S(e, k)$ up to $e = 2048$ exceed 64-bit and IEEE-754 double precision.
   - In JavaScript / Node.js (v20.12+ / v22+), relying on the `JSON.parse` reviver callback (`context.source`) alone is insufficient because `JSON.parse` discards shadowed values of duplicate object keys before invoking the reviver. Implementations MUST first scan the raw JSON text left-to-right (skipping string literals by advancing past each backslash and its immediately following character) and validate every number token outside strings: reject any token containing `.`, `e`, or `E` first (`[JSON_FLOAT]`), then count ASCII digits `'0'`–`'9'` (excluding a leading `-`) and reject counts exceeding `MAX_INT_DIGITS` (`[INT_DIGITS]`), before calling `JSON.parse` with a reviver that converts surviving integers via `BigInt(context.source)` (or exact safe integer when within `Number.isSafeInteger`).
   - In Python, `json.loads` MUST provide `parse_float` (raising `[JSON_FLOAT]`), `parse_constant` (rejecting `NaN`/`Infinity`), and `parse_int` (enforcing digit length `<= MAX_INT_DIGITS` with `[INT_DIGITS]` before calling `int(s, 10)`).
5. **Two's-complement modular reduction and string sorting**:
   - For $M = 2^m$ (`mask = (1 << m) - 1`), reducing any signed exact integer $x \in \mathbb{Z}$ modulo $2^m$ into $[0, 2^m - 1]$ is `x & mask`.
   - Strings (such as `var_names`) MUST be sorted by ASCII / UTF-16 code-unit order (`a < b`), never by locale-dependent collation.
6. **Explicit rules for duplicate keys, extra keys, and special property names**:
   - **Duplicate JSON object keys**: Permitted and resolved by standard last-occurrence-wins semantics (matching RFC 8259 implementations `json.loads` and `JSON.parse`), provided every value token in the raw JSON still satisfies the strict lexical rules above (`[UTF8_INVALID]`, `[JSON_FLOAT]`, `[INT_DIGITS]`).
   - **Extra unknown JSON object keys**: Permitted and ignored in certificate objects, sub-objects, and batch records (except that a batch record containing both `"cert"` and `"cert_json"` MUST be rejected; see Section 8).
   - **Special property names**: Strings such as `"__proto__"`, `"constructor"`, and `"toString"` are valid variable names and object keys; checkers MUST use prototype-safe lookups (`Object.hasOwn` or `Map` in JavaScript) so `Object.prototype` properties are never read or mutated.
   - **Lone UTF-16 surrogate escapes in JSON strings**: Standard RFC 8259 `\uD800`–`\uDFFF` escape sequences inside JSON string literals are lexically permitted. Because every semantically interpreted string field in a certificate (`cert_type`, `var_names`, `op`, `kind`, `lowering.kind`, `minterm_basis[*].formula`, and embedded `expr` strings) is matched against or parsed as strict ASCII, lone surrogate escapes cannot affect verification verdicts; in batch mode, `"id"` strings containing lone surrogate escapes are echoed back as escaped JSON ASCII (`\ud800`).

---

## 3. Standalone Expression Grammar, Parser, and Constant Evaluator

The checker MUST parse raw expression strings `obf` and `out` (as well as `expr` strings inside Rule 1 certificates) independently using the following lexer and iterative Pratt/shunting-yard parser, parameterized by the validated bit-width `width` ($1 \le \text{width} \le 4096$).

### 3.1 Lexer and Whitespace Rule

1. Verify `expr` contains no leading `U+FEFF`.
2. **ASCII-4 whitespace only**: Only the four ASCII characters space (`0x20`, `' '`), horizontal tab (`0x09`, `'\t'`), line feed (`0x0A`, `'\n'`), and carriage return (`0x0D`, `'\r'`) are whitespace. Other Unicode or ASCII control characters (such as `\x1c`–`\x1f`, `\u0085`, `\u00a0`, `\ufeff`) are NOT whitespace and MUST cause a parse error (`[PARSE_ERROR]`), both at the ends of `expr` and between tokens. Do not use language-default `.strip()`, `.trim()`, or `\s` without restricting to `[ \t\r\n]`.
3. Trim leading and trailing `[ \t\r\n]` from `expr`. If empty, fail (`Empty expression`).
4. Scan left-to-right from `pos = 0`, skipping `[ \t\r\n]*` before each token, matching the first rule below:
   - `HEX`: `0[xX][0-9a-fA-F]+` $\rightarrow$ require `(tok.length - 2) <= MAX_INT_DIGITS` (otherwise fail with `[INT_DIGITS]`), parse unsigned integer constant ($\ge 0$).
   - `DEC`: `[0-9]+` $\rightarrow$ require `tok.length <= MAX_INT_DIGITS` (otherwise fail with `[INT_DIGITS]`), parse unsigned decimal integer constant ($\ge 0$, leading zeros such as `010` are decimal `10`, not octal).
   - `IDENT`: `[A-Za-z_][A-Za-z0-9_]*` $\rightarrow$ variable identifier `tok` (add `tok` to `g.var_set`).
   - `OP2`: `\*\*|<<|>>|//` (matched before single-character operators).
   - `OP1`: `[+\-*&|^~()%]`.
   - Any other character $\rightarrow$ parse error.

### 3.2 Operator Precedence and Associativity

Maintain an operand stack `vals` (node IDs in a hash-consed `ParsedGraph`), an operator stack `ops`, and boolean `expect_operand` (initially `true`):

- When `expect_operand == true`:
  - `HEX`, `DEC` $\rightarrow$ check $|v| < 2^{\text{MAX\_CONST\_BITS}}$ (`[CONST_OVERFLOW]`), push `g.const(val)`, set `expect_operand = false`.
  - `IDENT` $\rightarrow$ push `g.var(tok)`, set `expect_operand = false`.
  - `"("` $\rightarrow$ push frame `("LP", "(", 0, false)`, keep `expect_operand = true`.
  - `tok` in `{"+", "-", "~"}` $\rightarrow$ push unary frame `("U", tok, 70, true)` (precedence `70`, right-associative), keep `expect_operand = true`.
  - Anything else $\rightarrow$ parse error.

- When `expect_operand == false`:
  - `")"` $\rightarrow$ pop and apply frames until top is `"LP"` (if stack empties without `"LP"`, parse error); pop `"LP"`; keep `expect_operand = false`.
  - Binary operator `tok` from the table below:

    | Token | Precedence | Right-Associative? | Graph Op Name |
    |---|---:|---|---|
    | `\|` | `10` | `false` (Left) | `OR` |
    | `^` | `20` | `false` (Left) | `XOR` |
    | `&` | `30` | `false` (Left) | `AND` |
    | `<<` | `40` | `false` (Left) | `SHL` |
    | `>>` | `40` | `false` (Left) | `LSHR` |
    | `+` | `50` | `false` (Left) | `ADD` |
    | `-` | `50` | `false` (Left) | `SUB` |
    | `*` | `60` | `false` (Left) | `MUL` |
    | `//` | `60` | `false` (Left) | `UDIV` |
    | `%` | `60` | `false` (Left) | `UREM` |
    | `**` | `80` | `true` (Right) | *(expanded to `MUL`/`CONST`; see Section 3.4)* |

    While `ops` is non-empty and top is not `"LP"` and `(top.prec > prec || (top.prec == prec && !right_assoc))`, pop and apply top. Then push `("B", tok, prec, right_assoc)` and set `expect_operand = true`.
  - Anything else $\rightarrow$ parse error.

- At end of input:
  - If `expect_operand == true`, parse error (`Expression truncated`).
  - While `ops` is non-empty: if top is `"LP"`, parse error (`Unmatched '('`); else pop and apply top.
  - Require `vals.length == 1`; set `g.root = vals[0]`.

### 3.3 Exact $\mathbb{Z}$ Constant Evaluator and Shift Validation

1. **Magnitude guard**: Every constant and intermediate integer $v \in \mathbb{Z}$ produced during constant evaluation MUST satisfy $|v| < 2^{\text{MAX\_CONST\_BITS}}$ ($2^{16384}$); if any operation produces $|v| \ge 2^{16384}$, constant evaluation MUST immediately fail with `[CONST_OVERFLOW]`.
2. **Single shift-count validation rule (`validate_shl_shift_z(v, width)`)**:
   - Given evaluated shift integer `v` (or `null` if non-constant) and bit-width `width`, require `v !== null` and $0 \le v \le 2^{\text{width}} - 1$.
   - If `v === null`, $v < 0$, or $v > 2^{\text{width}} - 1$, reject immediately with `[SHIFT_RANGE]`.
3. **Constant subexpression evaluator (`eval_const_graph_z(g, u, width)`)**:
   Evaluates pure-constant subtrees iteratively (using an explicit stack and memoization) over exact signed integers $\mathbb{Z}$:
   - `CONST(val)` $\rightarrow$ check $|val| < 2^{16384}$, return `val`.
   - `VAR` $\rightarrow$ `null`.
   - `NEG(a)` $\rightarrow$ `null` if `va == null`, else `-va` (checking magnitude).
   - `NOT(a)` $\rightarrow$ `null` if `va == null`, else `~va = -va - 1` (checking magnitude).
   - `ADD(a, b)`, `SUB(a, b)`, `MUL(a, b)`, `AND(a, b)`, `OR(a, b)`, `XOR(a, b)` $\rightarrow$ `null` if either child is `null`, else `va + vb`, `va - vb`, `va * vb`, `va & vb`, `va | vb`, `va ^ vb` over exact $\mathbb{Z}$ (checking $|res| < 2^{16384}$).
   - `SHL(a, b)` $\rightarrow$ first validate `vb` with `validate_shl_shift_z(vb, width)` (so any `SHL` with non-constant or out-of-range shift fails immediately with `[SHIFT_RANGE]`); if `va == null`, return `null`; if `va == 0`, return `0`; else if `vb >= MAX_CONST_BITS` or $|va| \cdot 2^{vb} \ge 2^{16384}$, fail with `[CONST_OVERFLOW]`; else return `va << vb`.
   - Any other operator (`LSHR`, `UDIV`, `UREM`, `ROTL`, `ROTR`) $\rightarrow$ `null`.
4. **Why exact-$\mathbb{Z}$ and $w$-bit shift readings agree**:
   By structural induction, for every constant subexpression $r$ whose internal `SHL` shift counts lie in $[0, 2^w - 1]$ and whose evaluation returns $v \in \mathbb{Z}$, every operator (`CONST`, `NEG`, `NOT`, `ADD`, `SUB`, `MUL`, `AND`, `OR`, `XOR`, and `SHL` since $a \cdot 2^b \equiv 0 \pmod{2^w}$ whenever $b \ge w$) preserves congruence modulo $2^w$, so $v \equiv \llbracket r \rrbracket_w \pmod{2^w}$. Because `validate_shl_shift_z` also enforces $0 \le v \le 2^w - 1$, and $0 \le \llbracket r \rrbracket_w \le 2^w - 1$, the two values are equal ($v = \llbracket r \rrbracket_w$).
5. **Exponent constant evaluator (`eval_pow_exp_z(g, r)`)**:
   In `a ** r`, the exponent `r` denotes an exact integer repetition count, NOT a $w$-bit value. Evaluate `r` over exact $\mathbb{Z}$ allowing ONLY `CONST`, `NEG`, `NOT`, `ADD`, `SUB`, and `MUL` nodes (note that nested `**` inside `r` has already been expanded to `MUL`/`CONST`, and any `SHL` inside `r` was already validated when `<<` was reduced), enforcing $|v| < 2^{16384}$ (`[CONST_OVERFLOW]`), and returning `null` if any other operator or `VAR` appears.

### 3.4 AST Construction and Normalization Rules (`apply_top`)

When popping a frame from `ops`:
- **Unary `("U", op)`** on operand `a = vals.pop()`:
  - `op == "+"`: push `a` unchanged.
  - `op == "-"`: if `g.nodes[a].op == "CONST"`, check $|-g.\text{nodes}[a].\text{val}| < 2^{16384}$ and push `g.const(-g.nodes[a].val)` (folding unary minus directly into a signed `CONST` node); otherwise push `g.unary("NEG", a)`.
  - `op == "~"`: push `g.unary("NOT", a)` (do not constant-fold `~`).
- **Binary `("B", op)`** on `r = vals.pop()`, `l = vals.pop()`:
  - If `op == "<<"`:
    1. Compute `sv = eval_const_graph_z(g, r, width)` and validate `validate_shl_shift_z(sv, width)` (`[SHIFT_RANGE]`).
    2. Push `g.binary("SHL", l, r)`.
    *(Validating at AST construction ensures every `SHL` token in the raw expression—even inside `x ** 0`, inside another shift, inside an exponent, or inside an opaque bitwise subtree—is checked before any subtree can be discarded or treated as opaque.)*
  - Else if `op == "**"`:
    1. Compute `ev = eval_pow_exp_z(g, r)`.
    2. If `ev === null || ev < 0 || ev > 1024`, fail (`Unsupported exponent`).
    3. If `ev == 0`, push `g.const(1)` (note: variables parsed in `l` remain in `g.var_set`).
    4. Else if `ev == 1`, push `l`.
    5. Else (`2 <= ev <= 1024`), expand via binary exponentiation in exact order:
       ```text
       acc = -1
       cur = l
       e = Number(ev)
       while e > 0:
           if (e & 1) == 1:
               acc = cur if acc == -1 else g.binary("MUL", acc, cur)
           e >>= 1
           if e > 0:
               cur = g.binary("MUL", cur, cur)
       push acc
       ```
  - Otherwise: push `g.binary(BIN_OP_NAME[op], l, r)`.

---

## 4. Certificate DAG Validation and Canonical AST Matching (`parse_cert_dag_and_match`)

Used by `A6_CARRY_AUTOMATON_POTENTIAL` (`dag1`, `dag2`) and `RULE1_ATOM_SIMP_MINTERM_POLY` (`simplified_subtrees[idx].subdag`).

Given `(cert_dag, var_names, expected_graph, width)`:
1. `cert_dag` MUST be a JSON object with integer `root` satisfying `0 <= root <= MAX_DAG_NODE_ID` (`[NODE_ID_RANGE]`) and non-empty array `nodes`.
2. Every element `nd` of `nodes` MUST be an object with a unique integer `id` satisfying `0 <= nd.id <= MAX_DAG_NODE_ID` (`[NODE_ID_RANGE]`) and a string `op`. (Node IDs need not be contiguous `0 .. nodes.length - 1` because reachable-only serialization after `**` expansion or sub-DAG extraction can leave gaps.) Build `node_map[id] = nd`. Require `root` $\in$ `node_map`.
3. Perform an iterative DFS starting from `root` to check operator arities/fields, acyclicity, and reachability:
   - `"VAR"`: `nd.lhs` is an integer with `0 <= nd.lhs < var_names.length`.
   - `"CONST"`: `nd.val` is an integer (`BigInt`, may be negative, zero, or positive) with $|nd.val| < 2^{\text{MAX\_CONST\_BITS}}$ (`[CONST_OVERFLOW]`).
   - Unary (`"NEG"`, `"NOT"`): `nd.lhs` is an integer in `[0, MAX_DAG_NODE_ID]` (`[NODE_ID_RANGE]`) present in `node_map`.
   - Binary (`"ADD"`, `"SUB"`, `"MUL"`, `"AND"`, `"OR"`, `"XOR"`, `"SHL"`, `"LSHR"`, `"ROTL"`, `"ROTR"`, `"UDIV"`, `"UREM"`): `nd.lhs` and `nd.rhs` are integers in `[0, MAX_DAG_NODE_ID]` (`[NODE_ID_RANGE]`) present in `node_map`.
   - Any other `op` $\rightarrow$ reject.
   - Reject if any directed cycle is reachable from `root`.
   - Record post-order topological list `topo` (children appear before parents, `topo[topo.length - 1] == root`).
   - **Orphan check**: Require `topo.length == node_map.size` (every node in `nodes` MUST be reachable from `root`).
4. **Shift check on all `SHL` nodes in `cert_dag`**:
   For every `u` in `topo` with `node_map[u].op == "SHL"`, evaluate `sv = eval_cert_dag_const_z(node_map, node_map[u].rhs, width)` (defined identically to Section 3.3 over `node_map`) and validate `validate_shl_shift_z(sv, width)` (`[SHIFT_RANGE]`).
5. **Canonical AST Structural Match**:
   Define a flat hash-consed `CanonicalAstInterner` assigning integer IDs to normalized AST shapes:
   - `intern_var(name)` $\rightarrow$ key `("VAR", name)`
   - `intern_const(val)` $\rightarrow$ key `("CONST", BigInt(val))` (exact signed $\mathbb{Z}$ value, not reduced modulo $2^w$)
   - `intern_unary(op, child_id)`: if `op == "NEG"` and `child_id` was created by `intern_const(v)`, return `intern_const(-v)`; otherwise key `(op, child_id)`.
   - `intern_binary(op, lhs_id, rhs_id)` $\rightarrow$ key `(op, lhs_id, rhs_id)`.

   Compute `cert_key[root]` over `topo` (mapping `"VAR"` node's `nd.lhs` to `var_names[nd.lhs]`) and `exp_key` for `expected_graph.root` in the same `interner`. Require `cert_key[root] == exp_key`.

---

## 5. Certificate Family 1: `A6_CARRY_AUTOMATON_POTENTIAL`

### 5.1 Top-Level Fields

```json
{
  "cert_type": "A6_CARRY_AUTOMATON_POTENTIAL",
  "width": 64,
  "var_names": ["x", "y"],
  "dag1": { "root": 0, "nodes": [...] },
  "dag2": { "root": 0, "nodes": [...] },
  "atoms": [...],
  "derivations": [...],
  "node_proofs_1": { "0": {...}, ... },
  "node_proofs_2": { "0": {...}, ... },
  "diff_weighted": { "K": 0, "terms": [[aid, coeff], ...] },
  "potential": {
    "K": 0,
    "terms": [[aid, coeff], ...],
    "streams": [...],
    "stateful_pos": [...],
    "layers": [[...], ...],
    "U": [[...], ...]
  }
}
```

### 5.2 Common Checks

1. `cert.cert_type === "A6_CARRY_AUTOMATON_POTENTIAL"`.
2. `cert.width` is an integer equal to `width`, with `1 <= width <= MAX_WIDTH` (`[WIDTH_LIMIT]`). Let `mask = (1n << BigInt(width)) - 1n`.
3. `cert.var_names` is an array of strings, strictly sorted in ASCII code-point order with no duplicates.
4. Parse `g1 = parse_standalone(obf, width)` and `g2 = parse_standalone(out, width)`. Require `var_names` equals `sorted(g1.var_set ∪ g2.var_set)`.
5. Validate `(nm1, topo1) = parse_cert_dag_and_match(cert.dag1, var_names, g1, width)` and `(nm2, topo2) = parse_cert_dag_and_match(cert.dag2, var_names, g2, width)`.

### 5.3 Atoms and Constructive Automaton Derivations (`verify_atoms_and_derivations`)

Given `(raw_atoms, raw_derivs, n_vars = var_names.length, max_w = width)`:

#### Step A: Validate `atoms`

`raw_atoms` MUST be an array. For each index `idx = 0 .. raw_atoms.length - 1`:
- `a = raw_atoms[idx]` is an object with integer `a.id === idx`.
- `aw = a.width` is an integer with `1 <= aw <= max_w`.
- `a.streams` is an array of strictly increasing integers in `[0, n_vars)`. Let `k = a.streams.length`; require `k <= MAX_STREAM_VARS` (`[STREAM_VARS]`). Let `S = 1 << k` and `max_om = (1n << BigInt(S)) - 1n`.
- `a.outs` is an array of length `aw`:
  - Each `a.outs[i]` (`0 <= i < aw`) is a non-empty array of integers `om` (`BigInt`) satisfying `0 <= om <= max_om`. (There is no fixed verifier cap on `a.outs[i].length`, and states unreachable from initial state `0` are permitted.)
  - Layer `0` MUST have `a.outs[0].length === 1`.
- `a.nexts` is an array of length `Math.max(0, aw - 1)`:
  - For each `0 <= i < aw - 1`, `a.nexts[i]` is an array of length `a.outs[i].length`.
  - For each state `0 <= q < a.outs[i].length`, `a.nexts[i][q]` is an array of length `S` of exact integers `tgt` (`is_int(tgt)` MUST hold on every element, including stateless layers) satisfying `0 <= tgt < a.outs[i + 1].length`.

Define helper properties on each validated atom `at`:
- `at.is_stateless`: `true` iff `at.outs[i].length === 1` for every `0 <= i < at.width`.
- `at.is_const`: `true` iff `at.streams.length === 0 && at.is_stateless`.
- `at.const_val` (`BigInt`): $\sum_{i=0}^{\text{at.width}-1} (\text{at.outs}[i][0] \ \& \ 1) \cdot 2^i$.
- Stream projection `proj_table(sub, sup)` (where `sup.length <= MAX_STREAM_VARS` and every element of `sub` is in `sup`):
  Let `pos[sb] = sup.indexOf(sub[sb])`. For each `sig` in `0 .. (1 << sup.length) - 1`:
  `proj[sig]` is the integer whose `sb`-th bit equals `((sig >> pos[sb]) & 1)`.

#### Step B: Validate `derivations`

`raw_derivs` MUST be an array. Maintain a set `verified_atom_ids` (initially empty).
For `did = 0 .. raw_derivs.length - 1`:
- `d = raw_derivs[did]` is an object with integer `d.deriv_id === did` and integer `aid = d.atom_id` in `[0, atoms.length)`. Let `out_a = atoms[aid]`.
- In `state_map` arrays below, repeating an identical tuple with the same target state `qo` is permitted; mapping the same source key to two distinct target states `qo != qo'` MUST be rejected.
- Dispatch on `d.kind`:

1. **`"VAR"`**:
   - `d.stream` is an integer in `[0, n_vars)`, `d.width` is an integer equal to `out_a.width`. Let `dw = out_a.width`.
   - `out_a.streams` equals `[d.stream]`.
   - For every `0 <= i < dw`: `out_a.outs[i]` equals `[2n]`, and if `i < dw - 1`, `out_a.nexts[i]` equals `[[0, 0]]`.

2. **`"CONST"`**:
   - `d.val` is an integer (`BigInt`), `d.width` is an integer equal to `out_a.width`. Let `dw = out_a.width`, `dmask = (1n << BigInt(dw)) - 1n`.
   - Require `0n <= d.val <= dmask` and `out_a.streams` equals `[]`.
   - For every `0 <= i < dw`: `out_a.outs[i]` equals `[(d.val >> BigInt(i)) & 1n]`, and if `i < dw - 1`, `out_a.nexts[i]` equals `[[0]]`.

3. **`"NOT"`**:
   - `d.src` is an integer already in `verified_atom_ids`, `d.width` is an integer. Let `sa = atoms[d.src]`.
   - Require `d.width === sa.width`, `out_a.width === sa.width`, and `out_a.streams` equals `sa.streams`.
   - Let `S = 1 << sa.streams.length`, `all_ones = (1n << BigInt(S)) - 1n`.
   - For every `0 <= i < sa.width`:
     - `out_a.outs[i].length === sa.outs[i].length`.
     - For every `q`: `out_a.outs[i][q] === (sa.outs[i][q] ^ all_ones)`.
     - If `i < sa.width - 1`: `out_a.nexts[i]` equals `sa.nexts[i]` entry-for-entry.

4. **`"BITWISE"`**:
   - `d.op` $\in$ `{"AND", "OR", "XOR"}`; `d.lhs` and `d.rhs` are integers already in `verified_atom_ids`; `d.width` is an integer equal to `out_a.width`, `atoms[d.lhs].width`, and `atoms[d.rhs].width`. Let `dw = out_a.width`, `a1 = atoms[d.lhs]`, `a2 = atoms[d.rhs]`.
   - `d.state_map` is an array of length `dw`. For each layer `0 <= i < dw`, `d.state_map[i]` is a non-empty array of triples `[q1, q2, qo]` of integers with `0 <= q1 < a1.outs[i].length`, `0 <= q2 < a2.outs[i].length`, `0 <= qo < out_a.outs[i].length`. Build partial function `R[i]: (q1, q2) -> qo`, rejecting if the same `(q1, q2)` maps to two different `qo` values.
   - Require `R[0]` maps `(0, 0) -> 0`.
   - Let `U = sorted_unique(a1.streams ∪ a2.streams ∪ out_a.streams)`; require `U.length <= MAX_STREAM_VARS` (`[STREAM_VARS]`). Let `S = 1 << U.length`, `p1 = proj_table(a1.streams, U)`, `p2 = proj_table(a2.streams, U)`, `po = proj_table(out_a.streams, U)`.
   - For every `0 <= i < dw`, every `((q1, q2), qo)` in `R[i]`, and every `sig` in `0 .. S - 1`:
     - Let `s1 = p1[sig]`, `s2 = p2[sig]`, `so = po[sig]`.
     - Let `b1 = Number((a1.outs[i][q1] >> BigInt(s1)) & 1n)`, `b2 = Number((a2.outs[i][q2] >> BigInt(s2)) & 1n)`, `bo = Number((out_a.outs[i][qo] >> BigInt(so)) & 1n)`.
     - Require `bo === (b1 & b2)` / `(b1 | b2)` / `(b1 ^ b2)` according to `d.op`.
     - If `i < dw - 1`: let `nq1 = a1.nexts[i][q1][s1]`, `nq2 = a2.nexts[i][q2][s2]`, `nqo = out_a.nexts[i][qo][so]`. Require `(nq1, nq2)` exists in `R[i + 1]` and `R[i + 1][(nq1, nq2)] === nqo`.

5. **`"TRUNC"`**:
   - `d.src` is an integer already in `verified_atom_ids`. Let `sa = atoms[d.src]`.
   - `d.width` (`dw`) is an integer equal to `out_a.width` with `1 <= dw <= sa.width`.
   - `d.state_map` is an array of length `dw`; each layer `i` is a non-empty array of integer pairs `[qs, qo]` with `0 <= qs < sa.outs[i].length` and `0 <= qo < out_a.outs[i].length`, forming a functional map `R_tr[i]: qs -> qo` (no conflicting `qo` for the same `qs`).
   - Require `R_tr[0][0] === 0`.
   - Let `U = sorted_unique(sa.streams ∪ out_a.streams)`; require `U.length <= MAX_STREAM_VARS` (`[STREAM_VARS]`). Let `S = 1 << U.length`, `ps = proj_table(sa.streams, U)`, `po = proj_table(out_a.streams, U)`.
   - For every `0 <= i < dw`, `(qs, qo)` in `R_tr[i]`, and `sig` in `0 .. S - 1`:
     - Require `((sa.outs[i][qs] >> BigInt(ps[sig])) & 1n) === ((out_a.outs[i][qo] >> BigInt(po[sig])) & 1n)`.
     - If `i < dw - 1`: require `R_tr[i + 1]` maps `sa.nexts[i][qs][ps[sig]]` to `out_a.nexts[i][qo][po[sig]]`.

6. **`"SHL_CONST"`**:
   - `d.src` is an integer already in `verified_atom_ids`. Let `sa = atoms[d.src]`.
   - `d.shift` and `d.width` (`dw`) are integers with `dw === out_a.width`, `0 < shift < dw`, and `sa.width >= dw - shift`. Let `eff_w = dw - shift`.
   - `d.state_map` is an array of length `dw`; each layer `i` is a non-empty array of integer triples `[qb, buf, qo]`:
     - If `i < eff_w`: require `0 <= qb < sa.outs[i].length`.
     - If `i >= eff_w`: require `qb === -1`.
     - Require `buf >= 0` (`BigInt` $\ge 0$; unreachable entries may carry arbitrary non-negative `buf` subject to `MAX_INT_DIGITS`) and `0 <= qo < out_a.outs[i].length`.
     - Build functional map `R_sh[i]: (qb, buf) -> qo` (reject conflicting entries).
   - Require `R_sh[0]` maps `(0, 0n) -> 0`.
   - Let `U = sorted_unique(sa.streams ∪ out_a.streams)`; require `U.length <= MAX_STREAM_VARS` (`[STREAM_VARS]`). Let `S = 1 << U.length`, `ps = proj_table(sa.streams, U)`, `po = proj_table(out_a.streams, U)`.
   - For each `0 <= i < dw`:
     - Let `pushed = Math.min(i, eff_w)` and `rem_after_pop = pushed - Math.max(0, i + 1 - shift)`.
     - For each `((qb, buf), qo)` in `R_sh[i]`:
       - If `i < shift`: `exp_bit = 0n`, `popped = buf`.
       - Else (`i >= shift`): `exp_bit = buf & 1n`, `popped = buf >> 1n`.
       - For each `sig` in `0 .. S - 1`:
         - Require `((out_a.outs[i][qo] >> BigInt(po[sig])) & 1n) === exp_bit`.
         - If `i < dw - 1`:
           - If `i < eff_w`:
             - `bit_in = (sa.outs[i][qb] >> BigInt(ps[sig])) & 1n`
             - `nbuf = popped | (bit_in << BigInt(rem_after_pop))`
             - `nqb = (i < eff_w - 1) ? sa.nexts[i][qb][ps[sig]] : -1`
           - Else:
             - `nbuf = popped`, `nqb = -1`
           - Require `R_sh[i + 1]` maps `(nqb, nbuf)` to `out_a.nexts[i][qo][po[sig]]`.

7. **`"CARRY_DET"`**:
   - `d.width` (`dw`) is an integer equal to `out_a.width`. Let `dmask = (1n << BigInt(dw)) - 1n`.
   - `d.K` is an integer (`BigInt`) in `[0, dmask]`.
   - `d.terms` is a non-empty array of pairs `[taid, tc]` of integers with `taid` already in `verified_atom_ids`, `atoms[taid].width === dw`, and `0n <= tc <= dmask`. Let `in_atoms[j] = atoms[taid]`, `in_coeffs[j] = tc`.
   - `d.stateful_pos` is an array of integers equal to `[j for j in 0..in_atoms.length-1 if !in_atoms[j].is_stateless]`. Let `sl_pos = [j for j in 0..in_atoms.length-1 if in_atoms[j].is_stateless]`.
   - `d.state_map` is an array of length `dw`. At layer `0 <= i < dw`, let `c_limit = 1n << BigInt(dw - i)`. `d.state_map[i]` is a non-empty array of `[qt_raw, carry, qo]`:
     - `qt_raw` is an array of integers of length `stateful_pos.length`, with `0 <= qt_raw[pos_k] < in_atoms[stateful_pos[pos_k]].outs[i].length`.
     - `carry` is an integer (`BigInt`) with `0n <= carry < c_limit`.
     - `qo` is an integer with `0 <= qo < out_a.outs[i].length`.
     - Build functional map `R_cd[i]: (qt_tuple, carry) -> qo` (reject conflicts).
   - Require `R_cd[0]` maps `((0, ..., 0), 0n) -> 0`.
   - Let `U = sorted_unique(out_a.streams ∪ ⋃_j in_atoms[j].streams)`; require `U.length <= MAX_STREAM_VARS` (`[STREAM_VARS]`). Let `S = 1 << U.length`, `p_in[j] = proj_table(in_atoms[j].streams, U)`, `p_out = proj_table(out_a.streams, U)`.
   - For each `0 <= i < dw`:
     - `mod_i_mask = (1n << BigInt(dw - i)) - 1n`
     - `next_c_mask = (i < dw - 1) ? ((1n << BigInt(dw - i - 1)) - 1n) : 0n`
     - `ki = (d.K >> BigInt(i)) & 1n`
     - Precompute `base_sum[sig] = ki + ∑_{j ∈ sl_pos : ((in_atoms[j].outs[i][0] >> p_in[j][sig]) & 1) == 1} (in_coeffs[j] & mod_i_mask)` as an exact `BigInt` sum.
     - For each `((q_tup, carry), qo)` in `R_cd[i]` and each `sig` in `0 .. S - 1`:
       - `tot = carry + base_sum[sig] + ∑_{pos_k=0..stateful_pos.length-1 : bit(in_atoms[j], i, q_tup[pos_k], p_in[j][sig]) == 1} (in_coeffs[j] & mod_i_mask)` (where `j = stateful_pos[pos_k]`, exact `BigInt` sum).
       - Require `(tot & 1n) === ((out_a.outs[i][qo] >> BigInt(p_out[sig])) & 1n)`.
       - If `i < dw - 1`:
         - `c_next = (tot >> 1n) & next_c_mask`
         - `nq_tup = tuple(in_atoms[j].nexts[i][q_tup[pos_k]][p_in[j][sig]] for pos_k, j in enumerate(stateful_pos))`
         - Require `R_cd[i + 1]` maps `(nq_tup, c_next)` to `out_a.nexts[i][qo][p_out[sig]]`.

- Any other `d.kind` $\rightarrow$ reject.
- After step `did` succeeds, add `aid` to `verified_atom_ids`. Multiple derivations targeting the same `atom_id` are permitted (each independently proves that `atoms[aid]` realizes its target function), and verified atoms need not be referenced later in `node_proofs` or `diff_weighted`.
- **Orphan atom check**: After processing all `raw_derivs`, require `verified_atom_ids.size === atoms.length`.

### 5.4 Weighted Forms and DAG Node Proofs (`verify_dag_node_proofs`)

A **WeightedForm** at width $w$ (`mask = 2^w - 1`) represents $K + \sum_{a} c_a \cdot \text{atom}_a \pmod{2^w}$:
- JSON format: `{"K": int, "terms": [[aid, coeff], ...]}` where `0 <= K <= mask`, `0 <= aid < atoms.length` in strictly increasing `aid` order, and `1 <= coeff <= mask` (zero coefficients are omitted).
- Arithmetic operations modulo $2^w$:
  - `w_add(w1, w2, mask, sign = +1 or -1)`: `K = (w1.K + sign * w2.K) & mask`, add `sign * coeff` per `aid` `& mask`, dropping any `aid` whose new coefficient is `0`.
  - `w_scale(w1, fac, mask)`: `f = fac & mask`; if `f == 0`, return `(0, {})`; else `K = (w1.K * f) & mask` and scale each coefficient `(c * f) & mask`, dropping zeros.

#### Bit-Lowering Proof (`verify_lowering_proof(low, child_w, child_bit_atom, w, atoms, derivs)`)

Verifies that `child_w = (K, terms)` lowers to single width-`w` bit-atom `aid = low.atom_id`:
- `low` is an object; `aid = low.atom_id` is an integer in `[0, atoms.length)` with `atoms[aid].width === w`.
- Dispatch on `low.lowering`:
  1. `"CACHE"`: require `child_bit_atom !== null && aid === child_bit_atom`.
  2. `"CONST"`: require `terms` is empty, `did = low.deriv_id` is a valid index in `derivs`, and `derivs[did]` has `kind === "CONST"`, `atom_id === aid`, `width === w`, `val === K`.
  3. `"IDENTITY"`: require `K === 0n`, `terms` has size `1`, and `terms[aid] === 1n`.
  4. `"NOT"`: require `K === mask`, `terms` has size `1` with single entry `(src_aid, mask)`, and `d = derivs[low.deriv_id]` has `kind === "NOT"`, `src === src_aid`, `atom_id === aid`.
  5. `"CARRY_DET"`: require `d = derivs[low.deriv_id]` has `kind === "CARRY_DET"`, `width === w`, `K === K`, `terms` equal to `sorted_entries(terms)` (`[[a, c], ...]`), and `atom_id === aid`.
  6. `"FACTOR2_ZERO"`, `"FACTOR2_SHL"`, `"FACTOR2_SHL_ADDK"`:
     - `shift = low.shift` is an integer with `0 < shift < w`. If `kind === "FACTOR2_SHL"`, require `K === 0n`.
     - `low.trunc_derivs` is an array of valid derivation IDs of length `Object.keys(terms).length`. Let `eff_w = w - shift`, `eff_mask = (1n << BigInt(eff_w)) - 1n`.
     - Each `td = derivs[tdid]` MUST have `kind === "TRUNC"` and `width === eff_w`; record `trunc_by_src[td.src] = td.atom_id`.
     - Build `exp_inner_terms`: for each `(src_aid, c)` in `terms`:
       - Require `(c & ((1n << BigInt(shift)) - 1n)) === 0n` and `src_aid` in `trunc_by_src`.
       - Let `t_aid = trunc_by_src[src_aid]`, `c_red = (c >> BigInt(shift)) & eff_mask`. Accumulate `(exp_inner_terms[t_aid] + c_red) & eff_mask`, dropping `0` if two truncated atoms collide and cancel.
     - If `kind === "FACTOR2_ZERO"`:
       - Require `exp_inner_terms` is empty.
       - Require `cd = derivs[low.const_deriv]` has `kind === "CONST"`, `width === w`, `val === K`, `atom_id === aid`. Return `aid`.
     - Otherwise (`"FACTOR2_SHL"` or `"FACTOR2_SHL_ADDK"`):
       - Require `ind = derivs[low.inner_deriv]` has `kind === "CARRY_DET"`, `width === eff_w`, `K === 0n`, `terms` equal to `sorted_entries(exp_inner_terms)`.
       - Require `shd = derivs[low.shl_deriv]` has `kind === "SHL_CONST"`, `src === ind.atom_id`, `shift === shift`, `width === w`.
       - If `kind === "FACTOR2_SHL"`: require `shd.atom_id === aid` and return `aid`.
       - If `kind === "FACTOR2_SHL_ADDK"`: require `ad = derivs[low.addk_deriv]` has `kind === "CARRY_DET"`, `width === w`, `K === K`, `terms` equal to `[[shd.atom_id, 1n]]`, and `atom_id === aid`. Return `aid`.

#### Per-Node DAG Check (`verify_dag_node_proofs(node_map, topo, node_proofs, w, atoms, derivs)`)

1. `node_proofs` MUST be an object with `Object.keys(node_proofs).length === topo.length`.
2. Maintain `w_map[u]` and optional `bit_map[u]`. Iterate `u` in `topo`:
   - `np_u = node_proofs[String(u)]` MUST be an object (looked up via own-property check); parse `wu = parse_weighted(np_u.weighted, atoms.length, mask)`.
   - Dispatch on `nd = node_map[u]`, `op = nd.op`:
     - `"VAR"`: require valid `ba = np_u.bit_atom` and `d = derivs[np_u.deriv_id]` with `d.kind === "VAR"`, `d.stream === nd.lhs`, `d.width === w`, `d.atom_id === ba`, and `wu == (0, {ba: 1})`. Set `bit_map[u] = ba`.
     - `"CONST"`: let `c = nd.val & mask`. Require valid `ba = np_u.bit_atom` and `d = derivs[np_u.deriv_id]` with `d.kind === "CONST"`, `d.val === c`, `d.width === w`, `d.atom_id === ba`, and `wu == (c, {})`. Set `bit_map[u] = ba`.
     - `"NEG"`: require `wu == w_scale(w_map[nd.lhs], -1n, mask)`.
     - `"NOT"`: require `wu == w_add(w_scale(w_map[nd.lhs], -1n, mask), (mask, {}), mask, +1)`. Additionally, if `"bit_atom"` is an own key in `np_u`: require `nd.lhs` is in `bit_map`, `ba = np_u.bit_atom`, and `d = derivs[np_u.deriv_id]` has `d.kind === "NOT"`, `d.src === bit_map[nd.lhs]`, `d.atom_id === ba`; set `bit_map[u] = ba`.
     - `"ADD"`: require `wu == w_add(w_map[nd.lhs], w_map[nd.rhs], mask, +1)`.
     - `"SUB"`: require `wu == w_add(w_map[nd.lhs], w_map[nd.rhs], mask, -1)`.
     - `"MUL"`: let `wl = w_map[nd.lhs]`, `wr = w_map[nd.rhs]`. If `wl.terms` is empty, `exp = w_scale(wr, wl.K, mask)`; else if `wr.terms` is empty, `exp = w_scale(wl, wr.K, mask)`; else reject (`MUL` of two non-constants). Require `wu == exp`.
     - `"SHL"`: let `wl = w_map[nd.lhs]`, `wr = w_map[nd.rhs]`. Require `wr.terms` is empty; compute `sv_z = eval_cert_dag_const_z(node_map, nd.rhs, w)` and validate `validate_shl_shift_z(sv_z, w)` (`[SHIFT_RANGE]`, enforcing $0 \le sv\_z \le 2^w - 1$). Require integer `np_u.shift_z === sv_z`. Set `exp = (sv_z >= BigInt(w)) ? (0, {}) : w_scale(wl, 1n << sv_z, mask)` and require `wu == exp`.
     - `"AND"`, `"OR"`, `"XOR"`:
       - Verify `lhs_aid = verify_lowering_proof(np_u.lhs_bit, w_map[nd.lhs], bit_map[nd.lhs] ?? null, w, atoms, derivs)` and `rhs_aid = verify_lowering_proof(np_u.rhs_bit, w_map[nd.rhs], bit_map[nd.rhs] ?? null, w, atoms, derivs)`.
       - Require valid `ba = np_u.bit_atom` and `d = derivs[np_u.deriv_id]` with `d.kind === "BITWISE"`, `d.op === op`, `d.lhs === lhs_aid`, `d.rhs === rhs_aid`, `d.atom_id === ba`.
       - Let `at = atoms[ba]`. `exp = at.is_const ? (at.const_val & mask, {}) : (0, {ba: 1})`. Require `wu == exp`. Set `bit_map[u] = ba`.
     - Any other `op` $\rightarrow$ reject.
   - Store `w_map[u] = wu`.
3. Return `(w_map[root], bit_map[root] ?? null)` where `root = topo[topo.length - 1]`.

### 5.5 Root Difference and Backward Potential Verification

1. Run `verify_dag_node_proofs` on `dag1`/`node_proofs_1` $\rightarrow$ `w1`, and `dag2`/`node_proofs_2` $\rightarrow$ `w2`.
2. Parse `diff_w = parse_weighted(cert.diff_weighted, atoms.length, mask)` and require `diff_w == w_add(w1, w2, mask, -1)`.
3. Validate `pot = cert.potential` (object):
   - Integer `pot.K === diff_w.K`.
   - `pot.terms` equals `sorted_entries(diff_w.terms)` (`[[aid, coeff], ...]`).
   - Let `term_atoms = [atoms[a] for [a, _] in exp_terms]`, `term_coeffs = [c for [_, c] in exp_terms]`.
   - `pot.streams` is an array of integers equal to `sorted_unique(⋃ at.streams for at in term_atoms)`; require `pot.streams.length <= MAX_STREAM_VARS` (`[STREAM_VARS]`).
   - `pot.stateful_pos` is an array of integers equal to `[j for j in 0..term_atoms.length-1 if !term_atoms[j].is_stateless]`. Let `sl_pos = [j for j in 0..term_atoms.length-1 if term_atoms[j].is_stateless]`.
   - `pot.layers` and `pot.U` are arrays of length `width`.
   - For each layer `0 <= i < width`:
     - `lr = pot.layers[i]` and `ur = pot.U[i]` are non-empty arrays of the same length. Let `mod_limit = 1n << BigInt(width - i)`.
     - For `q_idx = 0 .. lr.length - 1`:
       - `qt = lr[q_idx]` is an array of length `exp_sf.length` of integers with `0 <= qt[pos_k] < term_atoms[exp_sf[pos_k]].outs[i].length`.
       - Reject duplicate `qt` tuples within layer `i`; map `layer_maps[i][qt] = q_idx`.
       - `uv = ur[q_idx]` is an integer (`BigInt`) with `0n <= uv < mod_limit`.
   - Require `layer_maps[0]` maps the all-zeros tuple `(0, ..., 0)` (of length `exp_sf.length`) to index `0`.
   - Let `S = 1 << exp_streams.length`, `p_term[j] = proj_table(term_atoms[j].streams, exp_streams)`.
   - For each layer `0 <= i < width`:
     - `mod_mask = (1n << BigInt(width - i)) - 1n`.
     - Precompute `g_sl[sig] = (∑_{j ∈ sl_pos : bit(term_atoms[j], i, 0, p_term[j][sig]) == 1} term_coeffs[j]) & mod_mask`.
     - For each `q_idx` with state tuple `qt` and `u_cur = U[i][q_idx]`, and each `sig` in `0 .. S - 1`:
       - `g_val = (g_sl[sig] + ∑_{pos_k : bit(term_atoms[j], i, qt[pos_k], p_term[j][sig]) == 1} term_coeffs[j]) & mod_mask` (where `j = exp_sf[pos_k]`).
       - If `i < width - 1`:
         - `nq_tup = tuple(term_atoms[j].nexts[i][qt[pos_k]][p_term[j][sig]] for pos_k, j in enumerate(exp_sf))`.
         - Require `nq_tup` exists in `layer_maps[i + 1]` (`potential state closure broken` if missing); let `u_next = U[i + 1][layer_maps[i + 1][nq_tup]]`.
       - Else (`i === width - 1`): `u_next = 0n`.
       - `rhs_val = (g_val + (u_next << 1n)) & mod_mask`.
       - Require `u_cur === rhs_val` (otherwise reject with `"potential recurrence failed"`).
4. **Final Telescope Check**: Require `((diff_w.K + U[0][0]) & mask) === 0n`.

---

## 6. Certificate Family 2: `RULE1_SYNTACTIC_MINTERM_POLY` and `RULE1_ATOM_SIMP_MINTERM_POLY`

### 6.1 Polynomial Representation and Shared Helper Definitions

Require `1 <= width <= MAX_WIDTH` (`[WIDTH_LIMIT]`) and `t = var_names.length <= MAX_STREAM_VARS` (`[STREAM_VARS]`). Let `S = 1 << t`, `mask = (1n << BigInt(width)) - 1n`.

- **Polynomial (`Poly`) over $(\mathbb{Z}/2^w\mathbb{Z})[s_0, s_1, \dots]$**:
  - Maps a multiset monomial (a non-decreasing sorted tuple/array of non-negative integer symbol IDs `[id_1, id_2, ...]` with length `<= MAX_MONOMIAL_EXP`, where `[]` is the constant `1` monomial and duplicate symbol IDs are preserved with multiplicity, e.g. `[2] * [2] = [2, 2]`, without Boolean idempotence) to a nonzero coefficient `c` in `[1, mask]`.
  - JSON representation (`poly` list): `[[monomial_int_array, coeff_int], ...]`, where every `monomial_int_array` has `length <= MAX_MONOMIAL_EXP` (`[EXP_LIMIT]`), is sorted non-decreasing (`m[k] <= m[k+1]`), has no duplicate monomial keys in the list, and has `1 <= coeff <= mask`.
  - `poly_add(p1, p2, mask, sign)`: add `p1 + sign * p2` modulo $2^w$, cancelling zero coefficients; after the addition completes and zero terms are removed, if the resulting number of nonzero terms exceeds `POLY_CAP` (`200000`), reject with `[POLY_CAP]` (never check mid-loop before cancellation, which would depend on map iteration order).
  - `poly_mul(p1, p2, mask)`: standard polynomial multiplication `mon = sorted(m1.concat(m2))`; check `m1.length + m2.length > MAX_MONOMIAL_EXP` BEFORE skipping zero-product coefficients `(c1 * c2) & mask == 0`, rejecting immediately with `[EXP_LIMIT]`; reduce coefficients `& mask`, remove zeros, and if at any intermediate step the number of nonzero terms in the product exceeds `POLY_CAP` (`200000`), reject with `[POLY_CAP]`.

- **Minterm Basis (`minterm_basis`)**:
  - For integer `sig` in `1 .. S - 1`, define canonical formula string `minterm_formula(sig, var_names)`:
    - Let `parts[i] = var_names[i]` if `((sig >> i) & 1) == 1` else `"(~" + var_names[i] + ")"` for `0 <= i < t`.
    - If `parts.length === 0`: `"(-1)"`.
    - If `parts.length === 1`: `parts[0]` (no outer parentheses when `t == 1`, e.g. `"x"` or `"(~x)"`).
    - If `parts.length >= 2`: `"(" + parts.join(" & ") + ")"`.
  - `cert.minterm_basis` MUST be an array of objects `{"sym_id": int, "sig": int, "formula": str}` with strictly increasing `sig` in `[1, S - 1]`, `sym_id === sig - 1`, and `formula === minterm_formula(sig, var_names)`. Record `declared_sigs = set of sig`.

- **Pure-Boolean Truth Table (`pure_bool_tts(g, var_to_idx, width, t)`)**:
  For every reachable node `u` in `ParsedGraph` `g`:
  - `"VAR"`: tuple of length `S` with entry `sig` equal to `(sig >> var_to_idx[var_name]) & 1`.
  - `"CONST"`: let `v = val & mask`. If `v === 0n` $\rightarrow$ all `0`s of length `S`; else if `v === mask` $\rightarrow$ all `1`s of length `S`; else `null`.
  - `"NOT"`: `null` if child is `null`, else bitwise `1 - x`.
  - `"AND"`, `"OR"`, `"XOR"`: `null` if either child is `null`, else elementwise `&`, `|`, `^`.
  - Any other op (`"NEG"`, `"ADD"`, `"SUB"`, `"MUL"`, `"SHL"`, etc.) $\rightarrow$ `null`.

- **Truth-Table to Minterm Polynomial (`tt_to_minterm_poly(tt, mask)`)**:
  Given 0/1 truth table `tt` of length `S`:
  - Let `b0 = tt[0]`. Initialize empty `p` and empty `used_sigs`.
  - If `b0 === 1`: set constant term `p[[]] = mask` (`(-1n) & mask`).
  - For `sig = 1 .. S - 1`: `c = BigInt(tt[sig] - b0) & mask`; if `c !== 0n`, set `p[[sig - 1]] = c` and add `sig` to `used_sigs`.
  - Mathematical derivation: let $M_\sigma(\mathbf{x})$ denote the $w$-bit minterm expression `minterm_formula(sig, var_names)`. At each bit position $i \in \{0, \dots, w-1\}$, exactly one $\sigma \in \{0, \dots, 2^t - 1\}$ matches the input bit-signature at bit $i$, so the masks $M_\sigma(\mathbf{x})$ have pairwise disjoint 1-bits and sum in $\mathbb{Z}/2^w\mathbb{Z}$ to all-ones: $\sum_{\sigma=0}^{2^t-1} M_\sigma(\mathbf{x}) = 2^w - 1 \equiv -1 \pmod{2^w}$. Any pure-Boolean expression $E(\mathbf{x})$ with truth table $b_\sigma \in \{0,1\}$ satisfies $E(\mathbf{x}) \equiv \sum_{\sigma=0}^{2^t-1} b_\sigma M_\sigma(\mathbf{x}) \pmod{2^w}$. Substituting $M_0(\mathbf{x}) \equiv -1 - \sum_{\sigma=1}^{2^t-1} M_\sigma(\mathbf{x}) \pmod{2^w}$ yields $E(\mathbf{x}) \equiv (-b_0) + \sum_{\sigma=1}^{2^t-1} (b_\sigma - b_0)\, s_{\sigma-1} \pmod{2^w}$ where $s_{\sigma-1} = M_\sigma(\mathbf{x})$ for $\sigma = 1, \dots, 2^t - 1$.

- **Outer Skeleton Nodes (`outer_nodes(g, width)`)**:
  Perform DFS starting from `g.root`: mark visited node `u` as `outer`, and recurse into children only when:
  - `nd.op` $\in$ `{"ADD", "SUB", "MUL"}` $\rightarrow$ push `nd.lhs` and `nd.rhs`,
  - `nd.op` $\in$ `{"NEG", "NOT"}` $\rightarrow$ push `nd.lhs`,
  - `nd.op === "SHL"` $\rightarrow$ evaluate `sv = eval_const_graph_z(g, nd.rhs, width)`, validate `validate_shl_shift_z(sv, width)` (`[SHIFT_RANGE]`), and push `nd.lhs` (do not push `nd.rhs`).
  Do not recurse into children of `"AND"`, `"OR"`, `"XOR"`, `"VAR"`, `"CONST"`, or any other operator.

### 6.2 `RULE1_SYNTACTIC_MINTERM_POLY` Verification

1. Check `cert.width === width` with `1 <= width <= MAX_WIDTH` (`[WIDTH_LIMIT]`), parse `g1 = parse_standalone(obf, width)` and `g2 = parse_standalone(out, width)`, check `var_names == sorted(g1.var_set ∪ g2.var_set)` with `t = var_names.length <= MAX_STREAM_VARS` (`[STREAM_VARS]`), check `cert.expanded_poly` equals `[]`, and validate `declared_sigs = verify_minterm_basis(cert.minterm_basis, var_names, S)`.
2. **Validate `cert.opaque_atoms`**:
   - Must be an array. Create a fresh `interner = CanonicalAstInterner()`.
   - For `idx = 0 .. opaque_atoms.length - 1`:
     - `ent` is an object with integer `ent.sym_id === S + idx` and string `ent.expr`.
     - Parse `go = parse_standalone(ent.expr, width)`; require `go.var_set ⊆ var_names`.
     - Compute `ck = canonical_ast_key(go, go.root, interner)`; reject if `ck` already appeared in `opaque_key_to_sid`; set `opaque_key_to_sid[ck] = ent.sym_id`.
3. **Validate `cert.atom_expansions`**:
   - Must be an array. An empty array `[]` (or omitting pure-Boolean subtrees that appear in `g1`/`g2`) is permitted because step 4 recomputes all pure-Boolean truth tables on `g1` and `g2` from scratch; every entry present in `atom_expansions` MUST pass validation:
     - `ent` is an object with string `ent.expr` and `decl_p = parse_poly_list(ent.poly, mask)`.
     - Parse `ga = parse_standalone(ent.expr, width)`; require `ga.var_set ⊆ var_names`.
     - Compute `tts_a = pure_bool_tts(ga, var_to_idx, width, t)`; require `tts_a[ga.root] !== null`.
     - Compute `(true_p, _) = tt_to_minterm_poly(tts_a[ga.root], mask)` and require `decl_p == true_p`.
4. **Independently Expand `g1` (`obf`) and `g2` (`out`)**:
   Track `used_sigs_actual = empty set` and `used_opaque_sids = empty set`.
   For each graph `g` (`g1`, then `g2`), compute `tts = pure_bool_tts(g, var_to_idx, width, t)` and `outer = outer_nodes(g, width)`. Iterate `u` in bottom-up topological order over reachable outer nodes (`u ∈ outer`):
   - `"CONST"`: `v = nd.val & mask`; `pmemo[u] = (v == 0) ? {} : {[]: v}`.
   - `"VAR"`: `(p, us) = tt_to_minterm_poly(tts[u], mask)`; add `us` to `used_sigs_actual`; `pmemo[u] = p`.
   - `"NEG"`: `pmemo[u] = poly_scale(pmemo[nd.lhs], -1n, mask)`.
   - `"NOT"`: `pmemo[u] = poly_add(poly_scale(pmemo[nd.lhs], -1n, mask), {[]: mask}, mask, +1)`.
   - `"ADD"`: `poly_add(pmemo[nd.lhs], pmemo[nd.rhs], mask, +1)`.
   - `"SUB"`: `poly_add(pmemo[nd.lhs], pmemo[nd.rhs], mask, -1)`.
   - `"MUL"`: `poly_mul(pmemo[nd.lhs], pmemo[nd.rhs], mask)` (enforcing `MAX_MONOMIAL_EXP` and `POLY_CAP`).
   - `"SHL"`: `sv = eval_const_graph_z(g, nd.rhs, width)`; validate `validate_shl_shift_z(sv, width)` (`[SHIFT_RANGE]`); `pmemo[u] = (sv >= BigInt(width)) ? {} : poly_scale(pmemo[nd.lhs], 1n << sv, mask)`.
   - `"AND"`, `"OR"`, `"XOR"`:
     - If `tts[u] !== null`: `(p, us) = tt_to_minterm_poly(tts[u], mask)`; add `us` to `used_sigs_actual`; `pmemo[u] = p`.
     - Else: compute `ck = canonical_ast_key(g, u, interner)` (using the same `interner` as step 2); require `ck` in `opaque_key_to_sid`; let `sid = opaque_key_to_sid[ck]`, add `sid` to `used_opaque_sids`, and set `pmemo[u] = {[sid]: 1n}`.
   - Any other outer op $\rightarrow$ reject.
5. **Final Checks**:
   - Let `diff = poly_add(p1, p2, mask, -1)`.
   - Require `used_sigs_actual == declared_sigs`.
   - Require `used_opaque_sids == set(values(opaque_key_to_sid))` (no unused `opaque_atoms`).
   - Require `diff` is empty (`0` nonzero terms).

### 6.3 `RULE1_ATOM_SIMP_MINTERM_POLY` Verification

1. Check `cert.width === width` with `1 <= width <= MAX_WIDTH` (`[WIDTH_LIMIT]`), parse `g1 = parse_standalone(obf, width)` and `g2 = parse_standalone(out, width)`, check `var_names == sorted(g1.var_set ∪ g2.var_set)` with `t = var_names.length <= MAX_STREAM_VARS` (`[STREAM_VARS]`), check `cert.expanded_poly` equals `[]`, and validate `declared_sigs = verify_minterm_basis(cert.minterm_basis, var_names, S)`.
2. **Verify Embedded Carry Automata**:
   Run `(atoms, derivs) = verify_atoms_and_derivations(cert.atoms, cert.derivations, t, width)` from Section 5.3.
   Define `atom_full_tt_if_1state_inv(at, t)`:
   - If `!at.is_stateless`, return `null`.
   - Let `o0 = at.outs[0][0]`. If there is any `1 <= i < at.width` with `at.outs[i][0] !== o0`, return `null`.
   - Otherwise, for `sig = 0 .. (1 << t) - 1`, compute `ss` whose `pos`-th bit is `((sig >> at.streams[pos]) & 1)`, and set `tt[sig] = Number((o0 >> BigInt(ss)) & 1n)`. Return `tt`.
3. **Validate `cert.symbolic_atoms`**:
   - Must be an array. For `idx = 0 .. symbolic_atoms.length - 1`:
     - `ent` is an object with integer `ent.sym_id === S + idx` and integer `aid = ent.atom_id` in `[0, atoms.length)`.
     - Reject if `aid` is duplicated in `symbolic_atoms` or `atoms[aid].width !== width`.
     - Reject if `atoms[aid].is_const` or `atom_full_tt_if_1state_inv(atoms[aid], t) !== null` (constants and layer-invariant 1-state Boolean atoms MUST be expanded, not kept symbolic).
     - Record `atom_id_to_sym[aid] = ent.sym_id`. (Valid entries in `symbolic_atoms` that are not referenced by `simplified_subtrees` are permitted.)
4. **Validate `cert.simplified_subtrees`**:
   - Must be an array. Create a fresh `interner = CanonicalAstInterner()`.
   - For each `ent`:
     - `ent` is an object with string `ent.expr`; parse `gs = parse_standalone(ent.expr, width)` and require `gs.var_set ⊆ var_names`.
     - Validate `(nm_s, topo_s) = parse_cert_dag_and_match(ent.subdag, var_names, gs, width)`.
     - Run `(_, root_ba) = verify_dag_node_proofs(nm_s, topo_s, ent.node_proofs, width, atoms, derivs)` from Section 5.4; require `root_ba !== null` and integer `ent.result_atom_id === root_ba`.
     - Let `at = atoms[root_ba]`, `used_sub = empty set`:
       - If `at.is_const`: `v = at.const_val & mask`; `true_p = (v == 0) ? {} : {[]: v}`.
       - Else if `tt = atom_full_tt_if_1state_inv(at, t)` is non-`null`: `(true_p, used_sub) = tt_to_minterm_poly(tt, mask)`.
       - Else: require `root_ba` in `atom_id_to_sym`; `true_p = {[atom_id_to_sym[root_ba]]: 1n}`.
     - Parse `decl_p = parse_poly_list(ent.poly, mask)` and require `decl_p == true_p`.
     - Compute `ck = canonical_ast_key(gs, gs.root, interner)`; reject if `ck` is duplicated; store `simp_key_to_poly[ck] = (true_p, used_sub)`.
5. **Independently Expand `g1` and `g2`**:
   Identical to Section 6.2 step 4, except at `"AND" | "OR" | "XOR"` when `tts[u] === null`:
   - Compute `ck = canonical_ast_key(g, u, interner)` (using step 4's `interner`).
   - Require `ck` in `simp_key_to_poly`; let `(p_sub, us_sub) = simp_key_to_poly[ck]`, add `ck` to `used_simp_keys`, add `us_sub` to `used_sigs_actual`, and set `pmemo[u] = p_sub`.
6. **Final Checks**:
   - Let `diff = poly_add(p1, p2, mask, -1)`.
   - Require `used_sigs_actual == declared_sigs`.
   - Require `used_simp_keys == set(keys(simp_key_to_poly))` (no unused `simplified_subtrees`).
   - Require `diff` is empty.

---

## 7. Certificate Family 3: `RULE2_FALLING_FACTORIAL`

### 7.1 Top-Level Fields

```json
{
  "cert_type": "RULE2_FALLING_FACTORIAL",
  "width": 64,
  "var_names": ["x", "y"],
  "monomial_poly": [
    { "exps": [2, 0], "coeff": 9223372036854775808 }
  ],
  "ff_terms": [
    { "exps": [2, 0], "coeff": 9223372036854775808, "v2_coeff": 63, "v2_facts": [1, 0], "v2_sum": 64 }
  ]
}
```

### 7.2 Verification Algorithm

1. Check `cert.cert_type === "RULE2_FALLING_FACTORIAL"`, `cert.width === width` with `1 <= width <= MAX_WIDTH` (`[WIDTH_LIMIT]`), parse `g1 = parse_standalone(obf, width)` and `g2 = parse_standalone(out, width)`, and require `var_names == sorted(g1.var_set ∪ g2.var_set)`. Let `nv = var_names.length`, `mask = (1n << BigInt(width)) - 1n`, `zk = [0, ..., 0]` (length `nv`).
2. **Independent Power-Monomial Expansion (`graph_to_power_poly`)**:
   Expand `g1` and `g2` over $(\mathbb{Z}/2^w\mathbb{Z})[x_0, \dots, x_{nv-1}]$ where keys are exact integer exponent tuples `(e_0, ..., e_{nv-1})` with $0 \le e_i \le \text{MAX\_MONOMIAL\_EXP}$ (`2048`) and values are nonzero coefficients in `[1, mask]`:
   - `"CONST"`: `v = nd.val & mask`; `{}` if `v == 0` else `{zk: v}`.
   - `"VAR"`: unit vector `e` with `1` at `var_to_idx[var_name]`, coeff `1n`.
   - `"NEG"`: scale by `-1n` (`& mask`).
   - `"NOT"`: `ep_add(ep_scale(child, -1n, mask), {zk: mask}, mask, +1)` (since $\sim u \equiv -u - 1 \pmod{2^w}$).
   - `"ADD"`, `"SUB"`: `ep_add` with `+1` / `-1`; after the addition or subtraction completes and zero coefficients are removed, reject with `[POLY_CAP]` if the resulting number of nonzero terms exceeds `POLY_CAP` (`200000`).
   - `"MUL"`: `ep_mul` adding exponent vectors componentwise (`ek[i] = e1[i] + e2[i]`); check `ek[i] > MAX_MONOMIAL_EXP` (`2048`) BEFORE skipping zero-product coefficients `(c1 * c2) & mask == 0`, rejecting immediately with `[EXP_LIMIT]`; reduce coefficients `& mask`, drop zeros, and reject with `[POLY_CAP]` if intermediate nonzero terms exceed `POLY_CAP` (`200000`).
   - `"SHL"`: `sv = eval_const_graph_z(g, nd.rhs, width)`; validate `validate_shl_shift_z(sv, width)` (`[SHIFT_RANGE]`); `{}` if `sv >= BigInt(width)` else `ep_scale(lhs, 1n << sv, mask)`.
   - Any other operator (`"AND"`, `"OR"`, `"XOR"`, `"LSHR"`, etc.) $\rightarrow$ reject (`Non-polynomial operator`).

   Compute `true_mon = ep_add(p1, p2, mask, -1)`.
3. **Check `cert.monomial_poly`**:
   - Must be an array of objects `{"exps": int_array, "coeff": int}`.
   - Each `exps` has length `nv` of exact integers satisfying `0 <= exps[i] <= MAX_MONOMIAL_EXP` (`[EXP_LIMIT]`), strictly lexicographically increasing across the array (`prev_e < exps`), and `1n <= coeff <= mask`.
   - Require `decl_mon == true_mon` entry-for-entry before running Stirling conversion.
4. **Independent Iterative Stirling Conversion to Falling Factorials (`power_to_ff_exact`)**:
   - Define Stirling numbers of the second kind $S(n, k)$ for $0 \le n \le \text{MAX\_MONOMIAL\_EXP}$ and $0 \le k \le n$ iteratively in exact arbitrary-precision integers (never using recursion):
     - $S(0, 0) = 1$,
     - For $n \ge 1$: $S(n, 0) = 0$, and $S(n, k) = S(n - 1, k - 1) + k \cdot S(n - 1, k)$ for $1 \le k \le n$.
   - Since $x^e = \sum_{k=1}^{e} S(e, k) x^{\underline{k}}$ for $e \ge 1$ (and $x^0 = 1 = x^{\underline{0}}$), convert `true_mon` to `true_ff` modulo $2^w$ using an iterative stack over active variables (never recursing on the number of active variables):
     - For each `(exps, coeff)` in `true_mon` (`c = coeff & mask`):
       - Let `active = [(i, exps[i]) for i in 0..nv-1 if exps[i] > 0]`.
       - If `active` is empty, add `c` to `true_ff[zk]` mod $2^w$ (dropping if `0`).
       - Otherwise, iterate over the tensor product of `(vi, ei)` in `active` for `1 <= ki <= ei` with `sk = S(ei, ki) & mask` (skipping `sk == 0` or `(acc * sk) & mask == 0`), accumulating `(acc * prod(sk)) & mask` into `true_ff[cur_exps]` (dropping zeros; reject with `[POLY_CAP]` if `true_ff` size exceeds `POLY_CAP`).
5. **Check `cert.ff_terms` and 2-adic Valuations**:
   - Must be an array of objects `{"exps": int_array, "coeff": int, "v2_coeff": int, "v2_facts": int_array, "v2_sum": int}`.
   - Each `exps` has length `nv` of exact integers satisfying `0 <= exps[i] <= MAX_MONOMIAL_EXP` (`[EXP_LIMIT]`), strictly lexicographically increasing across the array, and `1n <= coeff <= mask`.
   - `v2_coeff` is an integer, `v2_facts` is an array of `nv` integers, `v2_sum` is an integer.
   - Compute independently:
     - `true_v2c = v2(coeff)` = number of trailing zero bits of positive `BigInt` `coeff`.
     - For each $d_i = \text{exps}[i] \ge 0$: Legendre's formula $v_2(d_i!) = d_i - \mathrm{popcount}(d_i)$.
     - `true_v2s = true_v2c + sum(true_v2fs)`.
   - Require `v2_coeff === true_v2c`, `v2_facts` equals `true_v2fs`, `v2_sum === true_v2s`, and `true_v2s >= width`.
   - After checking all entries, require `decl_ff == true_ff` entry-for-entry so no nonzero falling-factorial term is omitted.

---

## 8. Certificate Family 4: `N1_LAYERED_SUBMODULE` (`version = 1`, Option 乙)

### 8.1 Top-Level Fields

```json
{
  "cert_type": "N1_LAYERED_SUBMODULE",
  "version": 1,
  "width": 64,
  "var_names": ["x", "y"],
  "minterm_basis": [
    { "sym_id": 0, "sig": 1, "formula": "(x & (~y))" }
  ],
  "atoms": [ ... ],
  "derivations": [ ... ],
  "symbolic_atoms": [
    { "sym_id": 4, "atom_id": 3 }
  ],
  "simplified_subtrees": [
    {
      "expr": "(x + y) & 7",
      "subdag": { "nodes": [ ... ], "root": 4 },
      "node_proofs": { ... },
      "result_atom_id": 3,
      "poly": [ [[4], 1] ]
    }
  ],
  "layers": [
    {
      "basis": [
        [],
        [[0, 0]],
        [[4, 0], [4, 0]]
      ],
      "gens": [
        [[1, 4], [2, 12]]
      ]
    }
  ]
}
```

### 8.2 Reused Building Blocks from Sections 5 and 6

`N1_LAYERED_SUBMODULE` reuses the exact data structures and validation rules of `RULE1_ATOM_SIMP_MINTERM_POLY` (Sections 5.3, 5.4, 6.1, and 6.3) for:
- `minterm_basis` verification (Section 6.1),
- `atoms` and `derivations` verification (Sections 5.3–5.4, including the requirement that every atom in `atoms` is verified by at least one derivation in `derivations`),
- `symbolic_atoms` and `simplified_subtrees` verification (Section 6.3, including 1-state layer-invariant atom detection `atom_full_tt_if_1state_inv`, `subdag` AST matching via `CanonicalAstInterner`, `node_proofs` verification, and `poly` list verification), and
- outer polynomial boundary traversal (`_outer_nodes`, `_pure_bool_tts`, `_tt_to_minterm_poly`), **with one tighter degree bound**: outer polynomial multiplication `_n1_poly_mul` enforces multiset degree `len(m1) + len(m2) <= MAX_COORD_LEN` (`64`, `[N1_COORD_LEN_LIMIT]`) alongside `POLY_CAP = 200000` (`[POLY_CAP]`).

### 8.3 Exact Checking Order for `N1_LAYERED_SUBMODULE`

Let `mask = (1n << BigInt(width)) - 1n`.

1. **Header, parsing, and `var_names`**:
   - Require `cert` is a plain JSON object and `cert.cert_type === "N1_LAYERED_SUBMODULE"`.
   - Require `cert.version` is a strict integer equal to `1`.
   - Require `width` is a strict integer with `1 <= width <= MAX_WIDTH` (`[WIDTH_LIMIT]`), and `cert.width` is a strict integer equal to `width`.
   - Parse `g1 = parse_standalone(obf, width)` and `g2 = parse_standalone(out, width)`.
   - Compute `expected_vars`: the strictly increasing ASCII code-point sorted array of distinct variable names in `g1.var_set ∪ g2.var_set` (per Section 5.2, any variable identifier lexed before `** 0` folding is in `g.var_set`).
   - Require `cert.var_names` is an array of strings equal element-for-element to `expected_vars`.
   - Let `t = cert.var_names.length`. Require `t <= MAX_N1_VARS` (`8`, `[N1_VARS_LIMIT]`). Let `S = 1 << t` ($2^t \le 256$).
2. **`minterm_basis`**:
   - Verify `cert.minterm_basis` per Section 6.1 against `(var_names, S)`, obtaining the set `declared_sigs` $\subseteq \{1, \dots, S - 1\}$ (each entry has `sig` in `[1, S - 1]`, `sym_id == sig - 1` in `[0, S - 2]`, strictly increasing `sig`, and exact `formula` string match).
3. **`atoms` and `derivations`**:
   - Verify `cert.atoms` and `cert.derivations` per Sections 5.3–5.4 with `(n_vars = t, max_w = width)`.
4. **`symbolic_atoms`**:
   - Require `cert.symbolic_atoms` is an array.
   - Build bijective maps `atom_id_to_sym` and `sym_id_to_atom`: for `idx = 0 .. cert.symbolic_atoms.length - 1`, let `ent = cert.symbolic_atoms[idx]`:
     - Require `ent` is a plain JSON object.
     - Require `ent.sym_id` is a strict integer equal to `S + idx`. (Note: `sym_id` `S - 1` is intentionally unused, separating minterm symbols `0 .. S - 2` from symbolic atom IDs `>= S`.)
     - Require `ent.atom_id` is a strict integer with `0 <= ent.atom_id < atoms.length`.
     - Require `ent.atom_id` has not appeared earlier in `symbolic_atoms`.
     - Let `at = atoms[ent.atom_id]`. Require `at.width === width` and `!at.is_const` (where `at.is_const` is `at.streams.length === 0 && at.outs.every(layer => layer.length === 1)` per Section 5.3).
     - Record `atom_id_to_sym.set(ent.atom_id, ent.sym_id)` and `sym_id_to_atom.set(ent.sym_id, at)`.
   - Note: Just as in `RULE1_ATOM_SIMP_MINTERM_POLY` (Section 6.3), unused entries in `symbolic_atoms` are permitted provided they satisfy the checks above.
5. **`simplified_subtrees`**:
   - Require `cert.simplified_subtrees` is an array.
   - Instantiate a shared `CanonicalAstInterner` (`NEG(CONST(v)) -> CONST(-v)`).
   - Map `simp_key_to_poly = new Map()`. For `idx = 0 .. cert.simplified_subtrees.length - 1`, let `ent = cert.simplified_subtrees[idx]`:
     - Require `ent` is a plain JSON object and `ent.expr` is a string.
     - Parse `gs = parse_standalone(ent.expr, width)`; require every variable in `gs.var_set` belongs to `cert.var_names`.
     - Verify `ent.subdag` matches `gs` under `cert.var_names` and `width` (`parse_cert_dag_and_match`, Sections 4 and 6.3, which validates `MAX_DAG_NODE_ID`, topological acyclicity, `[UNSUPPORTED_OP]`, and `[SHIFT_RANGE]`).
     - Verify `ent.node_proofs` over `ent.subdag` at `width` against `(atoms, derivations)` (`verify_dag_node_proofs`), obtaining `root_ba` (require `root_ba !== null`, i.e. the root node has a verified `bit_atom`).
     - Require `ent.result_atom_id` is a strict integer equal to `root_ba`.
     - Compute expected polynomial `true_p` and referenced minterm signature set `used_sub`:
       - Let `at = atoms[ent.result_atom_id]`.
       - If `at.is_const`: let `v = at.const_val & mask`; `true_p` is `{}` if `v == 0`, else `{ (): v }`; `used_sub = ∅`.
       - Else if `atom_id_to_sym.has(ent.result_atom_id)`: `true_p = { (atom_id_to_sym.get(ent.result_atom_id),): 1 }`; `used_sub = ∅`.
       - Else: `at` MUST be a 1-state layer-invariant atom of width `width` (`at.width === width`, every `at.outs[i].length === 1`, and all `at.outs[i][0]` identical across `i = 0 .. width - 1`); if not, reject. Lift `at.outs[0][0]` from `at.streams` to the full $S$-bit truth table `tt` and convert via `_tt_to_minterm_poly(tt, mask)` (Sections 6.1 / 6.3) to `(true_p, used_sub)`.
     - Parse `decl_p` from `ent.poly` via `_parse_poly_list(ent.poly, mask)` (Section 6.2: array of `[mon_array, coeff]` pairs with `mon_array` sorted non-decreasingly, `mon_array.length <= MAX_MONOMIAL_EXP`, no duplicate monomials, `1 <= coeff <= mask`) and require `decl_p == true_p`.
     - Compute canonical AST key `ck = canonical_ast_key(gs, gs.root, interner)`; require `!simp_key_to_poly.has(ck)` (no duplicate subtree ASTs), and store `simp_key_to_poly.set(ck, { poly: true_p, usedSigs: used_sub })`.
6. **Outer polynomial difference $D = P_{\text{obf}} - P_{\text{out}} \pmod{2^w}$**:
   - Initialize `used_sigs_actual = new Set()` and `used_simp_keys = new Set()`.
   - For each of `g1` (`obf`) and `g2` (`out`) in order:
     - Compute pure-Boolean truth tables `tts = _pure_bool_tts(g, var_to_idx, width, t)` and outer node set `outer = _outer_nodes(g, width)` (which traverses `ADD`, `SUB`, `MUL`, `NEG`, `NOT`, and validated-shift `SHL` from `g.root`, stopping at `CONST`, `VAR`, `AND`, `OR`, `XOR`, or any unsupported operator).
     - Traverse `u` in `g.reachable()` when `u ∈ outer`:
       - `"CONST"` $\rightarrow$ `v = nd.val & mask`; `{}` if `v == 0`, else `{ (): v }`.
       - `"NEG"` $\rightarrow$ `_poly_scale(pmemo[nd.lhs], -1, mask)`.
       - `"NOT"` $\rightarrow$ `_poly_add(_poly_scale(pmemo[nd.lhs], -1, mask), { (): mask }, mask, +1)` (checking `POLY_CAP = 200000`).
       - `"ADD"` / `"SUB"` $\rightarrow$ `_poly_add(pmemo[nd.lhs], pmemo[nd.rhs], mask, ±1)` (checking `POLY_CAP = 200000`).
       - `"MUL"` $\rightarrow$ `_n1_poly_mul(pmemo[nd.lhs], pmemo[nd.rhs], mask)`: for every pair of nonzero terms `(m1, c1)` and `(m2, c2)`, check `m1.length + m2.length <= MAX_COORD_LEN` (`64`, `[N1_COORD_LEN_LIMIT]`) **before** multiplying coefficients, merge `mon = sorted(m1 + m2)`, reduce `(acc + c1 * c2) & mask`, drop zero coefficients, and check `out.size <= POLY_CAP` (`200000`, `[POLY_CAP]`).
       - `"SHL"` $\rightarrow$ `sv = validate_shl_shift_z(eval_const_graph_z(g, nd.rhs, width), width)`; `{}` if `sv >= width`, else `_poly_scale(pmemo[nd.lhs], 1n << BigInt(sv), mask)`.
       - `"VAR"`, `"AND"`, `"OR"`, `"XOR"` $\rightarrow$ compute `ck = canonical_ast_key(g, u, interner)` using the same `interner`:
         - If `simp_key_to_poly.has(ck)`: mark `ck` in `used_simp_keys`, add all `usedSigs` to `used_sigs_actual`, and use `poly`.
         - Else: require `tts[u] !== null` (otherwise reject: non-pure-Boolean subtree missing from `simplified_subtrees`), compute `(p_tt, us_tt) = _tt_to_minterm_poly(tts[u], mask)`, add `us_tt` to `used_sigs_actual`, and use `p_tt`.
       - Any other `op` (e.g. `"LSHR"`, `"UDIV"`, `"UREM"` at `g.root`) $\rightarrow$ reject (`[UNSUPPORTED_OP]`).
   - Compute `diff = _poly_add(p1, p2, mask, -1)` (checking `POLY_CAP = 200000`).
   - Require `used_sigs_actual` equals `declared_sigs` (`minterm_basis` exactness) and `used_simp_keys.size === simp_key_to_poly.size` (no unused `simplified_subtrees` entries).
   - Define `valid_minterm_sids = { sig - 1 | sig ∈ declared_sigs }`.
7. **Validate `cert.layers` (`basis` and reduced power-of-two echelon `gens`)**:
   - Require `cert.layers` is an array. Let `n_layers = cert.layers.length`.
   - Require `n_layers <= MAX_N1_LAYERS` (`256`, `[N1_LAYERS_LIMIT]`) AND `n_layers <= width` (`[N1_LAYERS_LIMIT]`).
   - For each layer `i = 0 .. n_layers - 1`, let `lobj = cert.layers[i]`:
     - Require `lobj` is a plain JSON object.
     - **Coordinate table `lobj.basis`**:
       - Require `lobj.basis` is an array with `lobj.basis.length <= MAX_LAYER_BASIS` (`4096`, `[N1_BASIS_LIMIT]`).
       - Build `b_list` and `b_map` (mapping each coordinate multiset to its column index `c_idx`):
       - For `c_idx = 0 .. lobj.basis.length - 1`, let `raw_coord = lobj.basis[c_idx]`:
         - Require `raw_coord` is an array with `raw_coord.length <= MAX_COORD_LEN` (`64`, `[N1_COORD_LEN_LIMIT]`). (`[]` denotes the constant coordinate $1$.)
         - For each `pair` in `raw_coord`:
           - Require `pair` is an array of length `2`, and both `sid = pair[0]` and `q = pair[1]` are strict integers.
           - Symbol & state validity at layer `i`:
             - If `sid ∈ valid_minterm_sids`: require `q === 0`.
             - Else if `sym_id_to_atom.has(sid)`: let `n_st = sym_id_to_atom.get(sid).outs[i].length`; require `0 <= q < n_st`.
             - Else: reject (undeclared or unused minterm/atom symbol ID).
           - Non-decreasing multiset order (**duplicate pairs are allowed and represent powers $(s, q)^2, \dots$!**): if `prev_pair` exists, require `(sid > prev_sid) || (sid === prev_sid && q >= prev_q)`.
         - Require this coordinate tuple has not appeared earlier in `lobj.basis` (no duplicate coordinates in `basis`), and record `b_map[coord] = c_idx`.
     - **Echelon generators `lobj.gens`**:
       - Require `lobj.gens` is an array with `lobj.gens.length <= MAX_LAYER_GENS` (`2048`, `[N1_GENS_LIMIT]`).
       - Let `n_b = b_list.length` and `prev_piv_col = -1`.
       - For `g_idx = 0 .. lobj.gens.length - 1`, let `raw_g = lobj.gens[g_idx]`:
         - Require `raw_g` is a **non-empty** array (`raw_g.length >= 1`).
         - Let `prev_col = -1`. For each `ent` in `raw_g`:
           - Require `ent` is an array of length `2`.
           - Require `col = ent[0]` is a strict integer with `prev_col < col < n_b` (strictly increasing valid column indices within `raw_g`).
           - Require `coeff = ent[1]` is a strict integer with `1 <= coeff <= mask`.
           - Set `prev_col = col`.
         - Let `(piv_col, piv_coeff) = raw_g[0]` (the first nonzero entry of `raw_g`):
           - Require `piv_col > prev_piv_col` (pivot columns strictly increase across `lobj.gens`).
           - Require `(piv_coeff & (piv_coeff - 1)) == 0` (`piv_coeff` is an exact power of two $2^e$ with $0 \le e < \text{width}$). Let `piv_exp = e`.
           - Set `prev_piv_col = piv_col`.
8. **Option 乙 fixed-step echelon elimination helper (`in_howell_echelon_span(target, b_map, gens, mask)`)**:
   - Given sparse vector `target: Map<StateMon, BigInt>` (containing only nonzero coefficients in `[1, mask]`):
   - Map every `(mon, coeff)` in `target` to `col = b_map.get(mon)`: if any `mon` is missing from `b_map`, return `false`; otherwise initialize `work.set(col, coeff)`.
   - Iterate through `gens` in order `(piv_col, piv_exp, entries)`:
     - Let `v_piv = work.get(piv_col) ?? 0n`. If `v_piv === 0n`, `continue`.
     - Check $2^{\text{piv\_exp}} \mid v_{\text{piv}}$: if `(v_piv & ((1n << BigInt(piv_exp)) - 1n)) !== 0n`, return `false`.
     - Let `q_mult = v_piv >> BigInt(piv_exp)`.
     - For each `(col, g_c)` in `entries`:
       - `nv = ((work.get(col) ?? 0n) - q_mult * g_c) & mask`;
       - if `nv === 0n`, `work.delete(col)`; else `work.set(col, nv)`.
   - Return `work.size === 0`.
9. **Check (a) — Initial vector containment**:
   - Lift `diff` to layer-0 state monomials `v_init` by pairing every symbol `sid` in every monomial of `diff` with initial state `0`: `mon -> [(sid, 0) for sid in mon]`.
   - If `n_layers === 0`: require `v_init` is empty (`diff` is identically zero) and immediately return `{ ok: true, error: null }` (otherwise reject).
   - Else (`n_layers >= 1`): require `in_howell_echelon_span(v_init, layer_basis_maps[0], layer_gens[0], mask) === true`.
10. **Check (b) — One-step unpruned transition invariance and termination**:
    - Precompute for each symbolic atom `(sid, at)` in `sym_id_to_atom` and each global input bit-slice `sig` in `0 .. S - 1` its projected local bit-slice `proj[sid][sig] = sum_{pos: (sig >> at.streams[pos]) & 1 == 1} (1 << pos)`.
    - For `i = 0 .. n_layers - 1`:
      - Let `is_last_bit = (i === width - 1)` and `has_next_layer = (i + 1 < n_layers)`.
      - For each generator `g` (`entries`) in `layer_gens[i]`:
        - For each `sig = 0 .. S - 1`:
          - Initialize sparse accumulator `acc = new Map()` (`StateMon -> BigInt`).
          - For each `(col, coeff)` in `entries`:
            - Let `mon = layer_basis[i][col]` and initialize `tp = Map([[ (), coeff ]])`.
            - For each factor `(sid, q)` in `mon`:
              - Compute factor bit output `out_b ∈ {0, 1}` and next state `nq`:
                - If `sid < S - 1` (minterm symbol for signature `sid + 1`): `out_b = (sig === sid + 1) ? 1 : 0`, `nq = 0`.
                - Else (symbolic atom `at = sym_id_to_atom.get(sid)`): let `sub_s = proj[sid][sig]`; `out_b = Number((at.outs[i][q] >> BigInt(sub_s)) & 1n)`, and `nq = is_last_bit ? 0 : at.nexts[i][q][sub_s]`.
              - Multiply `tp` by `(out_b + 2 * (sid, nq))` (or by `(out_b)` alone when `is_last_bit === true` because $2 \cdot \llbracket (s, q') \rrbracket_{w - (w - 1), 0} = 2 \cdot 0 = 0$):
                - Initialize `nxt_tp = new Map()`.
                - For each `(m_prev, c_prev)` in `tp`:
                  - If `out_b === 1`: add `c_prev` to `nxt_tp[m_prev]` modulo $2^w$ (deleting key if `0`).
                  - If `!is_last_bit`: let `c2 = (c_prev << 1n) & mask`; if `c2 !== 0n`, form `m2` by inserting `(sid, nq)` into `m_prev` in non-decreasing `(sid, state)` order, and add `c2` to `nxt_tp[m2]` modulo $2^w$ (deleting key if `0`).
                  - If `nxt_tp.size > MAX_TRANS_TERMS` (`8192`), reject immediately with `[N1_TRANS_TERMS_LIMIT]`.
                - Set `tp = nxt_tp`; if `tp.size === 0`, `break`.
            - Add all `(m_out, c_out)` in `tp` into `acc` modulo $2^w$ (deleting keys that cancel to `0`), and after merging `tp`, if `acc.size > MAX_TRANS_TERMS` (`8192`), reject immediately with `[N1_TRANS_TERMS_LIMIT]`.
          - After accumulating all terms of generator `g` at `(i, sig)`:
            - If `has_next_layer`: require `in_howell_echelon_span(acc, layer_basis_maps[i + 1], layer_gens[i + 1], mask) === true`.
            - Else (`i === n_layers - 1`): require `acc.size === 0`.
    - Return `{ ok: true, error: null }`.

---

## 9. Certificate Family 5: `EQUATIONAL_PROOF_TREE` (`version = 1`)

### 9.1 Top-Level Fields

```json
{
  "cert_type": "EQUATIONAL_PROOF_TREE",
  "version": 1,
  "width": 64,
  "nodes": [ ... ],
  "steps": [ ... ],
  "root_step": 12
}
```

### 9.2 Canonical Hash-Consed Expression DAG (`TreeDag`)

The proof-tree checker maintains a single hash-consed `TreeDag` parameterized by `width` ($w$).

1. **Zero algebraic normalization (except negative integer literal canonicalization)**:
   - `TreeDag` performs **no** commutativity (`x + y` and `y + x` are distinct canonical nodes), **no** associativity, **no** idempotence, and **no** arithmetic constant folding (`1 + 2` remains `("ADD", cid(1), cid(2))`, `--x` remains `("NEG", ("NEG", cid(x)))`, `+x` was already stripped by `parse_standalone`'s unary `+` no-op rule in Section 3.4).
   - **Sole canonicalization rule**: When interning `intern_unary("NEG", child_cid)` where `child_cid` is a direct `("CONST", v)` node, `intern_unary` MUST fold directly to `intern_const(-v)` (i.e. `("CONST", -v)` with $|{-v}| < 2^{16384}$). Note: this applies **only** when `child_cid` is literally a `CONST` node `("CONST", v)` — `NEG(ADD(CONST(1), CONST(2)))` is NOT folded to `CONST(-3)`, whereas `NEG(NEG(CONST(5)))` folds inner `NEG(CONST(5))` to `CONST(-5)` and then outer `NEG(CONST(-5))` to `CONST(5)`. This matches `CanonicalAstInterner` in Section 4 so negative literals `-5` parsed by `parse_standalone` match `{"op": "CONST", "val": -5}` in `nodes`.
2. **Canonical node keys and `MAX_TREE_INTERNED_NODES` (`200000`)**:
   - Every distinct canonical node is assigned a consecutive integer ID `cid = 0, 1, ...`:
     - `intern_var(name)`: requires `typeof name === "string"` matching `/^[A-Za-z_][A-Za-z0-9_]*$/` (`[PARSE_ERROR]` otherwise); canonical key `("VAR", name)`, exact-$\mathbb{Z}$ constant value `const_z = null`.
     - `intern_const(val)`: requires integer `val` with $|val| < 2^{16384}$ (`[CONST_OVERFLOW]` otherwise); canonical key `("CONST", BigInt(val))`, `const_z = BigInt(val)`.
     - `intern_unary(op, child_cid)` for `op` in `{"NEG", "NOT"}`: if `op === "NEG"` and node `child_cid` is `("CONST", v)`, return `intern_const(-v)`. Otherwise compute `const_z`: if `child` has `const_z == null`, `null`; else `-cz` (for `NEG`) or `~cz = -cz - 1` (for `NOT`), checking $|const\_z| < 2^{16384}$ (`[CONST_OVERFLOW]`). Canonical key `(op, child_cid)`.
     - `intern_binary(op, lhs_cid, rhs_cid)` for `op` in `{"ADD", "SUB", "MUL", "AND", "OR", "XOR", "SHL"}`:
       - Let `a = const_z[lhs_cid]` and `b = const_z[rhs_cid]`.
       - If `op === "SHL"`: validate `b !== null` and $0 \le b \le 2^w - 1$ (`[SHIFT_RANGE]`). Compute `const_z`: if `a === null`, `null`; else if `a === 0n`, `0n`; else check $\text{bit\_length}(|a|) + b \le 16384$ (`[CONST_OVERFLOW]`) and set `a << b`.
       - Else (`ADD`, `SUB`, `MUL`, `AND`, `OR`, `XOR`): if `a === null || b === null`, `const_z = null`; else compute exact-$\mathbb{Z}$ `a + b`, `a - b`, `a * b`, `a & b` (two's-complement infinite-precision bitwise AND on signed integers, matching Python `int & int` and JS `BigInt & BigInt`), `a | b`, or `a ^ b`, and check $|const\_z| < 2^{16384}$ (`[CONST_OVERFLOW]`).
       - Canonical key `(op, lhs_cid, rhs_cid)`.
   - Whenever a canonical key is not yet in the intern table and the current interned node count is already `>= MAX_TREE_INTERNED_NODES` (`200000`), reject immediately with `[TREE_INTERNED_NODES_LIMIT]`. (Lookup of an already-interned key does not allocate and never fails the cap.)
3. **Interning a `ParsedGraph` (`intern_parsed_graph(g)`)**:
   - Traverse `g` iteratively post-order from `g.root` (with memoization by `ParsedGraph` node index):
     - `"VAR"` $\rightarrow$ `intern_var(nd.varName)`
     - `"CONST"` $\rightarrow$ `intern_const(nd.val)`
     - `"NEG"` or `"NOT"` $\rightarrow$ `intern_unary(nd.op, memo[nd.lhs])`
     - `"ADD"`, `"SUB"`, `"MUL"`, `"AND"`, `"OR"`, `"XOR"`, `"SHL"` $\rightarrow$ `intern_binary(nd.op, memo[nd.lhs], memo[nd.rhs])`
     - Any other `nd.op` (e.g. `"LSHR"`, `"UDIV"`, `"UREM"`) $\rightarrow$ reject immediately with `[UNSUPPORTED_OP]`.

### 9.3 Exact Checking Order for `EQUATIONAL_PROOF_TREE`

1. **Header checks**:
   - Require `cert` is a plain JSON object and `cert.cert_type === "EQUATIONAL_PROOF_TREE"`.
   - Require `cert.version` is a strict integer equal to `1`.
   - Require `width` is a strict integer with `1 <= width <= MAX_WIDTH` (`[WIDTH_LIMIT]`), and `cert.width` is a strict integer equal to `width`.
2. **Parse and intern root expressions**:
   - Parse `g_obf = parse_standalone(obf, width)` and `g_out = parse_standalone(out, width)`.
   - Intern `obf_cid = tdag.intern_parsed_graph(g_obf)` and `out_cid = tdag.intern_parsed_graph(g_out)`.
3. **Validate and intern `cert.nodes`**:
   - Require `cert.nodes` is an array (`list`) with `cert.nodes.length <= MAX_TREE_RAW_NODES` (`100000`, `[TREE_RAW_NODES_LIMIT]`). Let `n_raw = cert.nodes.length`.
   - Initialize array `canon_id` of length `n_raw`. For `idx = 0 .. n_raw - 1`, let `nd = cert.nodes[idx]`:
     - Require `nd` is a plain JSON object.
     - Switch on `nd.op`:
       - `"VAR"`: `canon_id[idx] = tdag.intern_var(nd.name)` (validates `nd.name` is a string matching `/^[A-Za-z_][A-Za-z0-9_]*$/`).
       - `"CONST"`: require `nd.val` is a strict integer (`is_int`); `canon_id[idx] = tdag.intern_const(nd.val)` (validates $|nd.val| < 2^{16384}$).
       - `"NEG"` or `"NOT"`: require `nd.lhs` is a strict integer with `0 <= nd.lhs < idx` (strictly acyclic DAG); `canon_id[idx] = tdag.intern_unary(nd.op, canon_id[nd.lhs])`.
       - `"ADD"`, `"SUB"`, `"MUL"`, `"AND"`, `"OR"`, `"XOR"`, or `"SHL"`: require `nd.lhs` is a strict integer with `0 <= nd.lhs < idx` and `nd.rhs` is a strict integer with `0 <= nd.rhs < idx`; `canon_id[idx] = tdag.intern_binary(nd.op, canon_id[nd.lhs], canon_id[nd.rhs])` (validating `[SHIFT_RANGE]` / `[CONST_OVERFLOW]`).
       - Anything else: reject (`[UNSUPPORTED_OP]`).
4. **Simultaneous DAG substitution algorithm (`apply_subst_multi(roots, sigma, total_new_before)`)**:
   - Given a sequence of canonical node IDs `roots`, a finite map `sigma: Map<string, cid>`, and integer `total_new_before`:
   - If `sigma` is empty (`sigma.size === 0`), return `(roots, total_new_before)`.
   - Otherwise record `before_count = tdag.nodes.length` and create a single `memo: Map<cid, cid>` shared across all `r` in `roots`.
   - For each `r` in `roots` (in order): if `r` is not in `memo`, run an iterative post-order DFS with stack `[(r, false)]`:
     - Pop `(cur, done)`. If `cur` is already in `memo`, `continue`.
     - Inspect canonical node `nd = tdag.nodes[cur]`:
       - `("VAR", name)`: `memo[cur] = sigma.has(name) ? sigma.get(name) : cur`.
       - `("CONST", v)`: `memo[cur] = cur`.
       - Unary `(op, ch)`: if `!done`, push `(cur, true)` then `(ch, false)`; else let `nch = memo.get(ch)`, and set `memo[cur] = (nch === ch) ? cur : tdag.intern_unary(op, nch)`.
       - Binary `(op, lc, rc)`: if `!done`, push `(cur, true)`, then `(rc, false)`, then `(lc, false)` (so `lc` is processed before `rc`); else let `nlc = memo.get(lc)` and `nrc = memo.get(rc)`, and set `memo[cur] = (nlc === lc && nrc === rc) ? cur : tdag.intern_binary(op, nlc, nrc)`.
     - Immediately after each stack pop step (whether pushing children or memoizing `cur`), compute `step_added = tdag.nodes.length - before_count`:
       - If `step_added > MAX_STEP_NEW_NODES` (`50000`), reject with `[STEP_NEW_NODES_LIMIT]`.
       - If `total_new_before + step_added > MAX_TOTAL_NEW_NODES` (`150000`), reject with `[TOTAL_NEW_NODES_LIMIT]`.
   - Return `([memo.get(r) for r in roots], total_new_before + (tdag.nodes.length - before_count))`.
   - *Important*: Any `SHL` node whose right-hand side is altered by substitution is interned via `tdag.intern_binary("SHL", nlc, nrc)`, which automatically enforces `[SHIFT_RANGE]` and `[CONST_OVERFLOW]`.
5. **Validate `cert.steps`**:
   - Require `cert.steps` is an array with `cert.steps.length <= MAX_PROOF_STEPS` (`20000`, `[PROOF_STEPS_LIMIT]`).
   - Initialize `step_conclusions = []` and `total_new_nodes = 0`.
   - For `s_idx = 0 .. cert.steps.length - 1`, let `st = cert.steps[s_idx]`:
     - Require `st` is a plain JSON object.
     - Require `st.lhs` is a strict integer in `[0, n_raw)` and `st.rhs` is a strict integer in `[0, n_raw)`. Let `exp_l = canon_id[st.lhs]` and `exp_r = canon_id[st.rhs]`.
     - Switch on `st.rule`:
       - `"REFL"`: require `exp_l === exp_r`.
       - `"SYMM"`: require `st.prem` is a strict integer in `[0, s_idx)`. Let `(pl, pr) = step_conclusions[st.prem]`; require `exp_l === pr` and `exp_r === pl`.
       - `"TRANS"`: require `st.prem1` is a strict integer in `[0, s_idx)` and `st.prem2` is a strict integer in `[0, s_idx)`. Let `(a, b1) = step_conclusions[st.prem1]` and `(b2, c) = step_conclusions[st.prem2]`; require `b1 === b2`, `exp_l === a`, and `exp_r === c`.
       - `"SUBST"`:
         - Require `st.prem` is a strict integer in `[0, s_idx)`.
         - Require `st.subst` is an array. Build `sigma = new Map()`: for each `pair` in `st.subst`, require `pair` is an array of length `2`, `pair[0]` is a string matching `/^[A-Za-z_][A-Za-z0-9_]*$/`, `!sigma.has(pair[0])` (no duplicate variable names in `st.subst`), and `pair[1]` is a strict integer in `[0, n_raw)`; set `sigma.set(pair[0], canon_id[pair[1]])`.
         - Let `(pl, pr) = step_conclusions[st.prem]`.
         - Run `([res_l, res_r], total_new_nodes) = tdag.apply_subst_multi([pl, pr], sigma, total_new_nodes)`.
         - Require `exp_l === res_l` and `exp_r === res_r`.
       - `"CONG"`:
         - Require `st.prem` is a strict integer in `[0, s_idx)`.
         - Require `st.context` is a strict integer in `[0, n_raw)`.
         - Require `st.hole` is a string matching `/^[A-Za-z_][A-Za-z0-9_]*$/`.
         - Let `ctx_cid = canon_id[st.context]` and `(pl, pr) = step_conclusions[st.prem]`.
         - Run `([res_l], total_new_nodes) = tdag.apply_subst_multi([ctx_cid], Map([[st.hole, pl]]), total_new_nodes)`, then `([res_r], total_new_nodes) = tdag.apply_subst_multi([ctx_cid], Map([[st.hole, pr]]), total_new_nodes)`.
         - Require `exp_l === res_l` and `exp_r === res_r`.
       - `"LEAF"`:
         - Require `st.lhs_expr` and `st.rhs_expr` are strings, each of length `<= MAX_LEAF_EXPR_CHARS` (`131072`, `[LEAF_EXPR_LEN_LIMIT]`).
         - Parse `gl = parse_standalone(st.lhs_expr, width)` and `gr = parse_standalone(st.rhs_expr, width)`.
         - Intern `cid_l = tdag.intern_parsed_graph(gl)` and `cid_r = tdag.intern_parsed_graph(gr)` (which enforces the 11-operator language and `[SHIFT_RANGE]` on `gl` and `gr`).
         - Require `cid_l === exp_l` and `cid_r === exp_r`.
         - Require `st.leaf_cert` is a plain JSON object. Inspect `lct = st.leaf_cert.cert_type`:
           - If `lct` is in `{"A6_CARRY_AUTOMATON_POTENTIAL", "RULE1_SYNTACTIC_MINTERM_POLY", "RULE1_ATOM_SIMP_MINTERM_POLY", "RULE2_FALLING_FACTORIAL"}`, call `vr = verify_certificate(st.lhs_expr, st.rhs_expr, width, st.leaf_cert)`.
           - Else if `lct === "N1_LAYERED_SUBMODULE"`, verify `st.leaf_cert` against `(st.lhs_expr, st.rhs_expr, width)` per Section 8.
           - Else reject (nested `EQUATIONAL_PROOF_TREE` inside `LEAF` is forbidden).
         - Require `vr.ok === true`.
       - Any other `st.rule`: reject.
     - Append `(exp_l, exp_r)` to `step_conclusions`.
6. **Validate `cert.root_step`**:
   - Require `cert.root_step` is a strict integer with `0 <= cert.root_step < cert.steps.length`. (In particular, an empty `steps: []` array always fails here.)
   - Let `(final_l, final_r) = step_conclusions[cert.root_step]`.
   - Require `final_l === obf_cid` and `final_r === out_cid`.
   - Return `{ ok: true, error: null }`.

---

## 10. Public Library Interface and Standalone Verifier CLI Specification

Any standalone verifier implementation (`tools/verify_cert_standalone.py` and `tools/verify_cert_standalone.mjs`) MUST use zero third-party dependencies, MUST catch all runtime errors so every invocation writes well-formed JSON / return objects rather than an uncaught traceback, and MUST NOT rely on `assert` statements for any validation check.

### 10.1 Public Library Entry Points

1. **Unified 6-type entry point (`verify_cert_or_tree` in Python, `verifyCertOrTree` in JavaScript)**:
   - Signature: `verify_cert_or_tree(obf, out_expr, width, cert_or_path)` / `verifyCertOrTree(obf, outExpr, width, certOrPath)`.
   - Validates `obf` and `out` are strings, validates `width` is an explicit strict integer (`1 <= width <= MAX_WIDTH`, `[WIDTH_LIMIT]`; omitted/`undefined`/`null`/boolean/non-integer `width` MUST be rejected), loads and parses `cert_or_path` if given as a `.json` / `.json.gz` file path (strict UTF-8 without BOM + lossless JSON integer parsing), verifies `cert` is a plain JSON object, and dispatches on `cert.cert_type` across all six certificate types:
     - `"EQUATIONAL_PROOF_TREE"` $\rightarrow$ Section 9;
     - `"N1_LAYERED_SUBMODULE"` $\rightarrow$ Section 8;
     - `"A6_CARRY_AUTOMATON_POTENTIAL"`, `"RULE1_SYNTACTIC_MINTERM_POLY"`, `"RULE1_ATOM_SIMP_MINTERM_POLY"`, `"RULE2_FALLING_FACTORIAL"` $\rightarrow$ Sections 5–7 (`verify_certificate` / `verifyCertificate`);
     - Any other value (or missing `cert_type`) $\rightarrow$ reject (`ok = false`).
2. **Leaf-only 4-type entry point (`verify_certificate` in Python, `verifyCertificate` in JavaScript)** and **standalone parser helpers**:
   - `verify_certificate(obf, out_expr, width, cert_or_path)` / `verifyCertificate(obf, out, width, cert)` verifies only the four Family 1–3 leaf certificate types (Sections 5–7) and rejects `EQUATIONAL_PROOF_TREE` and `N1_LAYERED_SUBMODULE`.
   - `parse_standalone` / `parseStandalone` (plus `evalConstGraphZ` and `parseJsonLossless` in JavaScript) remain exported public helpers; internal per-family helpers such as `verify_a6_certificate` are not public entry points and do not guarantee exception types when called directly.

### 10.2 CLI Option Parsing Rules

- Supported options: `--obf`, `--out`, `--width`, `--cert`, and `--batch-jsonl`.
- Every option MUST accept both `--flag <value>` (two argv tokens) and `--flag=<value>` (single argv token).
- In `--flag <value>`, `<value>` MUST be consumed unconditionally as the option's argument even when `<value>` starts with `"-"` (for example, `--obf "-x"` or `--batch-jsonl -`).
- Duplicate options, unknown options, missing required options (including omitted `--width` in single-certificate mode), non-integer `--width` (matching `/^[+-]?[0-9]+$/` with digit count `<= MAX_INT_DIGITS`), or combining `--batch-jsonl` with `--obf`/`--out`/`--width`/`--cert` are CLI usage errors and exit with code **`2`**.

### 10.3 Mode 1: Single-Certificate Mode

```bash
node tools/verify_cert_standalone.mjs --obf "<expr1>" --out "<expr2>" --width <int> --cert <path>
```

- `--obf`, `--out`, `--width`, and `--cert` are **all mandatory**.
- `<path>` may be plain UTF-8 JSON (`.json`) or gzip-compressed JSON (`.gz`), decoded strictly as UTF-8 without BOM, and verified via `verify_cert_or_tree` / `verifyCertOrTree` (accepting all six `cert_type` values).
- Prints a single compact JSON line to `stdout`:
  - Valid: `{"ok":true,"error":null}` and exits with code **`0`**.
  - Rejected: `{"ok":false,"error":"<descriptive reason>"}` and exits with code **`1`**.
- Invalid or missing CLI arguments exit with code **`2`**.

### 10.4 Mode 2: Streaming Batch Mode (`--batch-jsonl`)

```bash
node tools/verify_cert_standalone.mjs --batch-jsonl <path_or_dash>
```

- `<path_or_dash>` is `-` (`stdin`), a `.jsonl` path, or a `.jsonl.gz` path.
- **Streaming requirement**: `.jsonl.gz` batch files can exceed 4 GB uncompressed, while individual lines are $\le 10\text{ MB}$. Implementations MUST stream line-by-line and MUST NOT decompress or buffer an entire `.jsonl.gz` file in memory at once.
- Split incoming bytes on `0x0A` (`\n`), stripping an optional trailing `0x0D` (`\r`). Skip lines that are empty after trimming `[ \t\r\n]` (except that a leading UTF-8 BOM `EF BB BF` on a line MUST NOT be trimmed as whitespace and MUST be rejected with `[UTF8_INVALID]`).
- Decode each line strictly as UTF-8 (`[UTF8_INVALID]` on invalid byte sequences) and parse with the strict lossless JSON parser (`[JSON_FLOAT]`, `[INT_DIGITS]`). If UTF-8 decoding, JSON parsing, or object validation fails before a valid `"id"` field (string, integer, or `null`) is extracted, output `"id": null` with `"ok": false` and continue processing subsequent lines.
- Each non-empty input line MUST be a JSON object with:
  - `"id"`: optional identifier (string, integer, or `null`; defaults to `null` if omitted, rejected if any other type; echoed back in output),
  - `"obf"`: LHS expression string,
  - `"out"`: RHS expression string,
  - `"width"`: **mandatory** explicit strict integer bit-width (records omitting `"width"` or providing non-integer `"width"` MUST be rejected for that record),
  - Exactly one of `"cert"` (embedded certificate JSON object) or `"cert_json"` (string containing the serialized certificate JSON, decoded without BOM and parsed with the strict lossless JSON parser). If a batch record contains BOTH `"cert"` and `"cert_json"` as own keys, MUST reject the record with `[BATCH_AMBIGUOUS_CERT]`.
- Verify via `verify_cert_or_tree` / `verifyCertOrTree` (accepting all six `cert_type` values) and write one compact JSON line to `stdout`:
  `{"id":<id>,"ok":<true|false>,"error":<null|string>}`
- Exits with code **`0`** when the stream finishes cleanly; an individual rejected or malformed record reports `"ok": false` on its output line without aborting the stream.
- If the batch byte stream itself is corrupt or unreadable (for example, a gzip decompression failure or trailing non-gzip garbage bytes), the checker MUST exit with a non-zero exit code; which JSONL lines were already emitted prior to detecting the stream error is unspecified, and callers observing a non-zero exit code MUST treat the entire batch invocation as failed.
