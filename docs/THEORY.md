# Mathematical Theory: Layered Carry Mealy Automata and Modulo-$2^{w-i}$ Potential Equivalence

This document gives the mathematical definitions, theorem statements, proofs, and completeness boundaries of the layered carry-automaton equivalence decision procedure (Stage 1 of the equivalence prover). Completeness is stated over the semantic class with arbitrary top-level ring coefficients and bounded inner carries inside bitwise operators, rather than a purely syntactic linear grammar.

---

## 1. Semantics and Basic Notation

Fix a bitwidth $w \ge 1$, modulus $M = 2^w$, and residue ring $\mathcal{R}_w = \mathbb{Z}/2^w\mathbb{Z}$. Let there be $t \ge 0$ active input streams (program variables or shared abstracted subterms), written $\mathbf{x} = (x_1, \dots, x_t) \in \mathcal{R}_w^t$.

- At bit layer $i$ ($i = 0$ for the least-significant bit and $i = w - 1$ for the most-significant bit), the input bit-slice symbol is $\sigma_i = (x_{1,i}, \dots, x_{t,i}) \in \Sigma := \{0,1\}^t$, where $x_{k,i} = \lfloor x_k / 2^i \rfloor \bmod 2$.
- Each input tuple $\mathbf{x} \in \mathcal{R}_w^t$ is in bijection with a length-$w$ word $\sigma = (\sigma_0, \sigma_1, \dots, \sigma_{w-1}) \in \Sigma^w$.
- All arithmetic and bitwise operations are interpreted in the $w$-bit unsigned (equivalently two's-complement) modular ring $\mathcal{R}_w$; right shift, when referenced as an out-of-fragment operator, denotes logical right shift.

---

## 2. Two Internal Representations

### 2.1 Bit-Automaton Form (Layered Deterministic Mealy Machine)

A layered deterministic Mealy machine of bitwidth $w$ over $t$ input streams is a tuple

$$B = \big(w,\, t,\, (Q_i)_{i=0}^{w},\, q_0,\, (\delta_i, b_i)_{i=0}^{w-1}\big),$$

where:
- $Q_0 = \{q_0\}$, $Q_w = \{\bot\}$, and each layer state set $Q_i$ is finite;
- $\delta_i : Q_i \times \Sigma \to Q_{i+1}$ is the deterministic layer-$i$ transition function;
- $b_i : Q_i \times \Sigma \to \{0,1\}$ is the single-bit layer-$i$ output function.

Given an input word $\sigma = (\sigma_0, \dots, \sigma_{w-1}) \in \Sigma^w$ executing along $q_{i+1} = \delta_i(q_i, \sigma_i)$, its modular value is

$$\llbracket B \rrbracket(\sigma) := \sum_{i=0}^{w-1} 2^i \, b_i(q_i, \sigma_i) \in \mathcal{R}_w.$$

An input variable $x_k$ is a single-state machine at every layer with $b_i(q_0, \sigma) = \sigma^{(k)}$; a constant $K \in \mathcal{R}_w$ is a single-state machine at every layer with layer-dependent output $b_i(q_0, \sigma) = \lfloor K / 2^i \rfloor \bmod 2$. Bitwise operators (`&`, `|`, `^`, `~`) form synchronous products with bit-level Boolean combinations on bit-automata and merge states with identical outputs and identical layer-$(i+1)$ successors backwards from layer $w - 1$ down to layer $0$ via Myhill-Nerode backward signatures (denoting by $Q_i^{\min}$ the minimized layer-$i$ state set).

### 2.2 Weighted Linear Form

A weighted form at bitwidth $w$ is a pair

$$W = \Big(K,\; \{(c_j, B_j)\}_{j=1}^{m}\Big), \qquad K, c_j \in \mathcal{R}_w,$$

where each $B_j$ is a bit-automaton atom, with modular semantics

$$\llbracket W \rrbracket(\sigma) := K + \sum_{j=1}^{m} c_j \, \llbracket B_j \rrbracket(\sigma) \pmod{2^w}.$$

Ring addition (`+`), subtraction (`-`), negation (unary `-`), multiplication by a constant (`c * W`), constant left shift (`W << s`, equivalent to multiplication by $2^s \bmod 2^w$, yielding $0$ when $s \ge w$), and bitwise complement (`~W`, equivalent to $-W - 1 \pmod{2^w}$) are exact linear operations on weighted forms that introduce zero additional automaton states.

---

## 3. Carry Determinization from Weighted Form to Bit-Automaton Form and State Bounds

Whenever a weighted form $W = (K, \{(c_j, B_j)\}_{j=1}^m)$ appears directly beneath a binary bitwise operator (`&`, `|`, `^`), it is determinized into a single bit-automaton atom.

### 3.1 Signed Representatives and Common Power-of-Two Extraction

1. For each coefficient $c_j \in \mathcal{R}_w$, choose its unique signed representative $\tilde{c}_j \in (-2^{w-1}, 2^{w-1}]$ satisfying $\tilde{c}_j \equiv c_j \pmod{2^w}$.
2. Expand the constant offset $K \in [0, 2^w - 1]$ in binary as $K = \sum_{i=0}^{w-1} 2^i k_i$ with $k_i \in \{0,1\}$, and add $k_i$ directly at layer $i$ rather than loading $K$ into the initial carry; thus an arbitrary $w$-bit constant $K$ increases the integer carry range by at most $1$.
3. If all nonzero $\tilde{c}_j$ share a common power-of-two factor $2^s$ ($s \ge 1$), then $\sum_j \tilde{c}_j \llbracket B_j \rrbracket \equiv 2^s \sum_j (\tilde{c}_j / 2^s) \llbracket B_j \rrbracket \pmod{2^w}$: the lowest $s$ output bits depend only on $k_0, \dots, k_{s-1}$ (single state), while the upper $w - s$ bits are determinized over the reduced coefficients $\tilde{c}_j / 2^s$ at width $w - s$ and shifted left by $s$ bits.

### 3.2 Carry Transitions and Soundness of Modulo-$2^{w-i}$ Reduction

Let $q = (q_1, \dots, q_m) \in \prod_{j=1}^m Q_{j,i}$ denote the product state of the operand atoms at layer $i$. Define a determinized layer-$i$ state as $(q, C)$ with carry residue $C \in \mathbb{Z}/2^{w-i}\mathbb{Z}$ and initial state $(q_0, 0)$. Upon reading $\sigma \in \Sigma$ at layer $i$:

$$\mathrm{total}_i := C + k_i + \sum_{j=1}^{m} \tilde{c}_j \, b_{j,i}(q_j, \sigma) \in \mathbb{Z},$$
$$b_i\big((q, C), \sigma\big) := \mathrm{total}_i \bmod 2 \in \{0,1\},$$
$$C' := \lfloor \mathrm{total}_i / 2 \rfloor \bmod 2^{w-i-1} \in \mathbb{Z}/2^{w-i-1}\mathbb{Z},$$
$$\delta_i\big((q, C), \sigma\big) := \big(\delta_i^{\mathrm{prod}}(q, \sigma),\, C'\big) \quad (i < w-1), \qquad \delta_{w-1}(\cdot, \cdot) = \bot.$$

**Lemma 1 (Carry congruence modulo $2^{w-i}$).** *Let $C_1, C_2 \in \mathbb{Z}$ satisfy $C_1 \equiv C_2 \pmod{2^{w-i}}$ for some $0 \le i < w$. Starting from the same atom product state $q$ at layer $i$, the configurations $(q, C_1)$ and $(q, C_2)$ emit identical output bit sequences over all remaining input suffixes in $\Sigma^{w-i}$.*

*Proof.* Write $C_2 = C_1 + r \cdot 2^{w-i}$ for $r \in \mathbb{Z}$, and set $s = k_i + \sum_j \tilde{c}_j b_{j,i}(q_j, \sigma)$. Then $(C_2 + s) - (C_1 + s) = r \cdot 2^{w-i}$. Because $w - i \ge 1$, $(C_2 + s) \equiv (C_1 + s) \pmod{2}$, so both configurations emit the same bit at layer $i$; moreover,

$$\lfloor (C_2 + s)/2 \rfloor = \lfloor (C_1 + s)/2 \rfloor + r \cdot 2^{w-i-1} \equiv \lfloor (C_1 + s)/2 \rfloor \pmod{2^{w-i-1}}.$$

Induction on $i$ up to $w - 1$ shows that all remaining output bits at layers $i, \dots, w - 1$ coincide. Reducing the carry modulo $2^{w-i}$ therefore preserves exact $w$-bit modular semantics at every layer. $\square$

### 3.3 Exact Upper Bound on Inner Carry States and Large Inner Multipliers

Set $L = \sum_{\tilde{c}_j < 0} \tilde{c}_j \le 0$ and $U = 1 + \sum_{\tilde{c}_j > 0} \tilde{c}_j \ge 1$ (or $U = \sum_{\tilde{c}_j > 0} \tilde{c}_j$ when $K = 0$).

**Proposition 2 (Inner carry state bound).** *On unreduced integer carries, every layer $i \in \{0, \dots, w-1\}$ satisfies $L \le C_i^{\mathrm{int}} \le U - 1$. After reduction modulo $2^{w-i}$, the number of distinct reachable carry values at layer $i$ satisfies*

$$|\mathcal{C}_i| \le \min\big(2^i,\; 2^{w-i},\; U - L\big) \le \min\Big(2^i,\; 2^{w-i},\; 1 + \sum_{j=1}^m |\tilde{c}_j|\Big).$$

*Proof.* By induction on $i$: $C_0^{\mathrm{int}} = 0 \in [L, U-1]$; if $C_i^{\mathrm{int}} \in [L, U-1]$, then $k_i + \sum_j \tilde{c}_j b_{j,i} \in [L, U]$ gives $2L \le \mathrm{total}_i \le 2U - 1$, whence $\lfloor \mathrm{total}_i / 2 \rfloor \in [L, U-1]$. Furthermore, only $i$ weighted bit steps precede layer $i$, while the residue ring $\mathbb{Z}/2^{w-i}\mathbb{Z}$ has $2^{w-i}$ elements; for a single 1-bit input stream, layer $i$ reaches at most $\min(2^i, 2^{w-i}, U - L)$ carry values. $\square$

**Corollary (Boundary for large inner odd multipliers).** For small negative multipliers such as $\tilde{c} \in \{-1, -2\}$, signed representatives keep $U - L \le 3$, well below any state cap. Conversely, if an uncanceled large odd 64-bit multiplier occurs *inside* a bitwise operator (for example `(c * x) & y` for a large odd $c$), then $U - L = c + 1$ and the reachable carry count at layer $i = 32$ can reach $\min(2^{32}, c)$, exceeding practical per-layer state caps (such as $4096$). Carry determinization is therefore complete for *bounded inner carries* rather than arbitrary large inner odd multipliers.

---

## 4. Main Theorem: Backward Potential Equivalence for Arbitrary Top-Level Coefficients

Given an expression pair $(e_1, e_2)$, express their difference $F = e_1 - e_2$ in weighted form as

$$F(\sigma) \equiv K + \sum_{j=1}^{m} c_j \, \llbracket B_j \rrbracket(\sigma) \pmod{2^w},$$

where the top-level coefficients $K, c_1, \dots, c_m \in \mathcal{R}_w$ are **completely arbitrary** (no carry determinization is applied to the top-level sum) and $B_1, \dots, B_m$ are compiled bit-automaton atoms.

Let $P$ be the synchronous deterministic product machine of $B_1, \dots, B_m$ (in implementation, only multi-state atoms enter the product tuple while stateless 1-state atoms contribute directly to the transition weight). Let $R_i$ denote the set of layer-$i$ product states reachable forward from $q_0$ ($R_0 = \{q_0\}$, $R_{i+1} = \{\delta_i(q, \sigma) : q \in R_i,\, \sigma \in \Sigma\}$, and $R_w = \{\bot\}$). Define the layer-$i$ scalar transition weight

$$g_i(q, \sigma) := \sum_{j=1}^{m} c_j \, b_{j,i}(q_j, \sigma) \pmod{2^{w-i}}.$$

For each layer $i \in \{0, \dots, w\}$, reachable state $q \in R_i$, and suffix $s = (\sigma_i, \dots, \sigma_{w-1}) \in \Sigma^{w-i}$, define the suffix weighted value

$$W_i(q, s) := \sum_{r=i}^{w-1} 2^{r-i} \, g_r(q_r, \sigma_r) \pmod{2^{w-i}},$$

where $q_i = q$, $q_{r+1} = \delta_r(q_r, \sigma_r)$, and $W_w(\bot, \varepsilon) = 0 \in \mathbb{Z}/1\mathbb{Z}$. Then $F(\sigma) \equiv K + W_0(q_0, \sigma) \pmod{2^w}$, and for all $0 \le i < w$, $\sigma \in \Sigma$, and $s' \in \Sigma^{w-i-1}$,

$$W_i(q, \sigma s') \equiv g_i(q, \sigma) + 2 \cdot W_{i+1}\big(\delta_i(q, \sigma), s'\big) \pmod{2^{w-i}}. \tag{1}$$

**Lemma 3 (Power-of-two ideal cancellation).** *For all integers $A, B \in \mathbb{Z}$ and every integer $n \ge 1$, $2A \equiv 2B \pmod{2^n}$ if and only if $A \equiv B \pmod{2^{n-1}}$.*

*Proof.* $2^n \mid 2(A - B)$ if and only if $2^{n-1} \mid (A - B)$. $\square$

**Theorem 4 (Soundness and completeness of the backward potential recurrence).** *Suppose $(e_1, e_2)$ triggers no out-of-fragment subterm abstraction (every inner node lies in the fragment and all atom and product state counts and stream counts stay within configured caps), so that $P$ is a deterministic product machine over the independent input alphabet $\Sigma = \{0,1\}^t$ with forward-reachable state sets $(R_i)_{i=0}^{w}$. Then the following two statements are equivalent:*

1. *For all $\mathbf{x} \in \mathcal{R}_w^t$, $e_1(\mathbf{x}) \equiv e_2(\mathbf{x}) \pmod{2^w}$.*
2. *There exists a family of potential functions $U_i : R_i \to \mathbb{Z}/2^{w-i}\mathbb{Z}$ ($i = w, w-1, \dots, 0$) satisfying the boundary condition $U_w(\bot) = 0$, the backward recurrence*

$$\forall i \in \{0,\dots,w-1\},\; \forall q \in R_i,\; \forall \sigma \in \Sigma:\quad g_i(q, \sigma) + 2 \cdot U_{i+1}\big(\delta_i(q, \sigma)\big) \equiv U_i(q) \pmod{2^{w-i}}, \tag{2}$$

*and the root cancellation condition $K + U_0(q_0) \equiv 0 \pmod{2^w}$ (equivalently $U_0(q_0) \equiv -K \pmod{2^w}$).*

*When these conditions hold, $U$ is unique on $R_i$, constitutes a linear-time checkable equivalence certificate, and is computed in $O\!\big(\sum_{i=0}^{w-1} |R_i| \cdot |\Sigma|\big)$ word operations independent of the numeric magnitude of the top-level coefficients $K, c_j$.*

*Proof.* We prove by backward induction on $i = w, w-1, \dots, 0$ the local statement $\mathcal{P}(i)$: for every $q \in R_i$, the map $s \mapsto W_i(q, s)$ is constant over $s \in \Sigma^{w-i}$ if and only if there exists a potential family $U$ satisfying (2) on $q$ and its reachable successor subgraph; furthermore, whenever such $U$ exists, $W_i(q, s) \equiv U_i(q) \pmod{2^{w-i}}$ for all $s \in \Sigma^{w-i}$.

- **Base case ($i = w$):** $\Sigma^0 = \{\varepsilon\}$ and $W_w(\bot, \varepsilon) = 0 \equiv U_w(\bot) \pmod{1}$.
- **Inductive step ($i + 1 \implies i$):**
  - *Sufficiency ($\Leftarrow$):* Suppose $U$ satisfies (2) on $q$ and its reachable successor subgraph. For any $\sigma \in \Sigma$ and $s' \in \Sigma^{w-i-1}$, the induction hypothesis at $\delta_i(q, \sigma) \in R_{i+1}$ gives $W_{i+1}(\delta_i(q, \sigma), s') \equiv U_{i+1}(\delta_i(q, \sigma)) \pmod{2^{w-i-1}}$. Multiplying both sides by $2$ yields
    $$2 W_{i+1}\big(\delta_i(q, \sigma), s'\big) \equiv 2 U_{i+1}\big(\delta_i(q, \sigma)\big) \pmod{2^{w-i}}.$$
    Substituting into (1) and applying (2) gives $W_i(q, \sigma s') \equiv U_i(q) \pmod{2^{w-i}}$, independent of $\sigma$ and $s'$.
  - *Necessity ($\Rightarrow$):* Suppose there exists a constant $C \in \mathbb{Z}/2^{w-i}\mathbb{Z}$ such that $W_i(q, s) \equiv C \pmod{2^{w-i}}$ for all $s \in \Sigma^{w-i}$. For any $\sigma \in \Sigma$ and any two suffixes $s_1', s_2' \in \Sigma^{w-i-1}$, equation (1) yields
    $$g_i(q, \sigma) + 2 W_{i+1}\big(\delta_i(q, \sigma), s_1'\big) \equiv C \equiv g_i(q, \sigma) + 2 W_{i+1}\big(\delta_i(q, \sigma), s_2'\big) \pmod{2^{w-i}}.$$
    Subtracting $g_i(q, \sigma)$ and applying Lemma 3 gives $W_{i+1}(\delta_i(q, \sigma), s_1') \equiv W_{i+1}(\delta_i(q, \sigma), s_2') \pmod{2^{w-i-1}}$. Thus $W_{i+1}(\delta_i(q, \sigma), \cdot)$ is constant on $\Sigma^{w-i-1}$ for every $\sigma \in \Sigma$. By the induction hypothesis, $U_{i+1}(\delta_i(q, \sigma))$ exists and equals that constant; substituting back into (1) shows $g_i(q, \sigma) + 2 U_{i+1}(\delta_i(q, \sigma)) \equiv C \pmod{2^{w-i}}$ for every $\sigma \in \Sigma$. Setting $U_i(q) := C$ completes the inductive step.

Applying $\mathcal{P}(0)$ to $q_0 \in R_0$: since $R_i$ is the set of states reachable from $q_0$, the reachable successor subgraph of $q_0$ is $\bigcup_{i=0}^{w} R_i$. Hence $F(\sigma) \equiv K + W_0(q_0, \sigma) \equiv 0 \pmod{2^w}$ for all $\sigma \in \Sigma^w$ if and only if $W_0(q_0, \cdot)$ is identically $-K \pmod{2^w}$, which holds if and only if $U$ exists satisfying (2) across all $R_i$ with $K + U_0(q_0) \equiv 0 \pmod{2^w}$. $\square$

---

## 5. Deterministic Counterexample Construction and One-Sided Soundness under Abstraction

**Theorem 5 (Deterministic $O(w)$ counterexample construction).** *Under the unabstracted hypotheses of Theorem 4, whenever the backward potential check fails, a concrete counterexample $\mathbf{x}^* \in \mathcal{R}_w^t$ with $e_1(\mathbf{x}^*) \not\equiv e_2(\mathbf{x}^*) \pmod{2^w}$ is constructed in $O(w)$ steps:*

1. **Non-zero root residual:** *If $U$ exists on all $R_i$ but $K + U_0(q_0) \not\equiv 0 \pmod{2^w}$, then every input $\mathbf{x} \in \mathcal{R}_w^t$ (in particular $\mathbf{x}^* = \mathbf{0}$) satisfies $F(\mathbf{x}^*) \equiv K + U_0(q_0) \not\equiv 0 \pmod{2^w}$.*
2. **Intra-layer conflict:** *Let $i \in \{0, \dots, w-1\}$ be the highest layer (the first layer encountered in the backward pass from $w - 1$ down to $0$) at which recurrence (2) fails for some reachable $q \in R_i$, so that $U_{i+1}$ is already well-defined on $R_{i+1}$ and there exist $\sigma_a, \sigma_b \in \Sigma$ with*
   $$v_a := g_i(q, \sigma_a) + 2 U_{i+1}\big(\delta_i(q, \sigma_a)\big) \not\equiv g_i(q, \sigma_b) + 2 U_{i+1}\big(\delta_i(q, \sigma_b)\big) =: v_b \pmod{2^{w-i}}.$$
   *Choose a shortest prefix $p = (\sigma_0, \dots, \sigma_{i-1}) \in \Sigma^i$ reaching $(i, q)$ from $(0, q_0)$ (via stored parent pointers) and the all-zero suffix $s' = (0, \dots, 0) \in \Sigma^{w-i-1}$, forming $\mathbf{x}^{(a)} = p \cdot \sigma_a \cdot s'$ and $\mathbf{x}^{(b)} = p \cdot \sigma_b \cdot s'$. Because $\mathbf{x}^{(a)}$ and $\mathbf{x}^{(b)}$ traverse the exact same states and transition weights on layers $0, \dots, i-1$ and their suffix contributions above layer $i$ equal $U_{i+1}(\delta_i(q, \sigma_a))$ and $U_{i+1}(\delta_i(q, \sigma_b))$ modulo $2^{w-i-1}$, their difference satisfies*
   $$F\big(\mathbf{x}^{(a)}\big) - F\big(\mathbf{x}^{(b)}\big) \equiv 2^i (v_a - v_b) \pmod{2^w}.$$
   *Since $v_a \not\equiv v_b \pmod{2^{w-i}}$, $2^i(v_a - v_b) \not\equiv 0 \pmod{2^w}$, so $F(\mathbf{x}^{(a)}) \not\equiv F(\mathbf{x}^{(b)}) \pmod{2^w}$. Consequently, at least one of $\mathbf{x}^{(a)}, \mathbf{x}^{(b)}$ satisfies $F(\mathbf{x}^*) \not\equiv 0 \pmod{2^w}$.* $\square$

**Proposition 6 (One-sided soundness under shared subterm abstraction).** *When an uncertified comparison baseline replaces identical out-of-fragment subterms (such as variable products inside bitwise operators, right shifts, rotations, division/remainder, or subtrees exceeding the state cap) on both sides by fresh unconstrained input streams $\mathbf{z} = (z_1, \dots, z_r)$ to form $(\tilde{e}_1(\mathbf{x}, \mathbf{z}), \tilde{e}_2(\mathbf{x}, \mathbf{z}))$, only the sufficiency direction of Theorem 4 transfers to $(e_1, e_2)$: if $\forall (\mathbf{x}, \mathbf{z}) \in \mathcal{R}_w^{t+r},\; \tilde{e}_1(\mathbf{x}, \mathbf{z}) \equiv \tilde{e}_2(\mathbf{x}, \mathbf{z}) \pmod{2^w}$, universal instantiation with $z_k = h_k(\mathbf{x})$ implies $\forall \mathbf{x} \in \mathcal{R}_w^t,\; e_1(\mathbf{x}) \equiv e_2(\mathbf{x}) \pmod{2^w}$. Conversely, a potential conflict in $(\mathbf{x}, \mathbf{z})$ may lie outside the actual image of $(h_1(\mathbf{x}), \dots, h_r(\mathbf{x}))$ and therefore does not imply $e_1 \not\equiv e_2$; every candidate counterexample must be projected back to $\mathbf{x}$ and confirmed by direct modular evaluation of $(e_1(\mathbf{x}), e_2(\mathbf{x}))$, returning `UNKNOWN` whenever direct evaluation yields equality. (In certified Stage 1, subterm abstraction is disabled altogether.)*

---

## 6. Exact Specialization to Prior Methods

1. **Stateless 1-bit linear MBA (Zhou et al., 2007; SiMBA, 2022):** When every atom $B_j$ is a pure bitwise Boolean function without constant masks or inner arithmetic, $|R_i| = 1$ and $g_i(q_0, \sigma) = g(\sigma)$ is independent of $i$. Recurrence (2) holds if and only if $g(\sigma)$ takes a single constant value $c$ across all $\sigma \in \{0,1\}^t$ and $K + (2^w - 1)c \equiv 0 \pmod{2^w}$, recovering the classical 1-bit truth-table criterion.
2. **Stateless semi-linear MBA (MSiMBA, 2024):** When atoms include constant bitmasks without inner carries, $|R_i| = 1$ while $g_i(q_0, \sigma)$ varies with $i$. Recurrence (2) requires each layer $g_i(q_0, \sigma)$ to be independent of $\sigma$ modulo $2^{w-i}$ (say $u_i$) with $K + \sum_{i=0}^{w-1} 2^i u_i \equiv 0 \pmod{2^w}$, matching per-bit $\{0, 2^i\}^t$ evaluation.
3. **Shared ROBDD bit-blasting:** Each minimized layered Mealy atom $B$ corresponds to a $w$-output shared ROBDD under an LSB-ascending interleaved variable order. Both representations decide the bounded-inner-carry class when top-level coefficients are small, whereas the weighted outer form and Theorem 4's modulo-$2^{w-i}$ potential recurrence absorb arbitrary 64-bit top-level coefficients $|c_j| > 2^{16}$ into scalar transition weights without bit-blasting the outer sum.
