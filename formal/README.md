# Lean proofs

Lean 4.29.0 with `Std` only. From the repository root, select the compiler specified in `lean-toolchain` and run the example export check. For a local compiler outside elan, put the Lean 4.29.0 binary directory on `PATH`.

```sh
python3 -B formal/export_example.py --check
cd formal
export LEAN_PATH="$PWD"
for unit in Carry Span Lowering Minimum Shared Split Suffix Parity Shift Window Range Difference Columns Finite Barrel Rounding Diagram Word Observation ShiftBounds PathBounds Rotation Signedness Exact Residual Product Local Example; do
    lean -o "$unit.olean" "$unit.lean" || exit 1
done
lean Audit.lean
```

| File | Declaration | Scope |
|---|---|---|
| `Carry.lean` | `MBA.Machine.zero_iff`, `uniqueAt` | Necessary and sufficient scalar equations for a deterministic layered machine with an offset. Uniqueness is on reachable states. |
| `Carry.lean` | `MBA.Machine.checkSound` | A Boolean table checker implies the zero identity if the supplied finite letter list is exhaustive. |
| `Carry.lean` | `MBA.Machine.edge_iff` | Testing one reaching prefix per state followed by every letter and constant padding suffices for the scalar equality. |
| `Lowering.lean` | `MBA.Lowering.correct`, `compile` | Turning an affine sum of arbitrary digit streams with signed integer coefficients into a bit stream gives the correct residue. Both exact and reduced next carries are covered. |
| `Span.lean` | `MBA.LinearSteps.mapSpan`, `zero_iff` | Propagation through linear substitutions and existence of a vanishing residual invariant. The theorem uses a predicate for generators without claiming they are finite. |
| `Minimum.lean` | `MBA.Evaluation.minimum` | At least k points are needed if the proposed k suffice and their separating columns evaluate to the scaled identity. All alternative test lists are quantified over. |
| `Minimum.lean` | `MBA.Evaluation.forced`, `hitBounds` | Separators vanishing outside a label force a minimum number of points with that label in every complete set. Applying this to both labels also gives the upper bound. |
| `Minimum.lean` | `MBA.Evaluation.sharedLower` | Two evaluations force lower bounds in complementary parts of the test domain. Their sum bounds any suite complete separately for both. |
| `Shared.lean` | `MBA.Shared.separateLeft`, `separateRight`, `shared`, `joint`, `gaps` | With modulus 2m and m at least four, the two individual minima are m+1. The shared minimum is 2m-2 and the joint minimum is 2m. The example allows independent replacement values at all marked points. |
| `Split.lean` | `MBA.Split.enough`, `separates`, `optimal` | Completeness of four concrete inputs for arbitrary coefficients and optimality of four for every positive word width, using Lean's `BitVec` operations. |
| `Suffix.lean` | `MBA.LinearSteps.suffixSpan`, `Projection.liftSpan`, `sufficient`, `optimal` | Local coverage checks followed by inclusion of the linear root projection in the chosen span imply sufficiency. The upper and lower bounds combine when given separating columns. |
| `Window.lean` | `MBA.Window.quotient`, `extract`, `reuse`, `withCarry`, `carryBound`, `projection`, `projectSame` | Decomposition of an unrestricted quotient into termwise quotients and one bounded carry. Carry-free truncation and reuse of a bit at distinct source positions under explicit residue and modular equality hypotheses. |
| `Range.lean` | `MBA.Range.product`, `signBytes`, `highHalves` | An absolute bound excludes signed multiplication overflow. Instances cover sign-extended bytes and arithmetic high halves in 32-bit products. |
| `Difference.lean` | `MBA.Range.signedProduct`, `productDifference` | Tight signed endpoints prove that subtracting two products of arithmetic high halves fits in 32 bits. |
| `Shift.lean` | `MBA.Shift.padding`, `noncausal`, `window`, `highPart`, `recover`, `complete` | Bit access and padding, impossibility of first-bit online output for an in-range positive shift, a prefix bound, high-mask subtraction and sparse indicator tests over arbitrary listed monomials. |
| `Parity.lean` | `MBA.Parity.identity` | Manual proof of the mathematical identity corresponding to the unresolved public polynomial candidate, at every positive width. The automated pipeline still reports unknown. |
| `Columns.lean` | `View.equal`, `U.nneg` | Equality of computed bit columns, unsigned bounds, masks and representative algebraic facts for integer operations. |
| `Finite.lean` | `block`, `join` | Kernel-evaluated blocks of finite input words and composition of their coverage. |
| `Barrel.lean` | `exactStages`, `runtime`, `domain`, `selected`, `masked`, `halfEq`, `residuals` | Guarded comparison, distinct residual functions for equality of word halves, staged runtime shifts, preserved legal counts and selection of live arms. |
| `Rounding.lean` | `halfProduct`, `roundedHalfProduct` | Overflow bounds for high halves and rounding. |
| `Diagram.lean` | `step`, `guarded` | Span propagation on a supplied diagram with a guard. |
| `Word.lean` | `signedness`, `lowAgreement`, `lowProduct` | Exact sign test for a legal count, low bits in common and modular multiplication under truncation. |
| `Observation.lean` | `lift`, `product`, `fiber`, `powerAdjust` | Lifting an old span, correcting the last coordinate and the kernel of scaling by a power of two. The caller supplies the equation and a residual generator. |
| `ShiftBounds.lean` | `low`, `least`, `opposite` | Low-bit agreement under a count bound, the most negative word, and coupled legality of opposite counts. |
| `PathBounds.lean` | `rejoin`, `bitTest`, `carryOK` | Rejoining exits, single-bit tests and definedness conditions used by the acyclic proofs. |
| `Rotation.lean` | `pairRight`, `pairLeft`, `funnelRight`, `funnelLeft`, `orbit`, `classes` | Two shifts implementing a rotation, its bits and periods, and concrete 32- and 64-bit count facts. The diagram lower bound is a paper proof. |
| `Signedness.lean` | `diffBit`, `afterLeft`, `field`, `masked`, `maskedLow`, `keepLSB`, `zeroPad` | Sign fill under a later left shift, the rare field condition, arbitrary masks after XOR and preservation of low bits. |
| `Exact.lean` | `recoverMask`, `recoverSigned`, `exactIff`, `combined`, `union` | The discarded-bit test for an exact shift and the effect of combining it with sign fill in a poison-monotone continuation. |
| `Residual.lean` | `delta`, `cover`, `Guard.maps`, `Guard.fixes`, `Guard.sameRows` | Shared differences on residual subtrees, coverage of the row module and retraction onto a nonempty guard. |
| `Product.lean` | `bound`, `unsigned`, `signed`, `upperSign`, `upperDifference`, `swapByte`, `funnelByte` | Products of zero extensions, safe operand widths, the upper-half sign test and byte-level examples. |
| `Local.lean` | `realize`, `transfer`, `shortCount`, `cofactor` | A shared fresh value for each omitted instruction, coverage of both pass and fail classes, shortening the count under a full legality test, and differencing under a common guard. |
| `Example.lean` | `MBA.Demo.certified` | The explicitly listed four-bit transition table extracted from the example JSON satisfies the scalar zero identity on all streams. |

The natural-number layer index is the number of remaining bits. A run reads that many letters of a total input stream. Natural representatives are reduced modulo powers of two. A constant letter witnesses a nonempty alphabet. The table checker permits extra states and checks closure and the terminal zero layer explicitly.

The Lean kernel checks the theorem about the emitted table. It does not check `export_example.py`, the parser, derivation of atoms from syntax, the JSON checkers, diagonalization, pivot selection, or the end-to-end CLI. The signed arithmetic result starts with digit streams. Connecting these streams to generated atom derivations and minimizing states are separate obligations. The matrix proof in the paper supplies the premises of the abstract optimality theorem. The formalization of the suffix method assumes linearity and local span containments, and works with the full padded state space. The finite-list construction for the polynomial invariant is proved in the paper. The correspondence between the expression strings and the theorem in `Parity.lean` is manual.

The 177 dependency queries in `Audit.lean` cover the general library and the example. The expected audit uses only the standard axioms `propext`, `Quot.sound` and, for some arithmetic arguments, `Classical.choice`. No proof in this library relies on `sorryAx` or native evaluation.

## Generated theorems

The [program experiments](../experiments/programs/README.md) generate additional theorems from named computations. The original `bv_decide` runs can use native evaluation. Their dependency reports are separate from `Audit.lean`. In the post-hoc kernel checks, the statement up to `:= by` must match its recorded counterpart, and `#print axioms` must pass the whitelist above. The comparisons in `checks/path-kernel.csv` consume lowered goals. In those records `flags=0` means the guards have already become data in the translation.

- `kernel.py`, `word_replay.py` and `path_word.py` cover selected earlier statements.
- `kernel_increment.py` proves each additional scalar congruence on VI, VII and the suite. The source minimum and the matrix calculations are separate premises.
- `path_kernel.py` checks the six VII and three suite acyclic word comparisons with case-specific proof terms. `confirm_hints.py` supplies the additional cases from sample I. `locked_hints.py` handles the subsequent J/K transformations and the wider product.
- `control_kernel.py` and `control_hints.py` replay J/K signedness comparisons. For a failing control the statement checks a concrete difference or loss of definedness. The follow-up keeps those witness values. These statements do not imply the sampling law, model counts, or minimum-set calculations.
- `lift_replay.py` reruns the full triangular conjunction on the same enlarged points. Its SAT timeouts stay recorded.

No claim of end-to-end formal verification extends to the extractor, serializers, search procedures or standalone consumers. General lemmas and generated instances have different scope. Instructions for regenerating the latter require the original public programs because no third-party bodies or generated instance files are bundled.
