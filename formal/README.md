# Lean proofs

Lean 4.29.0 with `Std` only. From the repository root, select the compiler specified in `lean-toolchain` and run the example export check. For a local compiler outside elan, put the Lean 4.29.0 binary directory on `PATH`.

```sh
python3 -B formal/export_example.py --check
cd formal
export LEAN_PATH="$PWD"
lean -o Carry.olean Carry.lean
lean -o Span.olean Span.lean
lean -o Lowering.olean Lowering.lean
lean -o Minimum.olean Minimum.lean
lean -o Split.olean Split.lean
lean -o Suffix.olean Suffix.lean
lean -o Parity.olean Parity.lean
lean -o Shift.olean Shift.lean
lean -o Range.olean Range.lean
lean -o Difference.olean Difference.lean
lean -o Window.olean Window.lean
lean -o Example.olean Example.lean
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
| `Split.lean` | `MBA.Split.enough`, `separates`, `optimal` | Completeness of four concrete inputs for arbitrary coefficients and optimality of four for every positive word width, using Lean's `BitVec` operations. |
| `Suffix.lean` | `MBA.LinearSteps.suffixSpan`, `Projection.liftSpan`, `sufficient`, `optimal` | Local coverage checks followed by inclusion of the linear root projection in the chosen span imply sufficiency. The upper and lower bounds combine when given separating columns. |
| `Window.lean` | `MBA.Window.quotient`, `extract`, `reuse`, `withCarry`, `carryBound`, `projection`, `projectSame` | Decomposition of an unrestricted quotient into termwise quotients and one bounded carry. Carry-free truncation and reuse of a bit at distinct source positions under explicit residue and modular equality hypotheses. |
| `Range.lean` | `MBA.Range.product`, `signBytes`, `highHalves` | An absolute bound excludes signed multiplication overflow. Instances cover sign-extended bytes and arithmetic high halves in 32-bit products. |
| `Difference.lean` | `MBA.Range.signedProduct`, `productDifference` | Tight signed endpoints prove that subtracting two products of arithmetic high halves fits in 32 bits. |
| `Shift.lean` | `MBA.Shift.padding`, `noncausal`, `window`, `highPart`, `recover`, `complete` | Bit access and padding, impossibility of first-bit online output for an in-range positive shift, a prefix bound, high-mask subtraction and sparse indicator tests over arbitrary listed monomials. |
| `Parity.lean` | `MBA.Parity.identity` | Manual proof of the mathematical identity corresponding to the unresolved public polynomial candidate, at every positive width. The automated pipeline still reports unknown. |
| `Example.lean` | `MBA.Demo.certified` | The explicitly listed four-bit transition table extracted from the example JSON satisfies the scalar zero identity on all streams. |

The natural-number layer index is the number of remaining bits. A run reads that many letters of a total input stream. Natural representatives are reduced modulo powers of two. A constant letter witnesses a nonempty alphabet. The table checker permits extra states and checks closure and the terminal zero layer explicitly.

The Lean kernel checks the theorem about the emitted table. It does not check `export_example.py`, the parser, derivation of atoms from syntax, the JSON checkers, diagonalization, pivot selection, or the end-to-end CLI. The signed arithmetic result starts with digit streams. Connecting these streams to generated atom derivations and minimizing states are separate obligations. The matrix proof in the paper supplies the premises of the abstract optimality theorem. The formalization of the suffix method assumes linearity and local span containments, and works with the full padded state space. The finite-list construction for the polynomial invariant is proved in the paper. The correspondence between the expression strings and the theorem in `Parity.lean` is manual.

The expected audit uses only the standard axioms `propext`, `Quot.sound` and, for some arithmetic arguments, `Classical.choice`. No proof relies on `sorryAx` or native evaluation.

The separate whole-function audit in `experiments/programs/typed.py` generates concrete bit-vector queries. Lean 4.29.0 can use native evaluation in `bv_decide`. Its per-query axiom reports are distinct from these general theorems. No formal claim here covers program extraction or the new producer and checkers.
