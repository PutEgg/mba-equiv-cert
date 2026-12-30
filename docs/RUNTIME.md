# Certificates for runtime shifts

Read this with the [paper](../paper/main.pdf) and the
[public program experiments](../experiments/programs/README.md).
These consumers replay a proof on a supplied computation. Establishing
which computation came from a program is a separate translation check.

## An example from start to finish

From the checkout root, with CPython 3.11 and Node.js 22 on the path, run

```sh
d=$(mktemp -d)
python3 -B -m experiments.shift_example --width 64 --bundle > "$d/shift.jsonl"
python3 -O -B tools/verify_trace.py < "$d/shift.jsonl"
node tools/verify_trace.mjs < "$d/shift.jsonl"
```

Both consumers return the following seven mathematical results. They may
visit different numbers of nodes or make different numbers of calls.

| Quantity | Value | Meaning |
|---|---:|---|
| `k` | 4 | Minimum number of actual inputs deciding all affine identities on the source trace |
| `log_card` | 256 | Base-two log size of the source row module |
| `word` | 5 | Minimum after adding the changed shift's value |
| `flag` | 5 | Minimum after adding the bit for a bad return or loss of definedness |
| `low` | 0 | Fewest failures in any minimum source set |
| `hits` | 0 | Failures in the supplied minimum source set |
| `high` | 4 | Most failures in any minimum source set |

Here a legal nonzero count and a negative input give a different return.
The four inputs `(0,0)`, `(1,0)`, `(0,1)`, `(1,1)` miss every difference.
The input `(2^63,63)` gives 1 and `2^64-1`. A complete source set can miss
failures because the changed value is outside the original dictionary.
The interval is a statement about the choice of basis. It assigns no
probabilities to inputs or bases.

## The common word language

One UTF-8 JSON object per line. Use unique keys and exact small integers
for widths and indices. Write all word constants, coordinates of input
points and coefficient residues as unsigned decimal strings with no
leading zeros except `"0"`. The consumers process parsed objects. They do
not authenticate a particular file or identify the intended inputs for
the caller. Always compare the supplied source, target or site to the
original request before trusting a successful replay.

```json
{"widths":[4,4],"ops":[["lshr",4,["%a0","%a1"],[],0]],"ret":[4,"%t0"]}
```

`widths` specifies 1 to 12 arguments, numbered `%a0` onward. Widths are
1 through 64. Each of at most 256 instructions is a list
`[opcode, input_width, operands, flags, result_width_or_zero]`. Its result
has a name `%t0`, `%t1`, etc. Only earlier values and constants of the
correct width are allowed. `ret` is a typed operand. Results use modular
arithmetic. Except where shown, flags are empty and the last field is 0.

| Opcodes | Special rules |
|---|---|
| `add sub mul shl` | Optional `nsw` and `nuw` require no signed or unsigned overflow, respectively |
| `lshr ashr` | A logical shift fills with zero and an arithmetic shift replicates the sign bit. Optional `exact` requires zero discarded bits |
| `and xor or` | Optional `disjoint` on `or` forbids common one bits |
| `sext zext trunc` | One operand, explicit new width. Optional `nneg` on `zext` requires a nonnegative input |
| `cmp_eq cmp_ne` and `cmp_` followed by `ult ugt ule uge slt sgt sle sge` | Two operands, result width 1 |
| `umin umax smin smax` | Unsigned or signed comparison |
| `select` | A one-bit condition and two data operands |
| `fshl fshr` | Two data words and a count taken modulo the width |
| `bswap bitreverse` | Unary, with a whole number of bytes required for `bswap` |

Each ordinary shift checks the **full unsigned count** against its data
width. Every instruction contributes its conditions even if its result
is unused. This straight-line language has no implicit control flow.
For acyclic LLVM bodies the translator explicitly computes reachability,
value validity and the selected predecessor. It totalizes data operations
and introduces a final one-bit shift of zero by the negated return-validity
bit. The marker's count is legal precisely for a defined return. A shift
in an inactive branch can therefore have an out-of-range original count
without invalidating the selected return. Raw expression slices and
lowered acyclic bodies have different semantics.

## Comparison requests

[verify_barrel.py](../tools/verify_barrel.py) and
[verify_barrel.mjs](../tools/verify_barrel.mjs) read `left`, `right` and
`proof`. Programs must have matching argument and return types.
For an equality plan let `C` and `D` denote the two count checks and
`F` and `G` the two conjunctions of flags. The consumer establishes that
some input satisfies `C` and that every such input satisfies `D`, `F` and
`G` and gives equal returns. On lowered bodies this is forward refinement
with a nonempty source domain. For a raw slice a missing source flag
condition can prevent a strict proof.

* `order` lists every argument bit exactly once as a pair of argument
  number and bit index, with bit 0 least significant. `split` fixes a
  prefix length from 0 through the smaller of 6 and the total bit count.
  The checker enumerates every assignment of that prefix.
* Add `"guarded":true` to set both returns to zero outside `C` before
  constructing equality. The safety obligation on `C` is unchanged.
* In a guarded plan add `"short":true` to restrict the barrel computation
  for width `n` to the low `ceil(log2(n))` bits of the count. For `n=1`
  this uses no data bits of the count. Every legal count is represented,
  including for widths that are not powers of two. The full count check
  stays in place. A funnel uses its already reduced remainder.
* The separate proof `{"point":["8","1"]}` on matching 4-bit arguments
  asks for a witness at which both sides are valid and differ. A successful
  witness has the opposite interpretation from a successful equality plan.

The verdict line is `VERIFIED` or `REJECTED`. Rejection may mean a
malformed proof or resource exhaustion. Even a well-formed equality
plan can exhaust a diagram limit of 220,000 nodes in Python or 450,000 in
JavaScript. A failed proof alone
never certifies a difference.

### Separating the count checks from the data

[verify_count_cone.py](../tools/verify_count_cone.py) and
[verify_count_cone.mjs](../tools/verify_count_cone.mjs) use a proof with
`point`, `order` and `split`. Here `point` supplies a common legal input
for a positive proof. All instructions must be flag-free. In particular,
one can use the totalized lowering above, where the return guard includes
the effects of the original flags.

The consumer orients multiplication operands and checks a modular
normalization of the two results. It walks backwards from every ordinary
shift count. Operations computing any count keep their original operands.
Every other ordinary shift retains its count with data zero, including
unused shifts. This preserves the exact count domain of each program.
A separate diagram check compares these domains in the forward direction,
with both return values set to the same constant. Equality of the original
data follows from the normalization on the common legal domain.

## Trace requests

[verify_trace.py](../tools/verify_trace.py) and
[verify_trace.mjs](../tools/verify_trace.mjs) take `program`, the zero-based
`site` of an `lshr` and `certificate`. The checker changes the opcode at
that site to `ashr` with identical operands and flags. It evaluates every
sample itself. A live source satisfies its counts **and** flags. A live
input fails if the target becomes invalid or returns a different word.
This endpoint uses the source-defined convention.

The source row consists of 1, the arguments in order, and every
instruction result in order. Use unsigned representatives in the
ambient ring modulo `2^w`, with `w` the maximum argument or instruction
width. Appending a word means adding the value at the changed site, even
when the final return is different from that intermediate value. Appending
the failure bit is a separate extension of the same source rows.

A sparse column is an increasing list of `[row_index,"residue"]` pairs,
starting with index 0 for the constant. All listed residues must be nonzero.
The following fields are required.

| Field | Contents |
|---|---|
| `points` | A nonempty list of legal source inputs, each an array of decimal strings |
| `base` | Columns vanishing on all source rows |
| `extra` | Zero or one extra input for the word extension |
| `extension` | Zero or one new vanishing column for that extension. Old columns implicitly gain a trailing zero |
| `flag` | Zero or one extra input for the failure extension |
| `colors` | Either `null` for a proof of no failure, or a pair of objects with `points` and `normal`, first for passing inputs, then failing inputs |

The sampled module and the supplied annihilator must have complementary
log sizes. The checker redoes elimination over the finite ring and checks
that deleting any sampled generator would shrink the module. A color's
points must have that color and be independent modulo twice the source
module. Its normal columns must vanish on the whole color and induce the
complementary number of independent two-valued functionals. If the
dimensions for the two colors are `p` and `f`, the interval is
`[k-p,f]`. Without an extra column, the failure extension is either
identically zero or exhibits the full product size.

For a proper intermediate size, or a failure bit that is affine on the
source trace, add `flag_extension`. This is **one sparse column** on
the original coordinates followed by the failure bit. It requires both
colors and a nonzero last coefficient. The zero-extended base columns
and this column must have log size complementary to the lifted rows.
Substituting 0 for the bit gives an extra pass equation. Substituting 1
adds the last coefficient to the intercept and gives an extra fail
equation. Each comes after the normal columns for that color.

The consumer needs one of three plans.

1. A global proof has `order` and `split` as above. Optional `"trim":true`
   removes high parameter bits forced to zero by a direct count use or a
   chain of zero extensions. This restriction applies only to the legal
   source traces.
2. A local proof has `cuts` in place of the global fields. Supply one
   `[mode, kept]` plan for each base, extension, pass and fail column in
   that order. If `colors` is null, finish with a safety plan instead of
   the pass and fail columns. `kept` is an increasing list of instruction
   indices and includes the site whenever the changed computation matters.
   Modes 0 through 3 use different orders of significance and priority for
   count operands. Modes 5 through 8 repeat those checks for each legal
   value of the variable count at the site. Mode 4 uses an empty list
   with a checked algebraic simplification or bound.
3. A partition proof supplies `"partition":[i,k]` in place of the global
   fields. The consumers check from the source conditions that argument
   `i` fits within `k` low bits, where `k` is at most six. They fix it
   to every value from 0 through `2^k-1`. For a value `c`, inspect the
   sign bit of the first data input first, then use increasing residue
   modulo `max(1,c)`, decreasing bit index and increasing argument index
   for the remaining bits. No point can be dropped merely because a
   higher count would be expensive to represent.

Each omitted result becomes one shared fresh variable. For a check using
a color, unequal operands at any omitted step admit **both** colors. This
enlargement matters when the changed value can reach an omitted operation.
A proof on the enlarged set applies to every real execution. The simulation
and the shortened count rule are formalized in
[Local.lean](../formal/Local.lean). Diagram operations, the parsers and the
connection to that model remain outside the formalization.

The scripts return a JSON object on success or `REJECTED` on failure.
For a joint success compare the seven quantities at the top. Extra counters
are diagnostic. A checker can reject a true statement when its diagram,
recursion or equation budget is exhausted. The checkers implement the
same specification in two languages, with common design assumptions.
Apply process and memory limits when replaying unfamiliar inputs.

## Checks that need no upstream programs

```sh
python3 -B -m pytest -q tests/test_trace_bundle.py tests/test_guarded.py
python3 -B -O -m experiments.programs.audit_guarded
python3 -B -O -m experiments.programs.audit_cuts
python3 -B -O -m experiments.programs.audit_models
```

The tests include a change invisible at every supplied point, a dropped
safety condition and malformed certificates. The cut audit checks full
plans in both directions and partial plans for soundness. A partial
plan can fail on a true assertion. The exact counters in
[count_models.py](../experiments/programs/count_models.py) and
[count_models.mjs](../experiments/programs/count_models.mjs) address a
separate question about how many inputs are live and how often a change
fails. Their counts are independent of the choice of a minimum set.

## Counts and sampling

The [sampling utility](../experiments/programs/sample_basis.py) reads a
word program and a file of source points, or one trace certificate. It
uses the source part alone. It rechecks the span and the input order,
counts each quotient class including skipped argument bits, then indexes
every independent choice of labels and of one actual input per label.
The counting procedure can exhaust its budget at high rank.

```sh
d=$(mktemp -d)
python3 -B -m experiments.shift_example --width 4 --bundle > "$d/trace.jsonl"
python3 -B -m experiments.programs.sample_basis "$d/trace.jsonl" --ticket 0 --ticket 204799
python3 -B -m experiments.programs.step_family
python3 -B -m experiments.programs.law_report
python3 -B -m experiments.programs.audit_law
```

The example has 204,800 sets. With no explicit index the sampler draws
a uniform integer in the valid range. `step_family` reproduces the exact
two compulsory counts for the all-ones example. The final two commands
read only public numerical data. Conditional intervals in their report
bound sampling probabilities on finite sets. They are deterministic and
carry no confidence level. For compiler selection, extraction, limits
and regeneration see the [program guide](../experiments/programs/README.md).
