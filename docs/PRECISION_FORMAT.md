# Precision and dependence witnesses

These two fallback rules were developed after wave B. The existing proof
formats remain valid. An earlier success or refutation ends the search
before either of the new rules. Run at the repository root.

```sh
python3 -m shiftcert.precision --width 32 --left '(((a*b)+(t<<7))>>7)&255' \
  --right '(((a*b)>>7)+t)&255' --cert answer.json
python3 -O tools/verify_precision.py --width 32 --left '(((a*b)+(t<<7))>>7)&255' \
  --right '(((a*b)>>7)+t)&255' --cert answer.json
node tools/verify_precision.mjs --width 32 --left '(((a*b)+(t<<7))>>7)&255' \
  --right '(((a*b)>>7)+t)&255' --cert answer.json
```

For `word-precision-1`, bind the caller's `left`, `right` and `width` as in
[the first format](SHIFT_FORMAT.md). The additional fields are `rule` and
either `precision` or `active`. A short witness can require nontrivial replay.
The search proposes a precision or a dependency mask and directly invokes
the Python verifier. The Node.js implementation has a separate parser,
normalizer and finite-domain evaluator. Each implementation reuses its own
earlier parser. This is a two-implementation check.

## Projection

The `projection` rule gives a positive integer `precision` at most the word
width. A smaller value requires both results to be syntactically bounded
there by a literal or an outer AND mask. Reduce word polynomials at each
requested precision. Reduce powers of Boolean generators by idempotence.
Ordinary arithmetic propagates the same precision downwards. A left shift
requires only the bits that survive. Contiguous masks allow restriction or
subtraction of a low projection. Otherwise reassemble bitwise products
from the input columns. Use `x|y = x+y-(x&y)` and `x^y = x+y-2*(x&y)`.

If `n` output bits are requested through a logical right shift by `k`,
use at most `n+k` bits of the original word, limited by its actual width.
For nonnegative coefficients `c`, write `c = 2^k q + r`. At each input
the shifted sum is the sum of the active `q` plus the quotient of the
sum of the active `r`, reduced to the requested precision. This latter
carry can be larger than one. Key each of its bits by the divisor, the
complete low coefficient map, and the bit number. Omit only bits beyond
the known bound obtained with every monomial active. A zero-filling
shift uses zero at and beyond the full word width. Equal opaque
generators denote the same Boolean value by induction on the constructed
expressions. Map keys use exact equality.

For widening, try the unsigned coefficient representatives and then
centered representatives for the nonconstant coefficients. Keep the
constant unsigned. A representative is permitted only if the constant
plus every possible subset of terms stays in the unsigned source
interval, using the sum of all negative terms for the lower bound and
all positive terms for the upper bound. Otherwise reassemble the digits,
naming nontrivial digits by the full prefix polynomial and index.
A product whose proven unsigned upper bound is below the divisor
has zero quotient. Equality requires the reconstructed root maps to be
identical. The carry and truncation identities are in
[Window.lean](../formal/Window.lean).

## Finite support

The `domain` rule gives an `active` object with a decimal mask for each
input name. Start with every output bit demanded. Pull demands backwards
through the two shifts, pointwise through logical operations, and through
all less significant positions for modular arithmetic. Literals in AND
and OR can eliminate masked positions. A zeroth power consumes no bits.
Require each variable demand to be contained in the proposed mask.
Structural induction implies that replacing every other input bit by zero
preserves both results. Enumerate the entire remaining Boolean cube.
Python changes one bit per step in reflected Gray order. Node.js uses
binary order. Both check all rows, with at most 16 active bits and at
most 32 million distinct syntax nodes times assignments. No empirical
test sample is used as evidence of a universal equality.

## Boundaries

For the example above, the low seven bits of the product may be nonzero.
The two quotient expressions have exactly the same low-residue carry. The
outer mask is essential. Without it, `a=0, b=1, t=33554432` separates the
two full-width words. This case is included in the tests.

Resource caps, the syntax checks for widths and the interval relaxations
can all prevent proofs. The consumers check equality of the supplied
word expressions. LLVM extraction, typing, guard construction and the
provenance of those expressions remain separate concerns.
