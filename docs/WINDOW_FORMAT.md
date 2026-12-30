# Proofs at reduced precision

Run from the repository root. The command line is separate from the
frozen 0.2 worker and from wave A's unextended `python3 -m shiftcert`.

```sh
a='((x*y+((z<<13)*x))>>5)&255'
b='((x*y)>>5)&255'
python3 -m shiftcert.extended --width 32 --left "$a" --right "$b" --cert window.json
python3 -O tools/verify_words.py --width 32 --left "$a" --right "$b" --cert window.json
node tools/verify_words.mjs --width 32 --left "$a" --right "$b" --cert window.json
```

The two consumers accept [word-shift-1](SHIFT_FORMAT.md) and
`word-window-1`. They retain the word grammar and literal-shift semantics.
The caller supplies the width and both source strings in order. The common
fields are `format`, `left`, `right`, `width` and `rule`. A JSONL replay has
`left`, `right`, `width` and exactly one of `certificate` or `assignment`.
Use trusted inputs or process limits. These checkers handle mathematical
evidence and do not isolate hostile resource consumption.

## Window

Additional fields are `mode` (`word` or `bits`) and `links` (an array of
integer pairs). Number distinct raw subterms in first preorder, root before
children, left expression before right, starting at zero. The bit at index
`i` of term number `t` has position `t*w+i`. A pair `[u,v]` proposes that
an opaque arithmetic bit at `u` can be represented by one already computed
at `v`. The replayer compares their full signatures. Duplicate targets,
cycles, chains and unused links are invalid. Unlinked opaque bits get
fresh Boolean variables. Both implementations visit the two word expansions
before any final column comparison, from low to high within a word.

The algebra has coefficients modulo `2^w` and square-free monomials in
Boolean input bits and opaque bits. Products use support union. Evaluate
arithmetic at word level, left shifts by scaling and complements by
subtraction from the all-ones word. Combine Boolean columns with the
integer multilinear formulas. Both shifts reindex columns with zero
padding. Reassemble a word from its weighted columns where needed.

To read bit `i` of an arithmetic polynomial, reduce coefficients into
`[0,2^(i+1))`. Choose the largest `k <= i` for which the **sum** of all
residues modulo `2^k` is strictly below `2^k`. Zero always works. No subset
of active monomials can carry across this cut. Divide each coefficient by
`2^k` with floor and discard zero terms. If `k=i` and at most six terms
remain, expand their parity. Otherwise the signature is the ordered pair
of remaining bit index `i-k` and the resulting sparse map. Equal signatures
are sufficient for reuse, even at different source indices. See
[Window.lean](../formal/Window.lean) for the arithmetic implication.
The checker requires identical word maps or all corresponding bit maps.
No probabilistic fingerprint replaces equality.

For example, at width 32, `(((x*y)<<4)+(z&7)+8)>>8` equals
`((x*y)>>4)&16777215`. The low residues sum to at most 15. Increasing
the constant to 9 fails at `x=15,y=1,z=7`. Checking only the individual
residues would miss this boundary.

## Bound

Additional fields are `kind` (`mul.nsw`, `mul.nuw`, `add.nsw` or `add.nuw`),
`n` (local width), `a` and `b` (raw operand term numbers). Replay reconstructs
the entire violation expression of [lower.py](../experiments/programs/lower.py)
from these references. Its right side must be the literal zero. Both input
words must fit the unsigned `n`-bit mask. Products require `2*n <= w`.

Unsigned upper bounds start at the full word range or a constant. Tighten
by masks, logical shifts, nonnegative sums or products capped at the word
mask, and the enclosing bit length for OR and XOR. Interpret low `n` bits
as signed for signed checks. Strip full local masks, use exact constants,
use zero through the unsigned upper bound when below the sign bit and use
`[-c,upper(x)-c]` for `x-c` when contained in the signed range. Recursively
combine endpoint intervals through addition, subtraction and multiplication
only when the result fits. Otherwise use the full signed interval.
The final operand intervals must prove representability of the exact sum
or product. This suffices for the specified violation expression to vanish.

## Limits

Both rules are sufficient, incomplete tests. Search keeps the previous
order. On unknown, it tries the guard shape, then the window rule.
Implementation limits include 4,096 Boolean names, 1,500,000 charged
products or coefficient visits, and 12,000 entries after a sum. Consumers
enforce separate limits. Lean does not verify these parsers, structural
guard recognition, interval implementations or polynomial replayers.
