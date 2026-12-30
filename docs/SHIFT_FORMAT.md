# Independent checking of logical shifts

`word-shift-1` is a separate experimental format. The historical CLI and its
six original rules are unchanged. A shift proof and a previous proof cannot
be interchanged. Run these commands from the checkout root.

```sh
d=$(mktemp -d)
L='((x+y)>>3)'
R='(((x>>3)+(y>>3)+(((x&7)+(y&7))>>3))&31)'
python3 -B -m shiftcert --width 8 --left "$L" --right "$R" --cert "$d/q.json"
python3 -B -O tools/verify_shift.py --width 8 --left "$L" --right "$R" --cert "$d/q.json"
node tools/verify_shift.mjs --width 8 --left "$L" --right "$R" --cert "$d/q.json"
python3 -B -m shiftcert.minimum
```

## Contract

An invocation has a width from 1 to 64 and two ASCII strings. Supply these
independently to the verifier. Equality means equal values for **all**
assignments of width-sized words. The parser accepts identifiers with ASCII
letters, digits and underscores, starting with a letter or underscore.
Use decimal or hexadecimal integer literals, parentheses, unary minus and
bitwise complement. Binary operators in increasing precedence are `|`, `^`,
`&`, the two shifts, additive `+` and `-`, `*` and `**`. As in Python, exponentiation
binds tighter than a unary minus to its left. Counts must be literal constants.
A shift count is in [0, 2^w), an exponent in [0, 16]. Word operations wrap.
Both shifts fill with zeros. Counts at least w give zero. This convention
differs from LLVM for out-of-range shifts. The program study excludes those
instructions. It also distinguishes arithmetic right shifts.

The producer uses an AST whitelist. Each standalone checker has a separate
parser and accepts a subset of mathematical syntax bounded by its resources.
Use portable identifiers that are not Python keywords. The search returns
`PROVED` with a checked certificate, `REFUTED` with a concrete assignment
rechecked on the original terms, or `UNKNOWN`. Invalid input and infrastructure
failures can raise errors. An unknown result supplies no evidence of inequality.
The proof search and each consumer are subject to resource limits. Run in an
isolated process when handling untrusted data.

## Proof objects

Use a JSON object with `format` equal to `word-shift-1`, integer `width`, exact
strings `left` and `right`, Boolean `cut` and a `rule`. Use unique field names.
Word coefficients and counterexample values are unsigned decimal strings
without leading zeros. All indices and bit labels are small JSON integers.
A consumer decodes JSON, then validates the decoded object. Authentication,
transport integrity, source-level semantics and availability are outside the
format. A transcript can be shared only when both expressions can be shared.

When `cut` is true, every syntactically identical compound expression occurring
on both sides may be treated as an independent word. Stop at the first such
occurrence during top-down traversal. Repeated occurrences share a value.
A proof after this abstraction implies the original equality by substitution.
A refutation after abstraction has no such guarantee.

### Modular cover

The `cover` rule adds `basis`. Traverse the two roots left first, stopping at
variables, cuts, binary bitwise operations and shifts. List the distinct
stopped terms, called atoms, in first-occurrence order. The enclosing operations
are polynomials in those atoms, with `~a = -1-a`. Within an atom, traverse
bitwise gates, complement and shifts. An arithmetic boundary is represented
by its formal word polynomial over structural leaves. Equal polynomials denote
one word. If the constant coefficient is odd, complement the polynomial to
make that coefficient even and invert its bits on use. Constant boundaries
use literal bits.

Rebuild each atom bit as a multilinear polynomial modulo 2^w in the bits of
the boundary words. A variable squared equals itself. For bits a and b, AND
is ab, OR is a+b-ab and XOR is a+b-2ab. Read the corresponding source bit
for a shift and use zero outside the word. After weighting output bits by
powers of two, collect the coefficient row of every bit monomial across atoms.
Let c be the empty row's coefficient vector.

Each `basis` entry is a pivot index and a row of word coefficients. The pivot
is a power of two. Later rows must have zeros in earlier pivot columns.
For each nonconstant coefficient row, eliminate in the supplied order. Reject
a nondivisible pivot or nonzero final residue. This verifies membership in
the span even if the proposed rows are redundant as a cover. All atom vectors
therefore lie in c plus this span. Substitute c plus a free linear combination
of these rows into both enclosing polynomials and require formal equality.
No inverse of an even pivot is taken.

`scaled` requires `cut=false`. First express a left shift as multiplication
by its power of two, reduced modulo the word size. Where a literal occupies
only bits below a constant left shift, or is disjoint from a literal mask of
the other AND operand, OR and XOR reduce to addition and AND to zero.
Then use the cover rule.

### Decision tables

`diagram` adds `nodes` and `roots`. IDs 0 and 1 denote false and true.
Node i+2 is the triple at array index i, with a variable label and two different
earlier successors for low and high. Each triple is unique. Nonterminal
successors have strictly smaller labels. Input words, including cuts, are
numbered by first occurrence. Label i*t+j denotes bit i of word j among t.
Roots are listed least significant bit first.

Reconstruct Boolean gates recursively by Shannon expansion at the largest
active label. Equal branches collapse. Every other required triple must be
in the supplied table. Replay zero-filling shifts by reindexing, addition
with propagate XOR and majority carry, subtraction with complemented subtrahend
and carry one, and multiplication by shifted rows from low to high using the
operand with more zero roots as multiplier (right on a tie). Repeated
multiplication implements literal powers. Only a low prefix needed by a parent
has to be built. The returned root for every bit of each side must equal the
listed root. Extra well-formed unused nodes cannot change the result.

### Arithmetic substitutions

`factor` uses a decision table with `cut=false` and an additional `groups`
array. Each nonempty group lists distinct compound terms by zero-based preorder
index in the two original trees, skipping **repeated** nodes including
repeated leaves, visiting the left root first. No index can occur twice.
Check equality in each group by formal word-polynomial expansion after the
same scaling laws. Low masks retain a word polynomial's coefficients modulo
2^k as a common residue symbol. A high mask with k low zeros uses the original
polynomial minus that residue. Remaining nonarithmetic leaves use exact
syntax. Equal reduced coefficients imply equal residues, including carries.

For tighter substitutions, compute a mask of possible one bits. A constant
uses its value, AND intersects masks, OR and XOR take the union, shifts move
the mask. For addition and multiplication use a low mask covering the sum or
product of the unsigned upper bounds, capped at w bits. All other cases allow
all bits. Intersect the masks in a proved group. Replace every member with
the same fresh variable AND this intersection and verify the resulting
decision table. Every original assignment extends to one satisfying these
replacements. This is sufficient for a positive result. Discard any purported
counterexample involving fresh words.

## Practical limits and scope

Bounds include 32,768 characters, 8,192 syntax nodes per side, depth 96,
64 input variables, 64 cover atoms, 128 word boundaries, 96 selected subterms
for factoring and 48,000 decision nodes. Separate budgets cap expansion and
gate work. The two consumers can reach limits at different times. The paper
counts a new positive only if both succeed. No completeness or small-proof
claim is made for the bounded portfolio.

`python3 -m shiftcert.minimum` takes only carry-free Boolean and shift words.
It uses indicator inputs for the union of nonzero supports, plus zero, then
checks an annihilator basis and a separation matrix. Arithmetic boundaries
are forbidden in this command because they need not be independently
realizable. Complete and minimum refer to all affine outer coefficients for
the supplied list at the chosen width.
