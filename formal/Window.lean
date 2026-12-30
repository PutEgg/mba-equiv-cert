/-
Precision reduction on a list of monomials. The first component of each
pair is the coefficient. The second indicates whether the monomial fires
on one assignment. No independence between these bits is assumed.
-/
import Std

namespace MBA.Window

abbrev Row := List (Nat × Bool)

def total (f : Nat → Nat) : Row → Nat
  | [] => 0
  | (a, on) :: rest => (if on then f a else 0) + total f rest

def bound (d : Nat) : Row → Nat
  | [] => 0
  | (a, _) :: rest => a % d + bound d rest

private theorem bounded (d : Nat) (xs : Row) :
    total (· % d) xs ≤ bound d xs := by
  induction xs with
  | nil => simp [total, bound]
  | cons x rest ih =>
    obtain ⟨a, b⟩ := x
    cases b <;> simp [total, bound] <;> omega

private theorem split (d : Nat) (xs : Row) :
    total id xs = total (· % d) xs + d * total (· / d) xs := by
  induction xs with
  | nil => simp [total]
  | cons x rest ih =>
    obtain ⟨a, b⟩ := x
    cases b
    · simpa only [total, Bool.false_eq_true, if_false, Nat.zero_add] using ih
    · simp only [total, if_true, id, Nat.mul_add]
      have := Nat.mod_add_div a d
      omega

/-- If even the sum of all low residues is too small to carry, integer
    division of the active sum equals summing the individual quotients. -/
theorem quotient (d : Nat) (xs : Row) (fits : bound d xs < d) :
    total id xs / d = total (· / d) xs := by
  rw [split d xs, Nat.add_mul_div_left _ _ (by omega),
      Nat.div_eq_of_lt (Nat.lt_of_le_of_lt (bounded d xs) fits), Nat.zero_add]

/-- Reading an output bit after dropping a proved carry-free prefix. -/
theorem extract (xs : Row) (k j : Nat) (fits : bound (2^k) xs < 2^k) :
    (total id xs).testBit (k+j) = (total (· / (2^k)) xs).testBit j := by
  rw [← Nat.testBit_shiftRight, Nat.shiftRight_eq_div_pow, quotient _ _ fits]

/-- Two source bit positions can differ. Equal normalized sums at the
    remaining precision suffice to reuse one Boolean name. -/
theorem reuse (xs ys : Row) (k h j : Nat)
    (left : bound (2^k) xs < 2^k) (right : bound (2^h) ys < 2^h)
    (same : total (· / (2^k)) xs % 2^(j+1) = total (· / (2^h)) ys % 2^(j+1)) :
    (total id xs).testBit (k+j) = (total id ys).testBit (h+j) := by
  rw [extract _ _ _ left, extract _ _ _ right]
  have hbit := congrArg (fun x : Nat => x.testBit j) same
  simpa [Nat.testBit_mod_two_pow] using hbit


/-- The high part may depend on a carry. Only the low residue sum
    participates in this carry, even when the upper coefficients differ. -/
theorem withCarry (xs : Row) (d : Nat) (positive : 0 < d) :
    total id xs / d = total (· / d) xs + total (· % d) xs / d := by
  rw [split d xs, Nat.add_mul_div_left _ _ positive, Nat.add_comm]

theorem carryBound (xs : Row) (d : Nat) :
    total (· % d) xs / d ≤ bound d xs / d :=
  Nat.div_le_div_right (bounded d xs)

/-- A request for n output bits through a shift by k only needs k+n
    input bits. Separating coefficients commutes with this projection. -/
theorem projection (xs : Row) (k n : Nat) :
    total id xs % 2^(k+n) / 2^k =
      (total (· / 2^k) xs + total (· % 2^k) xs / 2^k) % 2^n := by
  rw [Nat.pow_add, Nat.mod_mul_right_div_self, withCarry xs _ (Nat.pow_pos (by decide))]

/-- Congruent high polynomials and an identical low sum suffice, with
    no hypothesis bounding the carry by one. -/
theorem projectSame (xs ys : Row) (k n : Nat)
    (hi : total (· / 2^k) xs % 2^n = total (· / 2^k) ys % 2^n)
    (lo : total (· % 2^k) xs = total (· % 2^k) ys) :
    total id xs % 2^(k+n) / 2^k = total id ys % 2^(k+n) / 2^k := by
  rw [projection, projection, lo, Nat.add_mod, hi, ← Nat.add_mod]

end MBA.Window
