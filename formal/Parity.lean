/-
A manual algebraic argument for the public regression miss. The statement
uses bitvectors at arbitrary positive width. Relating the mathematical
identity to the benchmark parser is a separate, manual step.
-/
import Split
namespace MBA.Parity

variable {n : Nat}
abbrev W (n : Nat) := BitVec (n+1)

theorem increment (s : W n) (h : s.setWidth 1 = 0) :
    (1 ^^^ s) = 1+s := by
  have low : s[0] = false := by
    have hz := congrArg (fun v : BitVec 1 => v.getLsbD 0) h
    simpa [BitVec.getLsbD_setWidth] using hz
  have disj : 1 &&& s = 0 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    by_cases hi : i = 0
    · simp [hi, low]
    · simp [hi]
  rw [BitVec.add_eq_or_of_and_eq_zero _ _ disj]
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  by_cases hi : i = 0
  · simp [hi, low]
  · simp [hi]

theorem parity (x y : W n) : 1 ^^^ ((x &&& y) + x*y) = 1 + ((x &&& y) + x*y) := by
  apply increment
  have hw : 1 ≤ n+1 := by omega
  rw [BitVec.setWidth_add _ _ hw, BitVec.setWidth_and, BitVec.setWidth_mul _ _ hw]
  exact (by decide : ∀ a b : BitVec 1, (a &&& b) + a*b = 0) _ _

theorem masks (x y : W n) :
    x ||| y = (x &&& y) + (x &&& ~~~y) + (~~~x &&& y) := by
  rw [Split.splitMask, BitVec.and_comm (~~~x) y]
  change x ||| y = x + (y &&& ~~~x)
  have disj : x &&& (y &&& ~~~x) = 0 := by
    rw [← BitVec.and_assoc, BitVec.and_comm x y, BitVec.and_assoc]
    simp
  rw [BitVec.add_eq_or_of_and_eq_zero _ _ disj]
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_not]
  cases x[i] <;> simp

/-- The algebra after naming the three disjoint masks. -/
theorem algebra (A B C : W n) :
    A*(A+B+C) + B*C - 1*(~~~C) + 4*(A+C) - 5*C - 3*A =
    1 + (A + (A+B)*(A+C)) := by
  rw [BitVec.not_eq_neg_add]
  grind

theorem identity (x y : W n) :
    (x &&& y)*(x ||| y) + (x &&& ~~~y)*(~~~x &&& y) - 1*(x ||| ~~~y) +
      4*y - 5*(~~~(x ||| ~~~y)) - 3*(x &&& y) = 1 ^^^ ((x &&& y) + x*y) := by
  have comp : (x ||| ~~~y) = ~~~(~~~x &&& y) := by
    rw [BitVec.not_and, BitVec.not_not]
  rw [parity, masks, comp, BitVec.not_not]
  have eq := algebra (x &&& y) (x &&& ~~~y) (~~~x &&& y)
  have hy : (x &&& y) + (~~~x &&& y) = y := by
    rw [BitVec.and_comm x y, BitVec.and_comm (~~~x) y, Split.splitMask]
  rw [hy, Split.splitMask] at eq
  simpa only [Split.splitMask] using eq

end MBA.Parity
