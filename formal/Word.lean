/- Word-level identities for signedness and post-F value equalities. -/
import Std

namespace MBA.Word
open BitVec

theorem signMask {w : Nat} (x : BitVec w) :
    x &&& (x.sshiftRight (w-1)) = if x.slt 0#w then x else 0#w := by
  rw [slt_zero_eq_msb]
  ext i hi
  have same : (x.sshiftRight (w-1))[i] = x.msb := by
    rw [getElem_sshiftRight hi]
    split
    · have h : w-1+i = w-1 := by omega
      rw [← getLsbD_eq_getElem, h, ← msb_eq_getLsbD_last]
    · rfl
  cases h : x.msb <;> simp [getElem_and, same, h]

theorem complement {w : Nat} (x : BitVec w) :
    (x - 1#w) ^^^ allOnes w = 0#w - x := by
  rw [xor_allOnes, not_sub_one_eq_not_add_one, ← neg_eq_not_add, sub_eq_add_neg, BitVec.zero_add]

theorem addChoice {w : Nat} (x y : BitVec w) (c : Bool) :
    (if ofBool (!c) = 1#1 then x else x+y) =
    (if ofBool c = 1#1 then y else 0#w) + x := by
  cases c <;> simp [ofBool, BitVec.add_comm]

theorem sameZero {w : Nat} (k : BitVec w) (x : BitVec w) (h : k = 0#w) :
    x.ushiftRight k.toNat = x.sshiftRight k.toNat := by
  simp [h]

theorem signedness {w : Nat} (x : BitVec w) (k : Nat) (valid : k < w) :
    x >>> k = x.sshiftRight k ↔ k = 0 ∨ x.msb = false := by
  constructor
  · intro eq
    by_cases h : k = 0
    · exact Or.inl h
    right
    have hi : w - 1 < w := by omega
    have top : w ≤ k + (w - 1) := by omega
    have t := congrArg (fun z : BitVec w => z[w - 1]'hi) eq
    dsimp only at t
    rw [getElem_ushiftRight, getElem_sshiftRight hi, getLsbD_of_ge _ _ top,
      dif_neg (Nat.not_lt.mpr top)] at t
    exact t.symm
  · rintro (rfl | h)
    · simp
    ext i hi
    rw [getElem_ushiftRight, getElem_sshiftRight hi]
    split
    · exact getLsbD_eq_getElem _
    · rw [getLsbD_of_ge _ _ (by omega), h]

end MBA.Word
