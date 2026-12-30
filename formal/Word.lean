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

/-- The fill introduced by an arithmetic shift cannot affect the lowest
    (w-k) result bits. In particular every difference is even for k<w. -/
theorem lowAgreement {w : Nat} (x : BitVec w) (k : Nat) :
    (x.sshiftRight k).setWidth (w-k) = (x >>> k).setWidth (w-k) := by
  ext i hi
  have h : i < w := by omega
  rw [getElem_setWidth, getElem_setWidth, getLsbD_eq_getElem h, getLsbD_eq_getElem h,
    getElem_sshiftRight h, getElem_ushiftRight, dif_pos (by omega)]
  exact (getLsbD_eq_getElem _).symm

theorem negativePower {w k : Nat} (valid : k < w) :
    (allOnes w <<< k).sshiftRight k = allOnes w := by
  have one (i : Nat) (hi : i < w) (ge : k ≤ i) : (allOnes w <<< k)[i] = true := by
    simp [getElem_shiftLeft hi, Nat.not_lt.mpr ge]
  have top : (allOnes w <<< k).msb = true := by
    rw [msb_eq_getLsbD_last, getLsbD_eq_getElem (by omega)]
    exact one _ _ (by omega)
  ext i hi
  rw [getElem_sshiftRight hi, getElem_allOnes]
  split
  · exact one _ _ (by omega)
  · exact top

theorem lowProduct {w n : Nat} (x y : BitVec w) (small : n ≤ w) :
    ((x.setWidth n) * (y.setWidth n)).setWidth w = ((x*y).setWidth n).setWidth w := by
  rw [setWidth_mul x y small]

end MBA.Word
