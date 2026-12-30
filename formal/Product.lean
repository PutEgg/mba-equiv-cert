/- Bounds used to translate widening multiplies. The high-half test
   below describes the observable difference in a signed-shift control. -/
import PathBounds

namespace MBA.Product
open BitVec
variable {a b w : Nat}

theorem exactWidth (x : BitVec a) (h : a ≤ w) :
    (x.zeroExtend w).toNat = x.toNat := by
  rw [zeroExtend, toNat_setWidth, Nat.mod_eq_of_lt]
  exact Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) h)

theorem bound (x : BitVec a) (y : BitVec b) (h : a + b ≤ w) :
    x.toNat * y.toNat < 2^w := by
  apply Nat.lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide) h)
  rw [Nat.pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt x.isLt y.isLt

theorem unsigned (x : BitVec a) (y : BitVec b) (h : a + b ≤ w) :
    (x.zeroExtend w).umulOverflow (y.zeroExtend w) = false ∧
    (x.zeroExtend w * y.zeroExtend w).toNat = x.toNat * y.toNat := by
  have p := bound x y h
  rw [umulOverflow, toNat_mul, exactWidth x (show a ≤ w by omega),
      exactWidth y (show b ≤ w by omega), Nat.mod_eq_of_lt p]
  exact ⟨decide_eq_false (Nat.not_le_of_lt p),rfl⟩

theorem nonnegative (x : BitVec a) (h : a < w) :
    (x.zeroExtend w).toInt = (x.toNat : Int) := by
  have e := exactWidth x (Nat.le_of_lt h)
  have t := Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) (show a ≤ w-1 by omega))
  have u : 2^w = 2 * 2^(w-1) := by
    conv => lhs; arg 2; rw [show w = 1+(w-1) by omega]
    rw [Nat.pow_add,Nat.pow_one]
  have ok : (x.zeroExtend w).msb = false := by
    rw [msb_eq_false_iff_two_mul_lt,e,u]
    omega
  rw [toInt_eq_toNat_of_msb ok,e]

theorem signed (x : BitVec a) (y : BitVec b) (h : a + b < w) :
    (x.zeroExtend w).smulOverflow (y.zeroExtend w) = false := by
  have small := bound x y (show a+b ≤ w-1 by omega)
  rw [smulOverflow,nonnegative x (show a < w by omega),nonnegative y (show b < w by omega),
      ← Int.natCast_mul]
  have p : (2:Int)^(w-1) = ↑((2:Nat)^(w-1)) := by simp
  rw [p]
  simp only [Bool.or_eq_false_iff,decide_eq_false_iff_not]
  omega

theorem upperSign (x y : BitVec 32) :
    (((x.zeroExtend 64 * y.zeroExtend 64) >>> 32).setWidth 32).msb = true ↔
      2^63 ≤ x.toNat * y.toNat := by
  rw [msb_eq_true_iff_two_mul_ge, toNat_setWidth, toNat_ushiftRight,
      (unsigned x y (show 32+32 ≤ 64 by decide)).2, Nat.shiftRight_eq_div_pow]
  have p := bound x y (show 32+32 ≤ 64 by decide)
  omega

theorem twice (x : BitVec 32) : x <<< 1 = x+x := by
  apply toNat_inj.mp
  rw [toNat_shiftLeft,Nat.shiftLeft_eq,toNat_add]
  congr 1
  omega

theorem recover (x : BitVec 32) (h : (x.zeroExtend 64).ult 64#64 = true) :
    (x <<< 1).sshiftRight 1 = x := by
  have t := MBA.ShiftBounds.cropLow h (by decide)
  have e : (x <<< 1).toNat = x.toNat * 2 := by
    rw [toNat_shiftLeft,Nat.shiftLeft_eq]; omega
  have n : (x <<< 1).msb = false := by rw [msb_eq_false_iff_two_mul_lt,e]; omega
  rw [sshiftRight_eq_of_msb_false n, ← toNat_inj, toNat_ushiftRight, e,Nat.shiftRight_eq_div_pow]
  omega

theorem swapByte (x : BitVec 64) :
    ((extractLsb' 0 8 (x.setWidth 16) ++ extractLsb' 8 8 (x.setWidth 16)).setWidth 8) =
      (x >>> 8).setWidth 8 := by
  apply eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_setWidth,getLsbD_append,if_pos hi,getLsbD_extractLsb',
    getLsbD_setWidth,getLsbD_setWidth,getLsbD_ushiftRight]
  simp [hi,show 8+i < 16 by omega]

theorem funnelByte (x : BitVec 32) :
    (x <<< 24 ||| x >>> 8) = extractLsb' 8 32 (x ++ x) := by
  apply eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_or,getLsbD_shiftLeft,getLsbD_ushiftRight,getLsbD_extractLsb',getLsbD_append]
  by_cases h : i < 24
  · simp [hi,show ¬ 24 ≤ i by omega,show 8+i < 32 by omega]
  · have zero : x.getLsbD (8+i) = false := getLsbD_of_ge _ _ (by omega)
    simp [hi,zero,show 24 ≤ i by omega,show ¬ 8+i < 32 by omega,show 8+i-32 = i-24 by omega]

theorem upperDifference (x y : BitVec 32) (k : Nat) (h : k < 32) :
    let u := ((x.zeroExtend 64 * y.zeroExtend 64) >>> 32).setWidth 32
    u >>> k ≠ u.sshiftRight k ↔ 2^63 ≤ x.toNat * y.toNat ∧ 0 < k := by
  intro u
  rw [Ne, MBA.Word.signedness u k h,← upperSign]
  change ¬(k = 0 ∨ u.msb = false) ↔ u.msb = true ∧ 0 < k
  cases u.msb <;> simp <;> omega

end MBA.Product
