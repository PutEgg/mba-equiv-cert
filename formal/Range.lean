/-
Integer bounds used in the second, typed whole-function audit. No bit
blasting, external solver or native computation is required for these bounds.
-/
import Std

namespace MBA.Range

/-- A product whose absolute bound fits strictly inside the signed
    range cannot produce signed overflow. -/
theorem product {w a b : Nat} (x y : BitVec w)
    (hx : x.toInt.natAbs ≤ a) (hy : y.toInt.natAbs ≤ b)
    (fits : a * b < 2 ^ (w-1)) : x.smulOverflow y = false := by
  have h := Nat.lt_of_le_of_lt (Nat.mul_le_mul hx hy) fits
  rw [← Int.natAbs_mul] at h
  have hz : ((x.toInt * y.toInt).natAbs : Int) < 2 ^ (w-1) := by
    simpa using (Int.ofNat_lt.mpr h)
  simp only [BitVec.smulOverflow, Bool.or_eq_false_iff, decide_eq_false_iff_not]
  omega

private theorem byte (x : BitVec 8) :
    (x.signExtend 32).toInt.natAbs ≤ 128 := by
  rw [BitVec.toInt_signExtend_of_le (by decide)]
  have lo := x.le_toInt
  have hi := BitVec.toInt_lt (x := x)
  omega

private theorem topHalf (x : BitVec 32) :
    (x.sshiftRight 16).toInt.natAbs ≤ 32768 := by
  rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
  have lo := x.le_toInt
  have hi := BitVec.toInt_lt (x := x)
  omega

theorem signBytes (x y : BitVec 8) :
    (x.signExtend 32).smulOverflow (y.signExtend 32) = false :=
  product _ _ (byte x) (byte y) (by decide)

theorem highHalves (x y : BitVec 32) :
    (x.sshiftRight 16).smulOverflow (y.sshiftRight 16) = false :=
  product _ _ (topHalf x) (topHalf y) (by decide)

end MBA.Range
