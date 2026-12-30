/- Signed products and rounding offsets, used in post-hoc typed checks. -/
import Range
namespace MBA.Range

private theorem half (x : BitVec 16) :
    (x.signExtend 32).toInt.natAbs ≤ 32768 := by
  rw [BitVec.toInt_signExtend_of_le (by decide)]
  have lo := x.le_toInt
  have hi := BitVec.toInt_lt (x := x)
  omega

theorem halfProduct (x y : BitVec 16) :
    (x.signExtend 32).smulOverflow (y.signExtend 32) = false :=
  product _ _ (half x) (half y) (by decide)

theorem roundedHalfProduct (x y : BitVec 16) (d : BitVec 32)
    (hd : d.toInt.natAbs < 1073741824) :
    ((x.signExtend 32) * (y.signExtend 32)).saddOverflow d = false := by
  have h := Nat.mul_le_mul (half x) (half y)
  rw [← Int.natAbs_mul] at h
  simp only [BitVec.saddOverflow, Bool.or_eq_false_iff, decide_eq_false_iff_not]
  rw [BitVec.toInt_mul_of_not_smulOverflow (by simp [halfProduct])]
  omega

end MBA.Range
