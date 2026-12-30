/- Complementary signed endpoints matter for the difference of two products.
    This follow-up does not alter the frozen word search. -/
import Range

namespace MBA.Range

private theorem interval (x : BitVec 32) :
    -32768 ≤ (x.sshiftRight 16).toInt ∧ (x.sshiftRight 16).toInt ≤ 32767 := by
  rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
  have := x.le_toInt
  have := BitVec.toInt_lt (x := x)
  omega

theorem signedProduct (x y : BitVec 32) :
    -1073709056 ≤ (x.sshiftRight 16 * y.sshiftRight 16).toInt ∧
      (x.sshiftRight 16 * y.sshiftRight 16).toInt ≤ 1073741824 := by
  rw [BitVec.toInt_mul_of_not_smulOverflow (by simp [highHalves])]
  obtain ⟨lx, ux⟩ := interval x
  obtain ⟨ly, uy⟩ := interval y
  by_cases h : 0 ≤ (y.sshiftRight 16).toInt
  · have a := Int.mul_le_mul_of_nonneg_right lx h
    have b := Int.mul_le_mul_of_nonneg_right ux h
    omega
  · have h' : (y.sshiftRight 16).toInt ≤ 0 := by omega
    have a := Int.mul_le_mul_of_nonpos_right lx h'
    have b := Int.mul_le_mul_of_nonpos_right ux h'
    omega

/-- Even the largest possible signed difference stays below 2^31. -/
theorem productDifference (x y z t : BitVec 32) :
    BitVec.ssubOverflow (x.sshiftRight 16 * y.sshiftRight 16)
      (z.sshiftRight 16 * t.sshiftRight 16) = false := by
  have := signedProduct x y
  have := signedProduct z t
  simp only [BitVec.ssubOverflow, Bool.or_eq_false_iff, decide_eq_false_iff_not]
  omega

end MBA.Range
