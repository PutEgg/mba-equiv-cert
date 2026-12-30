/- When a second, left shift erases all the sign-fill bits. -/
import Std

namespace MBA.Signedness
open BitVec

/-- Each output bit that can distinguish the results is in the interval
    [n-k+s,n), provided the input sign bit is one. -/
theorem diffBit {n k s i : Nat} (x : BitVec n) (hk : k ≤ n) (hi : i < n) :
    (((x >>> k) <<< s).getLsbD i ≠ ((x.sshiftRight k) <<< s).getLsbD i) ↔
    x.msb = true ∧ n-k+s ≤ i := by
  rw [getLsbD_shiftLeft,getLsbD_shiftLeft,getLsbD_ushiftRight,getLsbD_sshiftRight]
  by_cases h : i < s
  · simp [hi,h,show ¬ n-k+s ≤ i by omega]
  by_cases r : k+(i-s) < n
  · simp [hi,h,r,show ¬n ≤ i-s by omega,show ¬ n-k+s ≤ i by omega]
  · rw [getLsbD_of_ge x (k+(i-s)) (by omega)]
    cases sign : x.msb <;> simp [hi,h,r,show ¬n ≤ i-s by omega,show n-k+s ≤ i by omega]

theorem afterLeft {n k s : Nat} (x : BitVec n) (hk : k ≤ n) :
    ((x >>> k) <<< s) ≠ ((x.sshiftRight k) <<< s) ↔ x.msb = true ∧ s < k := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro fail
    apply h
    apply eq_of_getLsbD_eq
    intro i hi
    apply Classical.byContradiction
    intro d
    have z := (diffBit (s := s) x hk hi).mp d
    exact fail ⟨z.1,by omega⟩
  · rintro ⟨v,b⟩ eq
    have d := (diffBit (s := s) x hk (show n-1 < n by omega)).mpr ⟨v,by omega⟩
    exact d (congrArg (fun w => w.getLsbD (n-1)) eq)

/-- A zero field width is handled by an earlier return in this example.
    The two interacting counts here are ordinary natural numbers. -/
theorem field (p : BitVec 32) (b s : Nat) (hb : b ≤ 32) :
    (if b = 0 then 0#32 else ((p <<< 24) >>> (32-b)) <<< s) ≠
    (if b = 0 then 0#32 else ((p <<< 24).sshiftRight (32-b)) <<< s) ↔
    p.getLsbD 7 = true ∧ 0 < b ∧ b+s < 32 := by
  by_cases zero : b = 0
  · simp [zero]
  have sign : (p <<< 24).msb = p.getLsbD 7 := by
    rw [msb_eq_getLsbD_last, getLsbD_shiftLeft]
    rfl
  rw [if_neg zero,if_neg zero,afterLeft _ (by omega),sign]
  rw [show s < 32-b ↔ 0 < b ∧ b+s < 32 by omega]

/-- An arbitrary mask, possibly data-dependent, observes exactly the
    retained sign-fill bits. A common xor operand does not affect them. -/
theorem masked {n k : Nat} (x y m : BitVec n) (hk : k ≤ n) :
    ((y ^^^ (x >>> k)) &&& m) ≠ ((y ^^^ x.sshiftRight k) &&& m) ↔
      x.msb = true ∧ ∃ i, i < n ∧ n-k ≤ i ∧ m.getLsbD i = true := by
  have bit (i : Nat) (hi : i < n) :
      (((y ^^^ (x >>> k)) &&& m).getLsbD i ≠
        ((y ^^^ x.sshiftRight k) &&& m).getLsbD i) ↔
      (x.msb = true ∧ n-k ≤ i) ∧ m.getLsbD i = true := by
    have a := diffBit (s := 0) x hk hi
    simp only [BitVec.shiftLeft_zero,Nat.add_zero] at a
    rw [getLsbD_and,getLsbD_and,getLsbD_xor,getLsbD_xor,← a]
    cases m.getLsbD i <;> cases y.getLsbD i <;> simp
  constructor
  · intro h
    apply Classical.byContradiction
    intro fail
    apply h
    apply eq_of_getLsbD_eq
    intro i hi
    apply Classical.byContradiction
    intro d
    obtain ⟨⟨s,t⟩,b⟩ := (bit i hi).mp d
    exact fail ⟨s,i,hi,t,b⟩
  · rintro ⟨s,i,hi,t,b⟩ eq
    exact (bit i hi).mpr ⟨⟨s,t⟩,b⟩ (congrArg (fun z => z.getLsbD i) eq)

theorem maskedLow {n k d : Nat} (x y : BitVec n) (h : k+d ≤ n) :
    ((y ^^^ (x >>> k)) &&& (allOnes d).setWidth n) =
      ((y ^^^ x.sshiftRight k) &&& (allOnes d).setWidth n) := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨_,i,hi,t,b⟩ := (masked x y _ (show k ≤ n by omega)).mp bad
  rw [getLsbD_setWidth, getLsbD_of_ge _ _ (show d ≤ i by omega)] at b
  simp at b

theorem keepLSB {n k : Nat} (x : BitVec n) (h : k < n) :
    ((x >>> k) &&& (allOnes 1).setWidth n) =
      (x.sshiftRight k &&& (allOnes 1).setWidth n) := by
  simpa only [BitVec.zero_xor] using maskedLow (d := 1) x 0#n h

theorem zeroPad {a n : Nat} (x : BitVec a) (h : a < n) :
    (x.zeroExtend n).msb = false := by
  rw [msb_eq_getLsbD_last,zeroExtend,getLsbD_setWidth,getLsbD_of_ge _ _ (show a ≤ n-1 by omega)]
  simp

end MBA.Signedness
