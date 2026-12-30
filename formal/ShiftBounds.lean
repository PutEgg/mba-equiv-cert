/- Ordinary Lean proofs used to recheck one additional observation.
   All bounds are hypotheses to be proved in the original context. -/
import Word
import Columns

namespace MBA.ShiftBounds
open BitVec Columns

variable {n : Nat}

theorem count {c : BitVec n} (h : c.ult (BitVec.ofNat n n) = true) : c.toNat < n :=
  Nat.lt_of_lt_of_le (ult_iff_toNat_lt.mp h) (by rw [toNat_ofNat]; exact Nat.mod_le _ _)

theorem low (x : BitVec n) (k m : Nat) (h : k + m ≤ n) :
    (x.sshiftRight k).setWidth m = (x >>> k).setWidth m := by
  ext i hi
  have b : i < n := by omega
  rw [getElem_setWidth, getElem_setWidth, getLsbD_eq_getElem b, getLsbD_eq_getElem b,
    getElem_sshiftRight b, getElem_ushiftRight, dif_pos (by omega)]
  exact (getLsbD_eq_getElem _).symm

theorem odd (x c : BitVec n) (h : c.ult (BitVec.ofNat n n) = true) :
    (x >>> c.toNat).setWidth 1 + (x.sshiftRight c.toNat).setWidth 1 = 0#1 := by
  rw [low x _ 1 (count h)]
  exact (by decide : ∀ a : BitVec 1, a+a = 0#1) _

theorem positive (x : BitVec n) (k : Nat) (h : x.msb = false) :
    x.sshiftRight k = x >>> k := by
  apply eq_of_toNat_eq
  simp only [toNat_sshiftRight, h, Bool.false_eq_true, ↓reduceIte, toNat_ushiftRight]

theorem ones (n k : Nat) : (allOnes n).sshiftRight k = allOnes n := by
  apply eq_of_toNat_eq
  cases h : (allOnes n).msb
  · have z : n = 0 := by
      apply Classical.byContradiction
      intro hn
      have bit := BitVec.getElem_allOnes (i := n-1) (v := n) (by omega)
      rw [msb_eq_getLsbD_last, getLsbD_eq_getElem (by omega), bit] at h
      contradiction
    subst n
    simp
  simp [toNat_sshiftRight, h]

theorem choose {x y : BitVec n} {p q : Nat} (c : Prop) [Decidable c]
    (a : U x p) (b : U y q) : U (if c then x else y) (max p q) := by
  constructor
  split
  · exact Nat.le_trans a.valid (Nat.le_max_left _ _)
  · exact Nat.le_trans b.valid (Nat.le_max_right _ _)

theorem bor {x y : BitVec n} {p q : Nat} (m : Nat) (a : U x p) (b : U y q)
    (ha : p < 2^m) (hb : q < 2^m) : U (x ||| y) (2^m-1) := by
  constructor
  rw [toNat_or]
  exact Nat.le_sub_one_of_lt (Nat.or_lt_two_pow (Nat.lt_of_le_of_lt a.valid ha)
    (Nat.lt_of_le_of_lt b.valid hb))

theorem includes {x : BitVec n} {p : Nat} (a : U x p) (m : Nat) (h : p+m ≤ n) :
    x.toNat + m ≤ n := Nat.le_trans (Nat.add_le_add_right a.valid _) h

theorem aligned {x : BitVec n} (r m : Nat) (h : x.ult (BitVec.ofNat n n) = true)
    (z : x.toNat % r = 0) (ok : 0 < r ∧ r ∣ n ∧ m ≤ r) : x.toNat + m ≤ n := by
  have lt := count h
  obtain ⟨p, ⟨a, ha⟩, b⟩ := ok
  obtain ⟨d, hd⟩ := Nat.dvd_of_mod_eq_zero z
  rw [hd, ha] at lt ⊢
  have g : d < a := (Nat.mul_lt_mul_left p).mp lt
  have i := Nat.mul_le_mul_left r (show d+1 ≤ a from g)
  rw [Nat.mul_add, Nat.mul_one] at i
  omega

/-- The two shifts of the most negative word are additive inverses. -/
theorem least (k : Nat) (hk : k < n) :
    (intMin n >>> k) + (intMin n).sshiftRight k = 0#n := by
  have pos : 0 < n := by omega
  have two : 2^n = 2^(n-1)*2 := by
    rw [← Nat.pow_succ, show (n-1).succ = n by omega]
  have lt : 2^(n-1) < 2^n := by
    have p := Nat.two_pow_pos (n-1)
    omega
  let r := 2^(n-1-k)
  have p := Nat.two_pow_pos k
  have split : r * 2^k = 2^(n-1) := Nat.pow_sub_mul_pow _ (by omega)
  have half : 2^(n-1) / 2^k = r := Nat.div_eq_of_eq_mul_left p split.symm
  have ge : 2^k ≤ 2^(n-1) := Nat.pow_le_pow_right (by decide) (by omega)
  have down : (2^n - 1 - 2^(n-1)) / 2^k = r-1 := by
    rw [Nat.div_eq_iff p, Nat.sub_mul, split, Nat.one_mul]
    omega
  apply eq_of_toNat_eq
  rw [toNat_add, toNat_ushiftRight, toNat_sshiftRight, msb_intMin,
    if_pos (decide_eq_true pos), toNat_intMin, Nat.mod_eq_of_lt lt,
    Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, half, down, toNat_zero]
  have hr : 0 < r := Nat.two_pow_pos _
  have maxr : r ≤ 2^(n-1) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [show r + (2^n - 1 - (r-1)) = 2^n by omega, Nat.mod_self]

theorem alignLeft (x : BitVec n) (k : Nat) (h : k ≤ n) :
    (x <<< k).toNat % 2^k = 0 := by
  rw [toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 h)]
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_left _ _)

theorem alignCrop {x : BitVec n} (k m : Nat) (h : k ≤ m)
    (a : x.toNat % 2^k = 0) : (x.setWidth m).toNat % 2^k = 0 := by
  rw [toNat_setWidth, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 h), a]

theorem alignMask {x : BitVec n} (y : BitVec n) (k : Nat)
    (a : x.toNat % 2^k = 0) : (x &&& y).toNat % 2^k = 0 := by
  rw [toNat_and, Nat.and_mod_two_pow, a, Nat.zero_and]

theorem maxNonneg {x y : BitVec n} (h : y.msb = false) :
    (if x.slt y then y else x).msb = false := by
  split
  · exact h
  next s =>
    rw [slt_iff_toInt_lt] at s
    rw [msb_eq_toInt, decide_eq_false_iff_not] at h ⊢
    omega

theorem addNonneg {x y : BitVec n} (hx : x.msb = false) (hy : y.msb = false)
    (h : x.saddOverflow y = false) : (x+y).msb = false := by
  rw [saddOverflow_eq, hx, hy] at h
  simpa using h

theorem backSign {x y : BitVec n} {k : Nat} (h : x.sshiftRight k = y) :
    x.msb = y.msb := by
  rw [← h, msb_sshiftRight]

theorem cropLow {s : Nat} {x : BitVec n} (h : (x.zeroExtend s).ult (BitVec.ofNat s s) = true)
    (large : n ≤ s) : x.toNat < s := by
  have lt := count h
  rw [zeroExtend, toNat_setWidth, Nat.mod_eq_of_lt
    (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) large))] at lt
  exact lt

theorem subBound {x y : BitVec n} (h : x.usubOverflow y = false) :
    (x-y).toNat = x.toNat - y.toNat := by
  rw [usubOverflow, decide_eq_false_iff_not] at h
  exact toNat_sub_of_le (BitVec.not_lt.mp (fun g => h (lt_def.mp g)))

theorem noWrap {x y : BitVec n} (h : x.uaddOverflow y = false) :
    (x+y).toNat = x.toNat + y.toNat := by
  rw [toNat_add, Nat.mod_eq_of_lt]
  simp [uaddOverflow] at h
  omega

theorem signCorrection (x : BitVec 64) :
    let s := x >>> 63
    let c := (s + 9#64).toNat
    s * 18014398509481984#64 + x.sshiftRight c = x >>> c := by
  intro s c
  have ix := x.isLt
  have rs : s.toNat = x.toNat / 9223372036854775808 := by
    rw [show s = x >>> 63 by rfl, toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have rc : c = (s.toNat + 9) % 18446744073709551616 := by
    dsimp only [c]
    rw [toNat_add]
    rfl
  apply eq_of_toNat_eq
  rw [toNat_add, toNat_mul, toNat_sshiftRight, toNat_ushiftRight x c, msb_eq_decide]
  simp only [decide_eq_true_eq]
  split
  · have le : s.toNat = 1 := by omega
    rw [show c = 10 by rw [rc, le], le, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
        toNat_ofNat]
    omega
  · rw [show s.toNat = 0 by omega, Nat.zero_mul]
    simpa using Nat.mod_eq_of_lt (show x.toNat >>> c < 2^64 from
      Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) ix)

/-- Mutually constrained counts. The source requires both shifts to be legal. -/
theorem opposite (x : BitVec 32) (m : BitVec 32)
    (a : (x-m).toNat < 64) (b : (m-x).toNat < 64) : (x-m).toNat = 0 := by
  have h := x.isLt
  have d := m.isLt
  simp only [toNat_sub] at a b ⊢
  omega

theorem smallIndex (x : BitVec 32) (y : BitVec 32) (p : BitVec 64)
    (a : (x + 4294967234#32).toNat < 64)
    (b : (62#32-x).toNat < 64) (e : y = x + 4294967234#32) :
    p.sshiftRight (y.zeroExtend 64).toNat = p >>> (y.zeroExtend 64).toNat := by
  have flip : x + 4294967234#32 = x - 62#32 := by
    rw [BitVec.sub_eq_add_neg]; rfl
  rw [flip] at a e
  rw [e, zeroExtend, toNat_setWidth, opposite x _ a b]
  simp

theorem caseSmall (x : BitVec 32) :
    (if ofBool (x.ult 4#32) = 1#1 then x else x >>> 2).msb = false := by
  cases h : x.ult 4#32
  · simp [ofBool, msb_ushiftRight]
  · have lt := ult_iff_toNat_lt.mp h
    have hx : U x 3 := ⟨Nat.le_of_lt_succ lt⟩
    simpa [ofBool] using U.nneg hx (by decide)

theorem legalSum {x y : BitVec 64} (h : ((x+y) >>> 16).ult 64#64 = true)
    (v : x.uaddOverflow y = false) : y.msb = false := by
  have c := count h
  rw [toNat_ushiftRight, Nat.shiftRight_eq_div_pow, noWrap v] at c
  rw [msb_eq_decide, decide_eq_false_iff_not]
  omega

theorem clipped {x : BitVec 8} (h : 9 ≤ x.toNat)
    (v : (9#32).usubOverflow ((x >>> 1).zeroExtend 32) = false) :
    (9#32 - (x >>> 1).zeroExtend 32).toNat + 27 ≤ 32 := by
  have k := x.isLt
  rw [subBound v, zeroExtend, toNat_setWidth, toNat_ushiftRight, Nat.shiftRight_eq_div_pow, toNat_ofNat]
  omega

end MBA.ShiftBounds
