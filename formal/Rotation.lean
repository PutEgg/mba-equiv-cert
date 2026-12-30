/- Logical shifts, funnel operations and equality outside the legal domain.
   All indices are natural numbers, bit zero is the least significant bit. -/
import Std

namespace MBA.Rotation
open BitVec

variable {n r i : Nat}

/-- Complementary shift count, including the zero case. -/
def back (n r : Nat) := (n-r) % n

theorem pairRight (x : BitVec n) (hr : r < n) :
    (x >>> r ||| x <<< back n r) = x.rotateRight r := by
  rw [rotateRight_def, Nat.mod_eq_of_lt hr, back]
  by_cases h : r = 0
  · subst r
    simp
  rw [Nat.mod_eq_of_lt (show n-r < n by omega)]

theorem pairLeft (x : BitVec n) (hr : r < n) :
    (x <<< r ||| x >>> back n r) = x.rotateLeft r := by
  rw [rotateLeft_def, Nat.mod_eq_of_lt hr, back]
  by_cases h : r = 0
  · subst r
    simp [BitVec.ushiftRight_eq_zero (show n ≤ n from Nat.le_refl n)]
  rw [Nat.mod_eq_of_lt (show n-r < n by omega)]

theorem funnelRight (x : BitVec n) (hr : r < n) :
    extractLsb' 0 n ((x ++ x) >>> r) = x.rotateRight r := by
  apply eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_extractLsb', getLsbD_ushiftRight, Nat.zero_add, getLsbD_append,
      getLsbD_rotateRight_of_lt hr]
  by_cases h : i < n-r
  · simp [hi,h,show r+i < n by omega]
  · simp [hi,h,show ¬ r+i < n by omega,show r+i-n = i-(n-r) by omega]

theorem funnelLeft (x : BitVec n) (hr : r < n) :
    extractLsb' n n ((x ++ x) <<< r) = x.rotateLeft r := by
  apply eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_extractLsb', getLsbD_shiftLeft, getLsbD_append, getLsbD_rotateLeft_of_le hr]
  by_cases h : i < r
  · simp [hi,h,show n+i < n+n by omega,show ¬ n+i < r by omega,
          show n+i-r = n-r+i by omega,show n-r+i < n by omega]
  · simp [hi,h,show n+i < n+n by omega,show ¬ n+i < r by omega,
          show ¬ n+i-r < n by omega,show n+i-r-n = i-r by omega]

theorem bitRight (x : BitVec n) (hr : r < n) (hi : i < n) :
    (x.rotateRight r).getLsbD i = x.getLsbD ((r+i)%n) := by
  rw [getLsbD_rotateRight_of_lt hr]
  by_cases h : i < n-r
  · simp [h,Nat.mod_eq_of_lt (show r+i < n by omega)]
  · rw [Nat.mod_eq_sub_mod (show r+i ≥ n by omega),
        Nat.mod_eq_of_lt (show r+i-n < n by omega), show r+i-n = i-(n-r) by omega]
    simp [h,hi]

/-- One true bit propagates along its entire rotation orbit. -/
theorem orbit (x : BitVec n) (hr : r < n)
    (step : ∀ a, a < n → x.getLsbD a = true → (x.rotateRight r).getLsbD a = true)
    (hi : i < n) (value : x.getLsbD i = true) (k : Nat) :
    x.getLsbD ((r*k+i)%n) = true := by
  induction k with
  | zero => simpa [Nat.mod_eq_of_lt hi] using value
  | succ k ih =>
    have h := Nat.mod_lt (r*k+i) (show n > 0 by omega)
    have next := step _ h ih
    rw [bitRight x hr h, Nat.add_mod_mod] at next
    rw [Nat.mul_succ,show r*k+r+i = r+(r*k+i) by omega]
    exact next

/-- Replacing an invalid right count by zero makes the raw equality
    equivalent to rotation invariance, before enforcing the domain. -/
theorem offDomain (x : BitVec n) (hr : r < n) :
    (x ||| x <<< back n r) = x.rotateRight r ↔ x = x.rotateRight r := by
  constructor
  · intro eq
    have step (a : Nat) (_ : a < n) (ha : x.getLsbD a = true) :
        (x.rotateRight r).getLsbD a = true := by
      rw [← eq,getLsbD_or,ha]
      rfl
    apply eq_of_getLsbD_eq
    intro i hi
    apply Bool.eq_iff_iff.mpr
    refine ⟨step i hi, ?_⟩
    intro h
    rw [bitRight x hr hi] at h
    have z := orbit x hr step (Nat.mod_lt (r+i) (by omega)) h (n-1)
    rw [Nat.add_mod_mod,show r*(n-1)+(r+i) = i+r*n by
          rw [← Nat.add_assoc, ← Nat.mul_succ, show (n-1).succ = n by omega]
          omega, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi] at z
    exact z
  · intro eq
    have a := (pairRight x hr).trans eq.symm
    calc
      _ = (x >>> r ||| x <<< back n r) ||| x <<< back n r :=
        congrArg (fun z => z ||| x <<< back n r) a.symm
      _ = _ := by rw [BitVec.or_assoc, BitVec.or_self, pairRight x hr]

/-- For a period dividing the width, the invariant words are exactly
    the assignments of a single bit to each residue class. -/
theorem classes (x : BitVec n) (hr : r < n) (hd : r ∣ n) :
    (x ||| x <<< back n r) = x.rotateRight r ↔
    ∀ i, i < n → x.getLsbD i = x.getLsbD (i%r) := by
  rw [offDomain x hr]
  constructor
  · intro h i hi
    have repeatBit (k : Nat) :
        x.getLsbD ((r*k + i%r)%n) = x.getLsbD (i%r) := by
      induction k with
      | zero => simp [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le i r) hi)]
      | succ k ih =>
        have m := Nat.mod_lt (r*k+i%r) (Nat.zero_lt_of_lt hr)
        have z := congrArg (fun a => BitVec.getLsbD a ((r*k+i%r)%n)) h
        dsimp at z
        rw [bitRight x hr m, Nat.add_mod_mod] at z
        rw [Nat.mul_succ,show r*k+r+i%r = r+(r*k+i%r) by omega, ← z, ih]
    have e := repeatBit (i/r)
    rw [Nat.add_comm, Nat.mod_add_div, Nat.mod_eq_of_lt hi] at e
    exact e
  · intro h
    apply eq_of_getLsbD_eq
    intro i hi
    rw [bitRight x hr hi, h i hi, h ((r+i)%n) (Nat.mod_lt _ (by omega)),
        Nat.mod_mod_of_dvd _ hd, Nat.add_mod_left]

/-- Recover the selected count without trusting the condition. -/
theorem chosen {c t : BitVec n} {k : Nat} (val : c.toNat = k) (bound : k < t.toNat) :
    (if ofBool (c.ult t) = 1#1 then c else 0#n).toNat = k := by
  have h : c.ult t = true := ult_iff_toNat_lt.mpr (val.symm ▸ bound)
  rw [h, if_pos (by rfl), val]

theorem low32 (c : BitVec 32) : (c &&& 31#32).toNat = c.toNat%32 := by
  rw [toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod c.toNat 5

theorem low64 (c : BitVec 32) :
    ((c &&& 63#32).zeroExtend 64).toNat = c.toNat%64 := by
  have a : (c &&& 63#32).toNat = c.toNat%64 := by
    rw [toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod c.toNat 6
  change ((c &&& 63#32).setWidth 64).toNat = _
  rw [toNat_setWidth, a, Nat.mod_eq_of_lt (show c.toNat % 64 < 2^64 by omega)]

theorem back32 (c : BitVec 32) {z : BitVec 32} (h : z = 0#32 ∨ z = 32#32) :
    ((z-c) &&& 31#32).toNat = back 32 (c.toNat%32) := by
  have a := c.isLt
  rw [low32, toNat_sub, back]
  rcases h with rfl | rfl <;> simp only [toNat_ofNat] <;> omega

theorem back64 (c : BitVec 32) :
    (((64#32-c) &&& 63#32).zeroExtend 64).toNat = back 64 (c.toNat%64) := by
  have a := c.isLt
  rw [low64, toNat_sub, back, toNat_ofNat]
  omega

end MBA.Rotation
