/- Standalone facts for acyclic control-flow comparisons.
   No tactics using native certificates are needed. -/
import ShiftBounds

namespace MBA.Paths
open BitVec Columns ShiftBounds

theorem signedUpper (x : BitVec 32) : (31#32).slt x = (32#32).sle x := by
  apply Bool.eq_iff_iff.mpr
  have a : (31#32).toInt = 31 := by decide
  have b : (32#32).toInt = 32 := by decide
  simp only [BitVec.slt, BitVec.sle, decide_eq_true_eq, a, b]
  omega

theorem signedLower (x : BitVec 32) : x.slt 4294967265#32 = x.sle 4294967264#32 := by
  apply Bool.eq_iff_iff.mpr
  have a : (4294967265#32).toInt = -31 := by decide
  have b : (4294967264#32).toInt = -32 := by decide
  simp only [BitVec.slt, BitVec.sle, decide_eq_true_eq, a, b]
  omega

theorem signTest (x : BitVec 64) : (18446744073709551615#64).slt x = (0#64).sle x := by
  apply Bool.eq_iff_iff.mpr
  have a : (18446744073709551615#64).toInt = -1 := by decide
  simp only [BitVec.slt, BitVec.sle, decide_eq_true_eq, a, toInt_zero]
  omega

theorem signedPositive (x : BitVec 64) (b : ofBool ((0#64).sle x) = 1#1) :
    x.msb = false := by
  have h : (0#64).sle x = true := by
    cases p : (0#64).sle x
    · rw [p] at b
      contradiction
    · rfl
  rw [BitVec.sle, decide_eq_true_eq, toInt_zero] at h
  rw [msb_eq_toInt, decide_eq_false_iff_not]
  omega

theorem smallSign (x : BitVec 32) (h : (x.zeroExtend 64).ult 64#64 = true) :
    (0#32).sle x = true := by
  have ok := cropLow h (by decide)
  have nn : x.msb = false := U.nneg (p := 63) ⟨Nat.le_of_lt_succ ok⟩ (by decide)
  rw [BitVec.sle, decide_eq_true_eq, toInt_zero, toInt_eq_toNat_of_msb nn]
  omega

theorem reuseGuard (x : BitVec 32) (g : BitVec 1) :
    (g &&& ofBool ((0#32).sle x)) &&& ofBool ((x.zeroExtend 64).ult 64#64) =
    g &&& ofBool ((x.zeroExtend 64).ult 64#64) := by
  cases h : (x.zeroExtend 64).ult 64#64
  · simp [ofBool]
  · rw [smallSign x h]
    exact (by decide : ∀ t : BitVec 1, (t &&& ofBool true) &&& ofBool true = t &&& ofBool true) g

theorem dropGuard (x : BitVec 32) :
    ofBool ((0#32).sle x) &&& ofBool ((x.zeroExtend 64).ult 64#64) =
    ofBool ((x.zeroExtend 64).ult 64#64) := by
  cases h : (x.zeroExtend 64).ult 64#64
  · simp [ofBool]
  · rw [smallSign x h]
    decide

theorem splitSign (x : BitVec 64) :
    (0#32 - (ofBool (x.slt 0#64)).zeroExtend 32).signExtend 64 =
    x.sshiftRight 63 := by
  rw [sign64]
  cases h : x.slt 0#64 <;> decide

theorem maskAbove (x : BitVec 32) :
    (31#32).ult (x &&& 63#32) = (32#32).sle (x &&& 63#32) := by
  have h : (x &&& 63#32).msb = false := U.nneg (U.land (U.top x) (U.num 32 63)) (by decide)
  apply Bool.eq_iff_iff.mpr
  have c : (32#32).toInt = 32 := by decide
  simp only [ult_iff_toNat_lt, BitVec.sle, decide_eq_true_eq, toNat_ofNat, c, toInt_eq_toNat_of_msb h]
  omega

/-- A two-way exit becomes the default. Control bits are arbitrary.
    Only the positive arm needs an implication about its value. -/
theorem rejoin {V : Type} (a b c d : BitVec 1) (s z l p q r : V) (hp : d = 1#1 → p = q) :
    let low := (a ^^^ 1#1) &&& b
    let mid := (a ^^^ 1#1) &&& (b ^^^ 1#1)
    let left := mid &&& c
    let right := mid &&& (c ^^^ 1#1)
    let pos := right &&& d
    let neg := right &&& (d ^^^ 1#1)
    (if a = 1#1 then s else if low = 1#1 then z else if left = 1#1 then l
     else if pos = 1#1 then p else r) =
    (if a = 1#1 then s else if left = 1#1 then l else if pos = 1#1 then q
     else if neg = 1#1 then r else z) := by
  have bit : ∀ x : BitVec 1, x = 0#1 ∨ x = 1#1 := by decide
  rcases bit a with h|h <;> subst a
  · rcases bit b with h|h <;> subst b
    · rcases bit c with h|h <;> subst c
      · rcases bit d with h|h <;> subst d
        · rfl
        · exact hp rfl
      · rfl
    · rcases bit c with h|h <;> subst c <;> rcases bit d with h|h <;> subst d <;> rfl
  · rfl

theorem complementLeft {w : Nat} (c : Nat) :
    ((allOnes w <<< c) ^^^ allOnes w) = (1#w <<< c) - 1#w := by
  rw [xor_allOnes, ← neg_one_eq_allOnes, shiftLeft_eq_mul_twoPow, BitVec.neg_mul,
      not_neg, mul_twoPow_eq_shiftLeft]

theorem lowProduct64 (x y : BitVec 64) :
    ((x.setWidth 32) * (y.setWidth 32)).setWidth 64 = (x*y) &&& 4294967295#64 := by
  rw [Word.lowProduct x y (by decide)]
  let v := View.var (x*y)
  exact View.equal ((v.resize 32).resize 64) (v.land (View.num 64 4294967295)) (by rfl)

theorem andLeft (x : BitVec 1) : 1#1 &&& x = x := by revert x; decide
theorem andRight (x : BitVec 1) : x &&& 1#1 = x := by revert x; decide
theorem idem (x : BitVec 1) : x &&& x = x := by revert x; decide
theorem invertTwice (x : BitVec 1) : (x ^^^ 1#1) ^^^ 1#1 = x := by revert x; decide
theorem predicate {n : Nat} {x y : BitVec n} (h : x = y) : ofBool (x == y) = 1#1 := by
  rw [h, beq_self_eq_true]
  rfl
theorem one (v : BitVec 1) (h : (v ^^^ 1#1).ult 1#1 = true) : v = 1#1 :=
  (by decide : ∀ x : BitVec 1, (x ^^^ 1#1).ult 1#1 = true → x = 1#1) v h
theorem beqSwap {n : Nat} (x y : BitVec n) : (x != y) = !(x == y) := rfl
theorem msbFree {n : Nat} {x : BitVec n} (h : x.msb = false) :
    ofBool ((0#n).sle x) = 1#1 := by
  have a : (0#n).sle x = true := by
    rw [BitVec.sle, decide_eq_true_eq, toInt_zero, toInt_eq_toNat_of_msb h]
    omega
  rw [a]
  rfl

/-- Equality of a shifted predicate and a one-hot test. -/
theorem bitTest (x : BitVec 64) (k : Nat) (h : k < 64) :
    ((x &&& (1#64 <<< k)) != 0#64) = (((x >>> k) &&& 1#64) != 0#64) := by
  have l : x &&& (1#64 <<< k) = 0#64 ↔ x.getLsbD k = false := by
    constructor
    · intro hz
      have t := congrArg (fun v : BitVec 64 => v.getLsbD k) hz
      simpa [getLsbD_and, getLsbD_shiftLeft, getLsbD_one, h] using t
    · intro hz
      apply eq_of_getLsbD_eq
      intro i hi
      by_cases g : i = k
      · subst i
        simp [getLsbD_and, hz]
      · simp [hi]
        omega
  have r : (x >>> k) &&& 1#64 = 0#64 ↔ x.getLsbD k = false := by
    constructor
    · intro hz
      have t := congrArg (fun v : BitVec 64 => v.getLsbD 0) hz
      simpa [getLsbD_and, getLsbD_one, getLsbD_ushiftRight] using t
    · intro hz
      apply eq_of_getLsbD_eq
      intro i hi
      by_cases g : i = 0
      · subst i
        simp [hz]
      · simp [getLsbD_and, getLsbD_one, g]
  apply Bool.eq_iff_iff.mpr
  simp [l, r]

theorem flagBit (x : BitVec 64) :
    ((x.setWidth 32 >>> 1) &&& 1#32) =
       (ofBool ((x &&& 2#64) != 0#64)).zeroExtend 32 := by
  have atOne := bitTest x 1 (by decide)
  rw [show 2#64 = 1#64 <<< 1 by rfl, atOne]
  let v := View.var x
  have y : ((x.setWidth 32 >>> 1) &&& 1#32) =
      (((x >>> 1) &&& 1#64).setWidth 1).setWidth 32 :=
    View.equal (((v.resize 32).lshr 1).land (View.num 32 1))
      ((((v.lshr 1).land (View.num 64 1)).resize 1).resize 32) (by rfl)
  have z : ((x >>> 1) &&& 1#64).toNat ≤ 1 := (U.land (U.top _) (U.num 64 1)).valid
  rw [y]
  generalize ((x >>> 1) &&& 1#64) = a at z ⊢
  have p : a = 0#64 ∨ a = 1#64 := by
    have e : a.toNat = 0 ∨ a.toNat = 1 := by omega
    exact e.imp (fun h => eq_of_toNat_eq h) (fun h => eq_of_toNat_eq h)
  rcases p with e|e <;> subst a <;> decide

theorem upperHalf (x : BitVec 64) :
    (4294967295#64).ult x = ((x &&& 18446744069414584320#64) != 0#64) := by
  let v := View.var x
  have m : x &&& 18446744069414584320#64 = ((x >>> 32) <<< 32) :=
    View.equal (v.land (View.num 64 18446744069414584320)) ((v.lshr 32).shl 32) (by rfl)
  have g : ((x >>> 32) <<< 32) = 0#64 ↔ (x >>> 32) = 0#64 := by
    constructor
    · intro h
      have t : (((x >>> 32) <<< 32) >>> 32) = (x >>> 32) :=
        View.equal (((v.lshr 32).shl 32).lshr 32) (v.lshr 32) (by rfl)
      rw [← t,h]
      rfl
    · intro h
      rw [h]
      rfl
  rw [m]
  apply Bool.eq_iff_iff.mpr
  have zz : (x >>> 32) = 0#64 ↔ x.toNat / 2^32 = 0 := by
    rw [← Nat.shiftRight_eq_div_pow, ← toNat_ushiftRight]
    exact ⟨fun h => by rw [h, toNat_zero], fun h => eq_of_toNat_eq h⟩
  simp [ult_iff_toNat_lt, g, zz, toNat_ofNat]
  omega

theorem carryOK {n : Nat} {x y : BitVec n} {p q : Nat}
    (a : U x p) (b : U y q) (fits : p+q < 2^(n-1)) :
    ofBool (x.ule (x+y)) = 1#1 ∧
    ofBool ((0#n).sle ((x ^^^ (x+y)) &&& (y ^^^ (x+y)))) = 1#1 := by
  have left := U.nneg a (by omega)
  have good := U.nneg (U.add a b) fits
  constructor
  · have c : x.ule (x+y) = true := by
      rw [ule_iff_toNat_le, noWrap (U.uadd a b (Nat.lt_of_lt_of_le fits
        (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))))]
      omega
    rw [c]
    rfl
  · apply msbFree
    simp only [msb_and, msb_xor, left, good]
    rfl

theorem selectScaled (z : Bool) (n : BitVec 32) :
    (if ofBool z = 1#1 then 0#32 else n) = (ofBool (!z)).zeroExtend 32 * n := by
  cases z
  · exact (BitVec.one_mul n).symm
  · exact BitVec.zero_mul.symm

theorem scale (b : BitVec 1) (s : Nat) :
    b.zeroExtend 32 * (twoPow 32 s) = b.zeroExtend 32 <<< s :=
  mul_twoPow_eq_shiftLeft _ _

theorem pick (x y : BitVec 64) (h : x = y) :
    (if ofBool (x.ult 64#64) = 1#1 then x else 0#64) =
    (if ofBool (y.ult 64#64) = 1#1 then y else 0#64) := by rw [h]

theorem onSmall (x : BitVec 32) {p : Nat} (a : U x p) (h : p < 64) :
    ofBool ((x.zeroExtend 64).ult 64#64) = 1#1 := by
  have t : (x.zeroExtend 64).ult 64#64 = true :=
    ult_iff_toNat_lt.mpr (Nat.lt_of_le_of_lt (U.crop a 64).valid
      (Nat.lt_of_le_of_lt (Nat.min_le_left _ _) h))
  rw [t]
  rfl

theorem shiftOne {k : Nat} (h : k < 64) : ((1#64 <<< k) >>> k) = 1#64 := by
  apply eq_of_toNat_eq
  have e : (1#64).toNat = 1 := rfl
  rw [toNat_ushiftRight, Nat.shiftRight_eq_div_pow, toNat_shiftLeft, Nat.shiftLeft_eq, e,
    Nat.one_mul, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) h),
    Nat.div_self (Nat.two_pow_pos _)]

theorem shiftOneSigned {k : Nat} (h : k < 63) :
    (1#64 <<< k).sshiftRight k = 1#64 := by
  rw [sshiftRight_eq_of_msb_false, shiftOne (by omega)]
  apply U.nneg (U.shl (U.num 64 1) k)
  rw [Nat.one_mul]
  exact Nat.pow_lt_pow_right (by decide) h

theorem validFlag (x : BitVec 1) (hx : x = 1#1) :
    (x ^^^ 1#1).ult 1#1 = true := by rw [hx]; decide

theorem octet (x : BitVec 32) :
    (x+7#32) &&& 7#32 = (x-1#32) &&& 7#32 := by
  have e : (x+7#32).setWidth 3 = (x-1#32).setWidth 3 := by
    rw [BitVec.sub_eq_add_neg, setWidth_add _ _ (by decide), setWidth_add _ _ (by decide)]
    rfl
  have m (y : BitVec 32) : y &&& 7#32 = (y.setWidth 3).setWidth 32 :=
    View.equal ((View.var y).land (View.num 32 7)) (((View.var y).resize 3).resize 32) (by rfl)
  rw [m,m,e]

theorem octetShift (x : BitVec 32) :
    ((x <<< 3) + 56#32) &&& 56#32 = ((x-1#32) &&& 7#32) <<< 3 := by
  rw [← octet, show (x <<< 3) + 56#32 = (x + 7#32) <<< 3 by
    rw [shiftLeft_add_distrib]; rfl]
  let t := View.var (x + 7#32)
  exact View.equal ((t.shl 3).land (View.num 32 56)) ((t.land (View.num 32 7)).shl 3) (by rfl)

theorem signedAddGuard (x y : BitVec 32) (hx : x.toInt < 262144) (a : U y 56) :
    ofBool ((0#32).sle ((x ^^^ (x+y)) &&& (y ^^^ (x+y)))) = 1#1 := by
  apply msbFree
  have hy := U.nneg a (by decide)
  rw [msb_and, msb_xor, msb_xor, hy]
  cases h : x.msb
  · rw [toInt_eq_toNat_of_msb h] at hx
    have sm : U x 262143 := ⟨by omega⟩
    rw [U.nneg (U.add sm a) (by decide)]
    rfl
  · cases (x+y).msb <;> rfl

theorem extendBound (x : BitVec 16) : (x.signExtend 32).toInt < 262144 := by
  rw [toInt_signExtend_of_le (by decide)]
  have hi := toInt_lt (x := x)
  omega

theorem leftBound (x : BitVec 16) {y : BitVec 32}
    (h : y.sshiftRight 3 = x.signExtend 32) : y.toInt < 262144 := by
  have hi := toInt_lt (x := x)
  have t := congrArg BitVec.toInt h
  rw [toInt_signExtend_of_le (by decide), toInt_sshiftRight, Int.shiftRight_eq_div_pow] at t
  omega

theorem maskLeft (x : BitVec 64) (k : Nat) (h : k < 64) :
    ((((1#64 <<< k) &&& 255#64) &&& x) != 0#64) =
      ((((x &&& 255#64) >>> k) &&& 1#64).setWidth 8 != 0#8) := by
  have arrange : ((1#64 <<< k) &&& 255#64) &&& x = (x &&& 255#64) &&& (1#64 <<< k) := by
    rw [BitVec.and_comm _ x, ←BitVec.and_assoc, BitVec.and_comm _ (255#64), BitVec.and_assoc,
      BitVec.and_comm _ (1#64 <<< k)]
    ac_rfl
  rw [arrange, bitTest _ _ h]
  let v := View.var ((x &&& 255#64) >>> k)
  have narrow : ((((x &&& 255#64) >>> k) &&& 1#64).setWidth 8).setWidth 64 =
      (((x &&& 255#64) >>> k) &&& 1#64) :=
    View.equal (((v.land (View.num 64 1)).resize 8).resize 64) (v.land (View.num 64 1)) (by rfl)
  generalize (((x &&& 255#64) >>> k) &&& 1#64) = z at narrow ⊢
  apply Bool.eq_iff_iff.mpr
  have cut : z = 0#64 ↔ z.setWidth 8 = 0#8 := by
    constructor
    · intro hz
      rw [hz]
      rfl
    · intro hz
      rw [← narrow, hz]
      rfl
  simp [cut]

theorem maskRight (x : BitVec 64) (k : Nat) (h : k < 8) :
    ((x &&& (1#64 <<< k)) != 0#64) =
      ((((x &&& 255#64) >>> k) &&& 1#64).setWidth 8 != 0#8) := by
  have clipped : (1#64 <<< k) &&& 255#64 = (1#64 <<< k) := by
    have val : (1#64 <<< k).toNat < 2^8 := by
      have b := (U.shl (U.num 64 1) k).valid
      rw [Nat.one_mul] at b
      exact Nat.lt_of_le_of_lt b (Nat.pow_lt_pow_right (by decide) h)
    let t := View.var (1#64 <<< k)
    have eq : (1#64 <<< k) &&& 255#64 = ((1#64 <<< k).setWidth 8).setWidth 64 :=
      View.equal (t.land (View.num 64 255)) ((t.resize 8).resize 64) (by rfl)
    rw [eq]
    apply eq_of_toNat_eq
    rw [toNat_setWidth, toNat_setWidth, Nat.mod_eq_of_lt val, Nat.mod_eq_of_lt (BitVec.isLt _)]
  rw [← maskLeft x k (by omega), clipped, BitVec.and_comm]

end MBA.Paths
