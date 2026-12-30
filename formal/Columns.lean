/- Kernel-checkable reflection for bit permutations, masks and shifts.
   Each output bit is constant or carries a Boolean expression. Only
   constants control evaluation, so an input bit need never be inspected. -/
import Std

namespace MBA.Columns
inductive Digit where
  | z
  | o
  | atom (x : Bool)

namespace Digit
def read : Digit → Bool
  | .z => false
  | .o => true
  | .atom b => b

def lit (b : Bool) : Digit := if b then .o else .z

def neg : Digit → Digit
  | .z => .o
  | .o => .z
  | .atom a => .atom (!a)

def land : Digit → Digit → Digit
  | .z, _ | _, .z => .z
  | .o, b | b, .o => b
  | .atom a, .atom b => .atom (a && b)

def lor : Digit → Digit → Digit
  | .o, _ | _, .o => .o
  | .z, b | b, .z => b
  | .atom a, .atom b => .atom (a || b)

def lxor : Digit → Digit → Digit
  | .z, b | b, .z => b
  | .o, b | b, .o => neg b
  | .atom a, .atom b => .atom (a ^^ b)

@[simp] theorem read_z : read z = false := rfl
@[simp] theorem read_lit (b : Bool) : (lit b).read = b := by cases b <;> rfl
@[simp] theorem read_land (a b : Digit) : (land a b).read = (a.read && b.read) := by
  cases a <;> cases b <;> simp [read, land]
@[simp] theorem read_lor (a b : Digit) : (lor a b).read = (a.read || b.read) := by
  cases a <;> cases b <;> simp [read, lor]
@[simp] theorem read_lxor (a b : Digit) : (lxor a b).read = (a.read ^^ b.read) := by
  cases a <;> cases b <;> simp [read, lxor, neg]

end Digit

structure View {w : Nat} (x : BitVec w) where
  bit : Nat → Digit
  spec : ∀ i, (bit i).read = x.getLsbD i

namespace View
variable {w v : Nat} {x y : BitVec w} {z : BitVec v}

def var (a : BitVec w) : View a where
  bit i := if i < w then .atom (a.getLsbD i) else .z
  spec i := by
    split
    · rfl
    · rename_i h
      rw [BitVec.getLsbD_of_ge a i (by omega)]
      rfl

def num (n a : Nat) : View (BitVec.ofNat n a) where
  bit i := Digit.lit (decide (i < n) && a.testBit i)
  spec i := by rw [Digit.read_lit, BitVec.getLsbD_ofNat]

def land (a : View x) (b : View y) : View (x &&& y) where
  bit i := (a.bit i).land (b.bit i)
  spec i := by rw [Digit.read_land, a.spec, b.spec, BitVec.getLsbD_and]

def lor (a : View x) (b : View y) : View (x ||| y) where
  bit i := (a.bit i).lor (b.bit i)
  spec i := by rw [Digit.read_lor, a.spec, b.spec, BitVec.getLsbD_or]

def lxor (a : View x) (b : View y) : View (x ^^^ y) where
  bit i := (a.bit i).lxor (b.bit i)
  spec i := by rw [Digit.read_lxor, a.spec, b.spec, BitVec.getLsbD_xor]

def shl (a : View x) (s : Nat) : View (x <<< s) where
  bit i := if i < w then if i < s then .z else a.bit (i-s) else .z
  spec i := by
    rw [BitVec.getLsbD_shiftLeft]
    by_cases h : i < w <;> by_cases r : i < s <;> simp [h, r, a.spec]

def lshr (a : View x) (s : Nat) : View (x >>> s) where
  bit i := a.bit (s+i)
  spec i := by rw [a.spec, BitVec.getLsbD_ushiftRight]

def ashr (a : View x) (s : Nat) : View (x.sshiftRight s) where
  bit i := if w ≤ i then .z else if s+i < w then a.bit (s+i) else a.bit (w-1)
  spec i := by
    rw [BitVec.getLsbD_sshiftRight, BitVec.msb_eq_getLsbD_last]
    by_cases h : w ≤ i <;> by_cases r : s+i < w <;> simp [h, r, a.spec]

def resize (a : View x) (n : Nat) : View (x.setWidth n) where
  bit i := if i < n then a.bit i else .z
  spec i := by
    rw [BitVec.getLsbD_setWidth]
    by_cases h : i < n <;> simp [h, a.spec]

def sext (a : View x) (n : Nat) : View (x.signExtend n) where
  bit i := if i < n then if i < w then a.bit i else a.bit (w-1) else .z
  spec i := by
    rw [BitVec.getLsbD_signExtend, BitVec.msb_eq_getLsbD_last]
    by_cases h : i < n <;> by_cases r : i < w <;> simp [h, r, a.spec]

def portion (a : View x) (s n : Nat) : View (BitVec.extractLsb' s n x) where
  bit i := if i < n then a.bit (s+i) else .z
  spec i := by
    rw [BitVec.getLsbD_extractLsb']
    by_cases h : i < n <;> simp [h, a.spec]

def join (a : View x) (b : View z) : View (x ++ z) where
  bit i := if i < v then b.bit i else a.bit (i-v)
  spec i := by
    rw [BitVec.getLsbD_append]
    split <;> simp [a.spec, b.spec]

def take (a : Nat → Digit) : Nat → List Bool
  | 0 => []
  | n+1 => (a n).read :: take a n

private theorem atBit {a b : Nat → Digit} {n : Nat}
    (h : take a n = take b n) (i : Nat) (hi : i < n) : (a i).read = (b i).read := by
  induction n with
  | zero => omega
  | succ n ih =>
    have h' := List.cons.inj h
    by_cases he : i = n
    · rw [he]
      exact h'.1
    · exact ih h'.2 (by omega)

theorem equal (a : View x) (b : View y) (h : take a.bit w = take b.bit w) : x = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [← a.spec, ← b.spec]
  exact atBit h i hi
end View
end MBA.Columns

namespace MBA.Columns
/-- The numerical bound is an index. This keeps its arithmetic closed. -/
structure U {w : Nat} (x : BitVec w) (m : Nat) : Prop where
  valid : x.toNat ≤ m

namespace U
variable {w p q : Nat} {x y : BitVec w}

theorem top (x : BitVec w) : U x (2^w-1) :=
  ⟨Nat.le_sub_one_of_lt x.isLt⟩

theorem num (w n : Nat) : U (BitVec.ofNat w n) n :=
  ⟨by rw [BitVec.toNat_ofNat]; exact Nat.mod_le _ _⟩

theorem land (a : U x p) (b : U y q) : U (x &&& y) (min p q) :=
  ⟨by
    rw [BitVec.toNat_and]
    exact Nat.le_min.mpr ⟨Nat.le_trans Nat.and_le_left a.valid, Nat.le_trans Nat.and_le_right b.valid⟩⟩

theorem shr (a : U x p) (s : Nat) : U (x >>> s) (p / 2^s) :=
  ⟨by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    exact Nat.div_le_div_right a.valid⟩

theorem shl (a : U x p) (s : Nat) : U (x <<< s) (p * 2^s) :=
  ⟨by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    exact Nat.le_trans (Nat.mod_le _ _) (Nat.mul_le_mul_right _ a.valid)⟩

theorem crop (a : U x p) (n : Nat) : U (x.setWidth n) (min p (2^n-1)) :=
  ⟨by
    apply Nat.le_min.mpr
    constructor
    · rw [BitVec.toNat_setWidth]
      exact Nat.le_trans (Nat.mod_le _ _) a.valid
    · exact Nat.le_sub_one_of_lt (x.setWidth n).isLt⟩

theorem add (a : U x p) (b : U y q) : U (x+y) (p+q) :=
  ⟨by rw [BitVec.toNat_add]; exact Nat.le_trans (Nat.mod_le _ _) (Nat.add_le_add a.valid b.valid)⟩

theorem mul (a : U x p) (b : U y q) : U (x*y) (p*q) :=
  ⟨by rw [BitVec.toNat_mul]; exact Nat.le_trans (Nat.mod_le _ _) (Nat.mul_le_mul a.valid b.valid)⟩

theorem join (a : U x p) (b : U y q) (h : x &&& y = 0#w) : U (x ||| y) (p+q) :=
  ⟨by rw [← BitVec.add_eq_or_of_and_eq_zero x y h]; exact (add a b).valid⟩

theorem lowAdd {i : Nat} {x y : BitVec w} (h : i ≤ w)
    (a : U (x.setWidth i) p) (b : U (y.setWidth i) q) : U ((x+y).setWidth i) (p+q) :=
  ⟨by rw [BitVec.setWidth_add _ _ h]; exact (add a b).valid⟩

theorem lowMask (x : BitVec w) (c i : Nat) : U ((x &&& BitVec.ofNat w c).setWidth i)
    ((BitVec.ofNat w c).setWidth i).toNat :=
  ⟨by
    rw [BitVec.setWidth_and, BitVec.toNat_and]
    exact Nat.and_le_right⟩

theorem nneg (a : U x p) (fits : p < 2^(w-1)) : x.msb = false := by
  rw [BitVec.msb_eq_decide, decide_eq_false_iff_not]
  exact Nat.not_le_of_lt (Nat.lt_of_le_of_lt a.valid fits)

theorem uadd (a : U x p) (b : U y q) (fits : p+q < 2^w) :
    x.uaddOverflow y = false := by
  apply decide_eq_false_iff_not.mpr
  exact Nat.not_le_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add a.valid b.valid) fits)

theorem umul (a : U x p) (b : U y q) (fits : p*q < 2^w) :
    x.umulOverflow y = false := by
  apply decide_eq_false_iff_not.mpr
  exact Nat.not_le_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul a.valid b.valid) fits)

theorem sadd (a : U x p) (b : U y q) (fits : p+q < 2^(w-1)) :
    x.saddOverflow y = false := by
  have hx := nneg a (by omega)
  have hy := nneg b (by omega)
  have hi := Nat.lt_of_le_of_lt (Nat.add_le_add a.valid b.valid) fits
  simp only [BitVec.saddOverflow, BitVec.toInt_eq_toNat_of_msb hx,
    BitVec.toInt_eq_toNat_of_msb hy, Bool.or_eq_false_iff, decide_eq_false_iff_not]
  have h : (2 : Int)^(w-1) = ↑((2 : Nat)^(w-1)) := by simp
  rw [h]
  omega

theorem smul (a : U x p) (b : U y q)
    (fits : max (max p q) (p*q) < 2^(w-1)) :
    x.smulOverflow y = false := by
  have hx := nneg a (by omega)
  have hy := nneg b (by omega)
  have hi : x.toNat*y.toNat < 2^(w-1) :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul a.valid b.valid) (by omega)
  simp only [BitVec.smulOverflow, BitVec.toInt_eq_toNat_of_msb hx,
    BitVec.toInt_eq_toNat_of_msb hy, Bool.or_eq_false_iff, decide_eq_false_iff_not]
  have h : (2 : Int)^(w-1) = ↑((2 : Nat)^(w-1)) := by simp
  rw [h, ← Int.natCast_mul]
  omega
end U
end MBA.Columns

namespace MBA.Columns

theorem sign64 (x : BitVec 64) :
    x.sshiftRight 63 = if x.slt 0#64 then 18446744073709551615#64 else 0#64 := by
  have a := x.le_toInt
  have b := BitVec.toInt_lt (x := x)
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
  split
  · rename_i h
    have k := of_decide_eq_true h
    have z : (0#64).toInt = 0 := by decide
    have o : (18446744073709551615#64).toInt = -1 := by decide
    change x.toInt < (0#64).toInt at k
    omega
  · rename_i h
    have k : ¬ x.toInt < (0#64).toInt := by
      simpa only [BitVec.slt, decide_eq_true_eq] using h
    have z : (0#64).toInt = 0 := by decide
    omega

end MBA.Columns

namespace MBA.Columns

theorem productLow {w s : Nat} (x y : BitVec w)
    (h : (y >>> s) <<< s = y)
    (law : ∀ t : BitVec w, ((t <<< s) >>> s) <<< s = t <<< s) :
    ((x * y) >>> s) <<< s = x*y := by
  have q : x*y = (x*(y >>> s)) <<< s := by
    calc
      x*y = x*((y >>> s) <<< s) := congrArg (x * ·) h.symm
      _ = _ := by rw [BitVec.shiftLeft_eq_mul_twoPow, ← BitVec.mul_assoc,
                         BitVec.mul_twoPow_eq_shiftLeft]
  exact (congrArg (fun v : BitVec w => (v >>> s) <<< s) q).trans ((law _).trans q.symm)

end MBA.Columns

namespace MBA.Columns
theorem shr33high (x : BitVec 64) :
    BitVec.slt 2147483647#64 (x.sshiftRight 33) = false := by
  have hi := BitVec.toInt_lt (x := x)
  have u : (2147483647#64).toInt = 2147483647 := by decide
  rw [BitVec.slt, u, BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow, decide_eq_false_iff_not]
  omega

theorem shr33low (x : BitVec 64) :
    BitVec.slt 18446744071562067968#64 (x.sshiftRight 33) = true := by
  have lo := x.le_toInt
  have l : (18446744071562067968#64).toInt = -2147483648 := by decide
  rw [BitVec.slt, l, BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow, decide_eq_true_eq]
  omega

theorem zeroMask64 : BitVec.signExtend 64 (0#32 - BitVec.zeroExtend 32 (BitVec.ofBool false)) =
    0#64 := by decide +kernel

theorem fullMask64 : BitVec.signExtend 64 (0#32 - BitVec.zeroExtend 32 (BitVec.ofBool true)) =
    BitVec.allOnes 64 := by decide +kernel

theorem subsub64 (x y : BitVec 64) : x - (x-y) = y := by grind

end MBA.Columns

namespace MBA.Columns
/-- A proved equality may change the word index without changing the
    entry function. This avoids reduction under proof transports. -/
def View.rebind {n : Nat} {x y : BitVec n} (a : View x) (h : x = y) : View y :=
  ⟨a.bit, fun i => by rw [← h]; exact a.spec i⟩

theorem scaleByte (x : BitVec 32) (d : (x <<< 8) &&& x = 0#32) :
    (x <<< 8) ||| x = x * 257#32 := by
  rw [← BitVec.add_eq_or_of_and_eq_zero _ _ d, BitVec.shiftLeft_eq_mul_twoPow]
  change x * 256#32 + x = x * (256#32 + 1#32)
  rw [BitVec.mul_add, BitVec.mul_one]

def View.copyByte {x : BitVec 32} (a : View x) (d : (x <<< 8) &&& x = 0#32) :
    View (x * 257#32) := ((a.shl 8).lor a).rebind (scaleByte x d)

theorem scaleHigh (x : BitVec 32) :
    (x * 257#32) <<< 16 = x * 16842752#32 := by
  rw [BitVec.shiftLeft_eq_mul_twoPow, BitVec.mul_assoc]
  rfl

/-- Subtracting an aligned value cannot propagate an incoming borrow
    across the eight discarded low bits. -/
theorem highSub (x y t : BitVec 32) (h : x >>> 8 = y >>> 8)
    (align : (t >>> 8) <<< 8 = t) : (x-t) >>> 8 = (y-t) >>> 8 := by
  have a := congrArg BitVec.toNat align
  have b := congrArg BitVec.toNat h
  have lt := t.isLt
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow] at a b
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  omega

theorem lowSub (x y t : BitVec 32) (h : x.setWidth 24 = y.setWidth 24) :
    (x-t).setWidth 24 = (y-t).setWidth 24 := by
  have b := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth] at b
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_setWidth]
  omega

end MBA.Columns
