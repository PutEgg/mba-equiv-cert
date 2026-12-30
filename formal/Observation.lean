/- A new observation coordinate. An invertible residual makes every
   extension of every old row reachable in the augmented row span. -/
import Span

namespace MBA.Observation

structure Row (V R : Type) where
  base : V
  output : R

variable {V R : Type} [Zero V] [Add V] [SMul R V] [Zero R] [Add R] [Mul R]
instance : Zero (Row V R) := ⟨⟨0, 0⟩⟩
instance : Add (Row V R) := ⟨fun u v => ⟨u.base+v.base, u.output+v.output⟩⟩
instance : SMul R (Row V R) := ⟨fun r v => ⟨r • v.base, r*v.output⟩⟩

def Project (G : Row V R → Prop) (x : V) := ∃ y, G ⟨x, y⟩

theorem lift {G : Row V R → Prop} {x : V} (mem : Span R (Project G) x) :
    ∃ y, Span R G ⟨x, y⟩ := by
  induction mem with
  | gen h =>
    obtain ⟨y, hy⟩ := h
    exact ⟨y, .gen hy⟩
  | zero => exact ⟨0, .zero⟩
  | plus _ _ a b =>
    obtain ⟨i, hi⟩ := a
    obtain ⟨j, hj⟩ := b
    exact ⟨i+j, .plus hi hj⟩
  | scale r _ h =>
    obtain ⟨i, hi⟩ := h
    exact ⟨r*i, .scale r hi⟩

/-- The linear combination that subtracts the old column prediction
    gives a row of the form (0,delta). When delta is a unit every
    correction y-b is a multiple of delta. -/
theorem product {G : Row V R → Prop} {δ : R}
    (rightZero : ∀ v : V, v+0 = v) (scaleZero : ∀ r : R, r • (0 : V) = 0)
    (adjust : ∀ b y : R, ∃ r : R, b + r*δ = y)
    (residual : Span R G ⟨0, δ⟩)
    {x : V} (mem : Span R (Project G) x) (y : R) : Span R G ⟨x, y⟩ := by
  obtain ⟨b, hb⟩ := lift mem
  obtain ⟨r, hr⟩ := adjust b y
  have t : Span R G ⟨x + r • (0 : V), b + r*δ⟩ := .plus hb (.scale r residual)
  rwa [scaleZero, rightZero, hr] at t

theorem unitAdjust {w : Nat} (δ inv : BitVec w) (unit : inv * δ = 1#w) (b y : BitVec w) :
    ∃ r : BitVec w, b + r*δ = y := by
  refine ⟨(y-b) * inv, ?_⟩
  rw [BitVec.mul_assoc, unit, BitVec.mul_one, BitVec.add_comm, BitVec.sub_add_cancel]

/-- One equation characterizes all lifts of an old row once the sample
    span contains the appropriate pure last coordinate. -/
theorem fiber {G : Row V R → Prop} {δ : R} (code : R → R) (prediction : V → R)
    (rightZero : ∀ v : V, v+0 = v) (scaleZero : ∀ r : R, r • (0 : V) = 0)
    (adjust : ∀ b y : R, code b = code y → ∃ r : R, b + r*δ = y)
    (residual : Span R G ⟨0, δ⟩)
    (sound : ∀ v : Row V R, Span R G v → prediction v.base = code v.output)
    {x : V} (mem : Span R (Project G) x) (y : R) :
    Span R G ⟨x, y⟩ ↔ prediction x = code y := by
  refine ⟨sound _, ?_⟩
  intro eq
  obtain ⟨b, hb⟩ := lift mem
  obtain ⟨r, hr⟩ := adjust b y ((sound _ hb).symm.trans eq)
  have t : Span R G ⟨x + r • (0 : V), b + r*δ⟩ := .plus hb (.scale r residual)
  rwa [scaleZero, rightZero, hr] at t

/-- Equality after scaling by 2^h means the discrepancy is a multiple
    of 2^(w-h), even at the boundary h=0 or h=w. -/
theorem powerAdjust {w h : Nat} (bound : h ≤ w) (b y : BitVec w)
    (eq : BitVec.ofNat w (2^h) * b = BitVec.ofNat w (2^h) * y) :
    ∃ r : BitVec w, b + r * BitVec.ofNat w (2^(w-h)) = y := by
  have zero : BitVec.ofNat w (2^h) * (y-b) = 0#w := by
    rw [BitVec.mul_sub, eq, BitVec.sub_self]
  have z := congrArg BitVec.toNat zero
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_mul_mod, BitVec.toNat_zero] at z
  have div := Nat.dvd_of_mod_eq_zero z
  have factors : 2 ^ h * 2 ^ (w-h) = 2 ^ w := by
    rw [Nat.mul_comm, Nat.pow_sub_mul_pow _ bound]
  rw [← factors, Nat.mul_dvd_mul_iff_left (Nat.two_pow_pos _)] at div
  obtain ⟨q, hq⟩ := div
  refine ⟨BitVec.ofNat w q, ?_⟩
  rw [BitVec.mul_comm, ← BitVec.ofNat_mul, ← hq, BitVec.ofNat_toNat, BitVec.add_comm]
  simp [BitVec.sub_add_cancel]

end MBA.Observation
