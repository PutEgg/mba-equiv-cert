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

end MBA.Observation
