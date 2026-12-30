/-
Soundness of layer-by-layer generator checks and existence of a
vanishing-residual invariant. Lean 4.29.0, standard library only.

The proof deliberately assumes only the three linearity laws. In the
application V is a common ambient polynomial space, R the coefficient
ring and different layers use different supports inside V. The terminal
layer contains constants, including the zero polynomial. The map on the
last input slice incorporates final evaluation.
-/
import Std

namespace MBA
variable {R V A : Type} [Zero V] [Add V] [SMul R V]

/-- A finite expression in generators, closed under linear combinations. -/
inductive Span (R : Type) [SMul R V] (G : V → Prop) : V → Prop where
  | gen {v} : G v → Span R G v
  | zero : Span R G 0
  | plus {x y} : Span R G x → Span R G y → Span R G (x + y)
  | scale (r : R) {x} : Span R G x → Span R G (r • x)

structure LinearSteps (R V A : Type) [Zero V] [Add V] [SMul R V] where
  step : Nat → A → V → V
  map_zero : ∀ n a, step n a 0 = 0
  map_add : ∀ n a x y, step n a (x + y) = step n a x + step n a y
  map_scale : ∀ n a (r : R) x, step n a (r • x) = r • step n a x

namespace LinearSteps
variable (L : LinearSteps R V A)

def run : Nat → V → (Nat → A) → V
  | 0, v, _ => v
  | n+1, v, x => run n (L.step (n+1) (x 0) v) (fun i => x (i+1))

def Closed (G : Nat → V → Prop) : Nat → Prop
  | 0 => ∀ v, G 0 v → v = 0
  | n+1 => (∀ a v, G (n+1) v → Span R (G n) (L.step (n+1) a v)) ∧ Closed G n

theorem mapSpan {G H : V → Prop} {n : Nat} {a : A}
    (image : ∀ v, G v → Span R H (L.step n a v))
    {v : V} (mem : Span R G v) : Span R H (L.step n a v) := by
  induction mem with
  | gen hv => exact image _ hv
  | zero => rw [L.map_zero]; exact .zero
  | plus _ _ hx hy => rw [L.map_add]; exact .plus hx hy
  | scale r _ hx => rw [L.map_scale]; exact .scale r hx

theorem sound (addZero : (0 : V) + 0 = 0) (scaleZero : ∀ r : R, r • (0 : V) = 0)
    {G : Nat → V → Prop} {n : Nat} {v : V}
    (h : L.Closed G n) (initial : Span R (G n) v) (x : Nat → A) :
    L.run n v x = 0 := by
  induction n generalizing v x with
  | zero =>
    change v = 0
    induction initial with
    | gen hv => exact h _ hv
    | zero => rfl
    | plus _ _ hx hy => rw [hx, hy, addZero]
    | scale r _ hx => rw [hx, scaleZero]
  | succ n ih =>
    rw [Closed] at h
    exact ih h.2 (L.mapSpan (h.1 (x 0)) initial) (fun i => x (i+1))

/-- The residuals that vanish on all suffixes give one possible invariant.
This statement has no size bound or algorithmic claim. -/
def kernel (n : Nat) (v : V) := ∀ x, L.run n v x = 0

theorem kernelClosed (z : A) (n : Nat) : L.Closed L.kernel n := by
  induction n with
  | zero =>
    intro v hv
    exact hv (fun _ => z)
  | succ n ih =>
    refine ⟨?_, ih⟩
    intro a v hv
    apply Span.gen
    intro x
    let y : Nat → A := fun i => Nat.casesOn i a x
    exact hv y

theorem zero_iff (z : A) (addZero : (0 : V) + 0 = 0)
    (scaleZero : ∀ r : R, r • (0 : V) = 0) (n : Nat) (v : V) :
    (∀ x, L.run n v x = 0) ↔ ∃ G, L.Closed G n ∧ Span R (G n) v := by
  constructor
  · intro h
    exact ⟨L.kernel, L.kernelClosed z n, Span.gen h⟩
  · rintro ⟨G, h, hmem⟩
    exact L.sound addZero scaleZero h hmem

end LinearSteps
end MBA
