/-
Product-free construction. Each letter acts linearly on a vector of all
local suffix outputs with an intercept. As in Span.lean, the ambient space
V can pad the different layers to a common dimension. This proof requires
local span containments, no implementation-specific elimination algorithm.
-/
import Span
import Minimum

namespace MBA.LinearSteps
variable {R V A C : Type} [Zero V] [Add V] [SMul R V] (L : LinearSteps R V A)

/-- Build the suffix vector from its tail. Layer n has n bits left. -/
def suffix (base : V) : Nat → (Nat → A) → V
  | 0, _ => base
  | n+1, x => L.step n (x 0) (suffix base n (fun j => x (j+1)))

def Extends (G : Nat → V → Prop) (n : Nat) :=
  ∀ r, r < n → ∀ a v, G r v → Span R (G (r+1)) (L.step r a v)

theorem suffixSpan {n : Nat} {G : Nat → V → Prop} {base : V}
    (start : Span R (G 0) base) (steps : L.Extends G n) (x : Nat → A) :
    Span R (G n) (L.suffix base n x) := by
  induction n generalizing x with
  | zero => exact start
  | succ n ih =>
    rw [suffix]
    apply L.mapSpan (steps n (Nat.lt_succ_self n) (x 0))
    exact ih (fun r hr => steps r (by omega)) _

/-- Only the zero kernel of a linear form is needed. -/
structure Readout (R V C : Type) [Zero V] [Add V] [SMul R V] where
  value : C → V → Nat
  zero : ∀ c, value c 0 = 0
  add : ∀ c u v, value c u = 0 → value c v = 0 → value c (u+v) = 0
  scale : ∀ c (r : R) u, value c u = 0 → value c (r • u) = 0

variable {W : Type} [Zero W] [Add W] [SMul R W]

/-- The initial state of each atom is read at the root. Unused
    coordinates may be discarded before the final subset reduction. -/
structure Projection (R V W : Type) [Zero V] [Add V] [SMul R V]
    [Zero W] [Add W] [SMul R W] where
  project : V → W
  zero : project 0 = 0
  add : ∀ v w, project (v + w) = project v + project w
  scale : ∀ (r : R) v, project (r • v) = r • project v

theorem Projection.liftSpan (J : Projection R V W) {G : V → Prop} {T : W → Prop}
    (image : ∀ v, G v → Span R T (J.project v)) {v : V} (mem : Span R G v) :
    Span R T (J.project v) := by
  induction mem with
  | gen h => exact image _ h
  | zero => rw [J.zero]; exact .zero
  | plus _ _ hu hv => rw [J.add]; exact .plus hu hv
  | scale r _ hu => rw [J.scale]; exact .scale r hu

variable {H k n : Nat} {G : Nat → V → Prop} {base : V}
variable (E : Evaluation C (Nat → A) H) (J : Projection R V W) (F : Readout R W C)

theorem sufficient (t : Fin k → (Nat → A)) (start : Span R (G 0) base)
    (steps : L.Extends G n)
    (link : ∀ c x, E.value c x = F.value c (J.project (L.suffix base n x)))
    (root : ∀ v, G n v → Span R
      (fun u => ∃ i, u = J.project (L.suffix base n (t i))) (J.project v))
    (c : C) (pass : ∀ i, E.value c (t i) = 0) (x : Nat → A) :
    E.value c x = 0 := by
  rw [link]
  have vanish (v : W) (mem : Span R
      (fun u => ∃ i, u = J.project (L.suffix base n (t i))) v) : F.value c v = 0 := by
    induction mem with
    | gen hv =>
      obtain ⟨j, rfl⟩ := hv
      exact (link c (t j)).symm.trans (pass j)
    | zero => exact F.zero c
    | plus _ _ hu hv => exact F.add c _ _ hu hv
    | scale r _ hu => exact F.scale c r _ hu
  exact vanish _ (J.liftSpan root (L.suffixSpan start steps x))

/-- Combine local span checks with k separating columns. -/
theorem optimal (pos : H > 0) (t : Fin k → (Nat → A)) (cols : Fin k → C)
    (start : Span R (G 0) base) (steps : L.Extends G n)
    (link : ∀ c x, E.value c x = F.value c (J.project (L.suffix base n x)))
    (root : ∀ v, G n v → Span R
      (fun u => ∃ i, u = J.project (L.suffix base n (t i))) (J.project v))
    (sep : E.Separates t cols) (s : List (Nat → A)) (ok : E.Complete s) :
    k ≤ s.length :=
  E.minimum pos t cols (L.sufficient E J F t start steps link root) sep s ok

end MBA.LinearSteps
