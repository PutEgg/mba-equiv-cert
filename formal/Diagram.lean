/-
One decision level, in coordinates after subtracting the low children.
A low row is (v,0), a high row is (v,delta v). The homogeneous
coordinate is part of v. No product node set and no division are needed.
This proves the span implication, conditional on the two local spans.
It does not verify the diagram builders or their elimination programs.
-/
import Suffix

namespace MBA.Diagram
open MBA.LinearSteps

variable {R V D W : Type}
  [Zero V] [Add V] [SMul R V] [Zero D] [Add D] [SMul R D]
  [Zero W] [Add W] [SMul R W]

/-- Same ambient output space for the old coordinates and the differences. -/
def branches (base : Projection R V W) (inc : Projection R D W)
    (delta : Projection R V D) (G H : V → Prop) (x : W) : Prop :=
  (∃ v, G v ∧ x = base.project v) ∨
  (∃ v, H v ∧ x = base.project v + inc.project (delta.project v))

/-- Retain every low suffix and only the high suffixes needed for the
    outgoing differences. In a module, minusOne is the scalar -1. -/
theorem step (base : Projection R V W) (inc : Projection R D W)
    (delta : Projection R V D) (minusOne : R)
    (cancel : ∀ a b : W, (a+b) + minusOne • a = b)
    (G H : V → Prop) (sub : ∀ v, H v → G v)
    (cover : ∀ v, G v → Span R (fun d => ∃ u, H u ∧ d = delta.project u) (delta.project v))
    {x : V} (hx : Span R G x) :
    Span R (branches base inc delta G H) (base.project x) ∧
    Span R (branches base inc delta G H) (base.project x + inc.project (delta.project x)) := by
  let T := branches base inc delta G H
  have low (v : V) (h : G v) : Span R T (base.project v) :=
    .gen (.inl ⟨v, h, rfl⟩)
  have diff (d : D) (h : ∃ u, H u ∧ d = delta.project u) : Span R T (inc.project d) := by
    obtain ⟨u, hu, rfl⟩ := h
    have high : Span R T (base.project u + inc.project (delta.project u)) :=
      .gen (.inr ⟨u, hu, rfl⟩)
    have both := Span.plus high (Span.scale minusOne (low u (sub u hu)))
    rw [cancel] at both
    exact both
  have h0 := base.liftSpan low hx
  exact ⟨h0, .plus h0 (inc.liftSpan diff (delta.liftSpan cover hx))⟩

/-- Zeroing invalid inputs permits a linear readout. Throwing away all
    invalid generators leaves a span covering every legal input. -/
theorem guarded {X : Type} (ok : X → Prop) [DecidablePred ok] (g : X → V)
    (row : X → W) (read : Projection R V W) (T : X → Prop)
    (mask : ∀ x, read.project (g x) = if ok x then row x else 0)
    (cover : ∀ x, Span R (fun v => ∃ y, T y ∧ v = g y) (g x))
    (x : X) (valid : ok x) :
    Span R (fun w => ∃ y, T y ∧ ok y ∧ w = row y) (row x) := by
  have each : ∀ v, (∃ y, T y ∧ v = g y) →
      Span R (fun w => ∃ y, T y ∧ ok y ∧ w = row y) (read.project v) := by
    rintro _ ⟨y, hy, rfl⟩
    rw [mask]
    split
    · exact .gen ⟨y, hy, by assumption, rfl⟩
    · exact .zero
  have result := read.liftSpan each (cover x)
  rwa [mask, if_pos valid] at result

end MBA.Diagram
