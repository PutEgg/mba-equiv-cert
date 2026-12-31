/-
An optimality certificate for a complete set. No matrix library required.
Take H = 2^(w-1). The columns of a separation witness have evaluation H
on their own sample and zero on the other samples. The theorem works
for arbitrary test points, including points outside the proposed set.
-/
import Std
namespace MBA

/-- Evaluation of coefficient columns modulo H+H, with addition. -/
structure Evaluation (C X : Type) (H : Nat) where
  value : C → X → Nat
  plus : C → C → C
  bounded : ∀ c x, value c x < H+H
  additive : ∀ c d x, value (plus c d) x = (value c x + value d x) % (H+H)

namespace Evaluation
variable {C X : Type} {H k : Nat} (E : Evaluation C X H)

def Complete (s : List X) :=
  ∀ c, (∀ x, x ∈ s → E.value c x = 0) → ∀ x, E.value c x = 0

def Separates (t : Fin k → X) (cols : Fin k → C) :=
  ∀ i j, E.value (cols i) (t j) = if i = j then H else 0

private def skip (p i : Nat) := if i < p then i else i+1

private def omitIdx (p : Fin (k+1)) (i : Fin k) : Fin (k+1) :=
  ⟨skip p.val i.val, by unfold skip; split <;> omega⟩

private theorem omitted (p : Fin (k+1)) (i : Fin k) : p ≠ omitIdx p i := by
  intro he
  have h := congrArg Fin.val he
  change p.val = skip p.val i.val at h
  unfold skip at h
  split at h <;> omega

private theorem inj (p : Fin (k+1)) {i j : Fin k} :
    omitIdx p i = omitIdx p j ↔ i = j := by
  constructor
  · intro he
    have h := congrArg Fin.val he
    change skip p.val i.val = skip p.val j.val at h
    unfold skip at h
    apply Fin.ext
    split at h <;> split at h <;> omega
  · intro h; rw [h]

private theorem binary {a : Nat} (ha : a < H+H) (hz : (a+a) % (H+H) = 0) :
    a = 0 ∨ a = H := by
  by_cases small : a < H
  · rw [Nat.mod_eq_of_lt (by omega : a+a < H+H)] at hz
    omega
  · have eq : a+a = (a+a-(H+H)) + (H+H) := by omega
    rw [eq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : a+a-(H+H) < H+H)] at hz
    omega

private theorem addBinary (pos : H > 0) {a b : Nat}
    (ha : a = 0 ∨ a = H) (hb : b = 0 ∨ b = H) :
    (a+b) % (H+H) = 0 ∨ (a+b) % (H+H) = H := by
  have lt : H < H+H := by omega
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    simp [Nat.mod_eq_of_lt lt]

/-- One more test can eliminate at most one separating column. P keeps
    track of those sums which vanish on the already consumed tests. -/
private theorem count (pos : H > 0) (s : List X)
    (P : C → Prop) (closed : ∀ a b, P a → P b → P (E.plus a b))
    (suff : ∀ c, P c → (∀ x, x ∈ s → E.value c x = 0) → ∀ x, E.value c x = 0)
    (t : Fin k → X) (cols : Fin k → C)
    (ok : ∀ i, P (cols i)) (sep : E.Separates t cols)
    (two : ∀ i x, E.value (cols i) x = 0 ∨ E.value (cols i) x = H) :
    k ≤ s.length := by
  induction s generalizing k P with
  | nil =>
    cases k with
    | zero => exact Nat.zero_le _
    | succ k =>
      have hz := suff _ (ok 0) (by simp) (t 0)
      rw [sep, if_pos rfl] at hz
      omega
  | cons x xs ih =>
    cases k with
    | zero => exact Nat.zero_le _
    | succ k =>
      have pivot : ∃ p, ∀ i, E.value (cols i) x = H → E.value (cols p) x = H := by
        by_cases h : ∃ i, E.value (cols i) x = H
        · obtain ⟨p, hp⟩ := h
          exact ⟨p, fun _ _ => hp⟩
        · exact ⟨0, fun i hi => (h ⟨i, hi⟩).elim⟩
      obtain ⟨p, hp⟩ := pivot
      let f := omitIdx p
      let d := fun i => if E.value (cols (f i)) x = H then
                         E.plus (cols (f i)) (cols p) else cols (f i)
      let Q := fun c => P c ∧ E.value c x = 0
      rw [List.length_cons]
      apply Nat.succ_le_succ
      apply ih Q _ _ (fun i => t (f i)) d
      · intro i
        unfold Q d
        split
        · next he =>
          refine ⟨closed _ _ (ok _) (ok _), ?_⟩
          rw [E.additive, he, hp _ he, Nat.mod_self]
        · next he => exact ⟨ok _, (two _ x).resolve_right he⟩
      · intro i j
        change E.value (d i) (t (f j)) = _
        have eq : f i = f j ↔ i = j := inj p
        have ne : p ≠ f j := omitted p j
        unfold d
        split
        · rw [E.additive, sep, sep, if_neg ne, Nat.add_zero]
          rw [Nat.mod_eq_of_lt (by split <;> omega)]
          simp only [eq]
        · rw [sep]
          simp only [eq]
      · intro i y
        unfold d
        split
        · rw [E.additive]; exact addBinary pos (two _ _) (two _ _)
        · exact two _ _
      · intro a b ha hb
        refine ⟨closed _ _ ha.1 hb.1, ?_⟩
        rw [E.additive, ha.2, hb.2, Nat.zero_add, Nat.zero_mod]
      · intro c hc pass
        apply suff c hc.1
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hc.2
        · exact pass _ hy

/-- The proposed samples suffice, and each has a separating column.
    Consequently every complete list has at least k entries. -/
theorem minimum (pos : H > 0) (t : Fin k → X) (cols : Fin k → C)
    (enough : ∀ c, (∀ i, E.value c (t i) = 0) → ∀ x, E.value c x = 0)
    (sep : E.Separates t cols) (s : List X) (complete : E.Complete s) :
    k ≤ s.length := by
  refine E.count pos s (fun _ => True) (by simp) (fun c _ => complete c)
    t cols (by simp) sep ?_
  intro i x
  have h := enough (E.plus (cols i) (cols i)) (by
    intro j
    rw [E.additive, sep]
    split <;> simp) x
  rw [E.additive] at h
  exact binary (E.bounded _ _) h

/-- A lower bound on the number of tests carrying a given label. The
    certificate consists of evaluations on one already complete list, a
    separating minor, and universal zero off the requested label. -/
structure Forces (old : List X) (label : X → Bool)
    (p : Fin k → X) (cols : Fin k → C) : Prop where
  binaryOn : ∀ i x, x ∈ old → E.value (cols i) x = 0 ∨ E.value (cols i) x = H
  separated : E.Separates p cols
  outside : ∀ i x, label x = false → E.value (cols i) x = 0

theorem forced (pos : H > 0) {old : List X} (basis : E.Complete old)
    {label : X → Bool} {p : Fin k → X} {cols : Fin k → C}
    (bound : E.Forces old label p cols) (s : List X) (complete : E.Complete s) :
    k ≤ (s.filter label).length := by
  let P := fun c => ∀ x, label x = false → E.value c x = 0
  refine E.count pos (s.filter label) P ?_ ?_ p cols bound.outside bound.separated ?_
  · intro a b ha hb x off
    rw [E.additive, ha x off, hb x off, Nat.zero_add, Nat.zero_mod]
  · intro c hc pass
    apply complete c
    intro x member
    cases hx : label x with
    | false => exact hc x hx
    | true => exact pass x (List.mem_filter.mpr ⟨member, hx⟩)
  · intro i x
    have hz := basis (E.plus (cols i) (cols i)) (by
      intro y member
      rw [E.additive]
      rcases bound.binaryOn i y member with eq | eq <;> simp [eq]) x
    rw [E.additive] at hz
    exact binary (E.bounded _ _) hz

private theorem partitionLength (label : X → Bool) (s : List X) :
    (s.filter label).length + (s.filter (fun x => !label x)).length = s.length := by
  induction s with
  | nil => rfl
  | cons x xs ih =>
    cases hx : label x <;> simp [List.filter, hx] <;> omega

/-- Apply both certificates to any complete list. The upper bound uses
    the length of this list. Two concrete complete sets attaining equality
    suffice to certify the exact extrema for their common length. -/
theorem hitBounds {m n : Nat} (pos : H > 0) {old : List X} (basis : E.Complete old)
    {label : X → Bool} {p : Fin m → X} {q : Fin n → X}
    {hit : Fin m → C} {miss : Fin n → C}
    (lo : E.Forces old label p hit) (hi : E.Forces old (fun x => !label x) q miss)
    (s : List X) (complete : E.Complete s) :
    m ≤ (s.filter label).length ∧ (s.filter label).length ≤ s.length - n := by
  have left := E.forced pos basis lo s complete
  have right := E.forced pos basis hi s complete
  have eq := partitionLength label s
  omega

/-- Two different evaluations can force tests on opposite sides of a
    single partition. Overlapping test lists are allowed, as are repeats. -/
theorem sharedLower {D : Type} (F : Evaluation D X H)
    {m n : Nat} (pos : H > 0) {xs ys : List X} (ex : E.Complete xs) (fy : F.Complete ys)
    {label : X → Bool} {p : Fin m → X} {q : Fin n → X}
    {u : Fin m → C} {v : Fin n → D}
    (left : E.Forces xs label p u) (right : F.Forces ys (fun x => !label x) q v)
    (s : List X) (asE : E.Complete s) (asF : F.Complete s) :
    m + n ≤ s.length := by
  have a := E.forced pos ex left s asE
  have b := F.forced pos fy right s asF
  have eq := partitionLength label s
  omega

end Evaluation
end MBA
