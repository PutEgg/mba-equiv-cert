/-
A scalar certificate on a deterministic layered transducer.
Lean 4.29.0, standard library only. Run: lean formal/Carry.lean

A layer is indexed by *remaining* width n, i.e. n = w - i in the paper.
The alphabet may contain entire bit slices. Only the first n values of
the input stream are read. Each transition weight is a natural-number
representative of a residue. No claim about a parser or compiler is assumed.
-/
import Std
namespace MBA

private theorem cancelOffset {a x y m : Nat}
    (h : (a + x) % m = (a + y) % m) : x % m = y % m := by
  cases m with
  | zero => simp at *; exact h
  | succ m =>
    have restore (z : Nat) :
        ((a + z) % (m+1) + (m+1 - a % (m+1))) % (m+1) = z % (m+1) := by
      rw [← Nat.mod_add_mod a (m+1) z, Nat.mod_add_mod (a % (m+1) + z),
          Nat.add_right_comm (a % (m+1)) z]
      have hlt := Nat.mod_lt a (Nat.succ_pos m)
      rw [Nat.add_sub_of_le (Nat.le_of_lt hlt), Nat.add_comm, Nat.add_mod_right]
    exact (restore x).symm.trans ((congrArg
      (fun v => (v + (m+1 - a % (m+1))) % (m+1)) h).trans (restore y))

theorem cancelBit {a x y n : Nat}
    (h : (a + 2*x) % 2^(n+1) = (a + 2*y) % 2^(n+1)) :
    x % 2^n = y % 2^n := by
  have h' := cancelOffset h
  rw [Nat.pow_succ, Nat.mul_comm (2^n) 2, Nat.mul_mod_mul_left,
      Nat.mul_mod_mul_left] at h'
  exact (Nat.mul_right_inj (by decide : 2 ≠ 0)).mp h'

private theorem doubleResidue (a x n : Nat) :
    (a + 2 * (x % 2^n)) % 2^(n+1) = (a + 2*x) % 2^(n+1) := by
  rw [Nat.pow_succ, Nat.mul_comm (2^n) 2, ← Nat.mul_mod_mul_left, Nat.add_mod_mod]

structure Machine (Q A : Type) where
  step : Nat → Q → A → Q
  weight : Nat → Q → A → Nat

namespace Machine
variable {Q A : Type} (M : Machine Q A)

def run : Nat → Q → (Nat → A) → Nat
  | 0, _, _ => 0
  | n+1, q, x => M.weight (n+1) q (x 0) +
      2 * run n (M.step (n+1) q (x 0)) (fun j => x (j+1))

/-- All local equations in the cone reachable from a given state. -/
def Valid (U : Nat → Q → Nat) : Nat → Q → Prop
  | 0, q => U 0 q = 0
  | n+1, q => ∀ a,
      U (n+1) q =
        (M.weight (n+1) q a + 2 * U n (M.step (n+1) q a)) % 2^(n+1)
      ∧ Valid U n (M.step (n+1) q a)

def canonical (z : A) (n : Nat) (q : Q) :=
  M.run n q (fun _ => z) % 2^n

theorem value {n : Nat} {q : Q} {U : Nat → Q → Nat}
    (h : M.Valid U n q) (x : Nat → A) :
    U n q = M.run n q x % 2^n := by
  induction n generalizing q x with
  | zero => simpa [run] using (show U 0 q = 0 from h)
  | succ n ih =>
    obtain ⟨eq, child⟩ := h (x 0)
    rw [eq, ih child (fun j => x (j+1)), doubleResidue, run]

theorem uniqueAt (z : A) {n : Nat} {q : Q} {U V : Nat → Q → Nat}
    (hu : M.Valid U n q) (hv : M.Valid V n q) : U n q = V n q :=
  (M.value hu (fun _ => z)).trans (M.value hv (fun _ => z)).symm

private def prepend (a : A) (x : Nat → A) : Nat → A
  | 0 => a
  | j+1 => x j

theorem complete (z : A) {n : Nat} {q : Q}
    (h : ∀ x y, M.run n q x % 2^n = M.run n q y % 2^n) :
    M.Valid (M.canonical z) n q := by
  induction n generalizing q with
  | zero => simp [Valid, canonical, run]
  | succ n ih =>
    intro a
    constructor
    · unfold canonical
      rw [doubleResidue]
      exact h (fun _ => z) (prepend a (fun _ => z))
    · apply ih
      intro x y
      exact cancelBit (a := M.weight (n+1) q a) (h (prepend a x) (prepend a y))

/-- A finite, local zero test, including an arbitrary offset. -/
theorem zero_iff (z : A) (n : Nat) (q : Q) (k : Nat) :
    (∀ x, (k + M.run n q x) % 2^n = 0) ↔
    (∃ U, M.Valid U n q ∧ (k + U n q) % 2^n = 0) := by
  constructor
  · intro h
    refine ⟨M.canonical z, M.complete z ?_, ?_⟩
    · intro x y
      exact cancelOffset ((h x).trans (h y).symm)
    · unfold canonical
      rw [Nat.add_mod_mod]
      exact h _
  · rintro ⟨U, valid, root⟩ x
    rw [M.value valid x, Nat.add_mod_mod] at root
    exact root

end Machine
end MBA

namespace MBA.Machine
variable {Q A : Type} (M : Machine Q A)

/-- An executable checker. Tables may overapproximate reachability.
    In layer 0 all listed residues must be 0. -/
def checkLayers [DecidableEq Q] (letters : List A) (states : Nat → List Q)
    (U : Nat → Q → Nat) : Nat → Bool
  | 0 => (states 0).all fun q => U 0 q == 0
  | n+1 => checkLayers letters states U n &&
      (states (n+1)).all fun q => letters.all fun a =>
        let t := M.step (n+1) q a
        decide (t ∈ states n) &&
          U (n+1) q == (M.weight (n+1) q a + 2 * U n t) % 2^(n+1)

theorem layersSound [DecidableEq Q] {letters : List A} {states : Nat → List Q}
    {U : Nat → Q → Nat} (all : ∀ a, a ∈ letters)
    {n : Nat} (ok : M.checkLayers letters states U n = true)
    {q : Q} (mem : q ∈ states n) : M.Valid U n q := by
  induction n generalizing q with
  | zero =>
    simp only [checkLayers, List.all_eq_true, beq_iff_eq] at ok
    exact ok q mem
  | succ n ih =>
    simp only [checkLayers, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
               beq_iff_eq] at ok
    intro a
    obtain ⟨dest, eq⟩ := ok.2 q mem a (all a)
    exact ⟨eq, ih ok.1 dest⟩

theorem checkSound [DecidableEq Q] {letters : List A} {states : Nat → List Q}
    {U : Nat → Q → Nat} (all : ∀ a, a ∈ letters)
    {n : Nat} (ok : M.checkLayers letters states U n = true)
    {q : Q} (mem : q ∈ states n) {k : Nat} (root : (k + U n q) % 2^n = 0)
    (x : Nat → A) : (k + M.run n q x) % 2^n = 0 := by
  rw [M.value (M.layersSound all ok mem) x, Nat.add_mod_mod] at root
  exact root

def feed : List A → (Nat → A) → (Nat → A)
  | [], x => x
  | a::p, x => prepend a (feed p x)

inductive After : Nat → Q → List A → Nat → Q → Prop where
  | nil (n : Nat) (q : Q) : After n q [] n q
  | cons {n : Nat} {q : Q} {p : List A} {r : Nat} {s : Q} (a : A)
      (tail : After n (M.step (n+1) q a) p r s) : After (n+1) q (a::p) r s

theorem extend {n : Nat} {q : Q} {p : List A} {r : Nat} {s : Q}
    (path : M.After n q p (r+1) s) (a : A) :
    M.After n q (p ++ [a]) r (M.step (r+1) s a) := by
  generalize hw : r+1 = m at path
  induction path with
  | nil => cases hw; exact .cons a (.nil _ _)
  | cons b tail ih => exact .cons b (ih hw)

theorem transfer {n : Nat} {q : Q} {p : List A} {r : Nat} {s : Q}
    (path : M.After n q p r s) {x y : Nat → A}
    (h : M.run n q (feed p x) % 2^n = M.run n q (feed p y) % 2^n) :
    M.run r s x % 2^r = M.run r s y % 2^r := by
  induction path with
  | nil => exact h
  | cons a tail ih => exact ih (cancelBit h)

/-- One prefix per reachable nonterminal state, then each letter and
    a fixed padding. The scalar offset is checked on the padding word. -/
def EdgeTests (n : Nat) (q : Q) (k : Nat) (z : A) : Prop :=
  (k + M.run n q (fun _ => z)) % 2^n = 0 ∧
  ∀ (r : Nat) (s : Q), (∃ p, M.After n q p (r+1) s) →
    ∃ p, M.After n q p (r+1) s ∧
      ∀ a, (k + M.run n q (feed p (prepend a (fun _ => z)))) % 2^n = 0

private theorem edgeValid {n : Nat} {q : Q} {k : Nat} {z : A}
    (h : M.EdgeTests n q k z) (r : Nat) (s : Q) (reach : ∃ p, M.After n q p r s) :
    M.Valid (M.canonical z) r s := by
  induction r generalizing s with
  | zero => simp [Valid, canonical, run]
  | succ r ih =>
    obtain ⟨p, path, hsteps⟩ := h.2 r s reach
    intro a
    constructor
    · unfold canonical
      rw [doubleResidue]
      have eq := M.transfer path (cancelOffset ((hsteps z).trans (hsteps a).symm))
      have same : prepend z (fun _ => z) = fun _ => z := by
        funext i
        cases i <;> rfl
      rw [same] at eq
      exact eq
    · exact ih _ ⟨_, M.extend path a⟩

theorem edge_iff (n : Nat) (q : Q) (k : Nat) (z : A) :
    (∀ x, (k + M.run n q x) % 2^n = 0) ↔ M.EdgeTests n q k z := by
  constructor
  · intro h
    refine ⟨h _, ?_⟩
    rintro r s ⟨p, hp⟩
    exact ⟨p, hp, fun _ => h _⟩
  · intro h
    apply (M.zero_iff z n q k).mpr
    refine ⟨M.canonical z, M.edgeValid h n q ⟨[], .nil _ _⟩, ?_⟩
    rw [canonical, Nat.add_mod_mod]
    exact h.1

end MBA.Machine
