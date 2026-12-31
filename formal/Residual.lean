/-
  Soundness of top-down row selection. The zero-completed path is the
  anchor of a residual. A step is charged only once per distinct change
  of anchor. Skipped levels and constant residuals have no charge.
  This is a conditional span argument, independent of parsing, diagram
  construction and the two elimination routines.
-/
import Span

namespace MBA.Residual

variable {R V K : Type} [Zero V] [Add V] [SMul R V]

/-- Translate a subtree by a constant without changing an edge difference.
    The two identities are the additive group laws used below. -/
structure Differences (R V : Type) [Zero V] [Add V] [SMul R V] where
  neg : R
  move : ∀ u v : V, u + (v + neg • u) = v
  cancel : ∀ a u v : V, (a + v) + neg • (a + u) = v + neg • u

abbrev Path := List Bool

variable (D : Differences R V)

/-- Equal residual keys permit an arbitrary constant translation.
    For decision diagrams this translation is the contribution of the
    slots that have already reached terminals on either path. -/
def Comparable (F : Path → V) (p q : Path) : Prop :=
  ∃ c, ∀ s : Path, F (p ++ s) = c + F (q ++ s)

theorem delta {F : Path → V} {p q : Path} (same : Comparable F p q) :
    F (p ++ [true]) + D.neg • F p =
    F (q ++ [true]) + D.neg • F q := by
  obtain ⟨c, h⟩ := same
  have base : F p = c + F q := by simpa using h []
  rw [h [true], base, D.cancel]

include D in
/-- A representative of each encountered nontrivial key supplies the
    rows at its anchor and the opposite child. The former is inherited. -/
theorem cover (F : Path → V) (key : Path → Option K) (rep : K → Path)
    (keep : V → Prop) (n : Nat)
    (root : keep (F []))
    (base : ∀ p : Path, p.length < n → F (p ++ [false]) = F p)
    (done : ∀ p : Path, p.length < n → key p = none → F (p ++ [true]) = F p)
    (share : ∀ p : Path, p.length < n → ∀ k, key p = some k →
      Comparable F p (rep k) ∧ keep (F (rep k)) ∧ keep (F (rep k ++ [true])))
    (p : Path) (bound : p.length ≤ n) : Span R keep (F p) := by
  suffices aux : ∀ q : Path, q.length ≤ n → Span R keep (F q.reverse) by
    simpa using aux p.reverse (by simpa using bound)
  intro q
  induction q with
  | nil => exact fun _ => .gen root
  | cons bit ys ih =>
    intro h
    rw [List.reverse_cons]
    let xs := ys.reverse
    have shorter : xs.length < n := by simpa [xs] using h
    have old : Span R keep (F xs) := ih (by simp at h; omega)
    cases bit with
    | false => rw [base xs shorter]; exact old
    | true =>
      cases e : key xs with
      | none => rw [done xs shorter e]; exact old
      | some k =>
        obtain ⟨same, a, b⟩ := share xs shorter k e
        have change : Span R keep (F (xs ++ [true]) + D.neg • F xs) := by
          rw [delta D same]
          exact .plus (.gen b) (.scale D.neg (.gen a))
        have h := Span.plus old change
        rw [D.move] at h
        exact h

/-- A finite decision tree for a Boolean guard. At a terminal accepting
    all continuations the caller can stop early. -/
inductive Guard where
  | leaf (b : Bool)
  | branch (lo hi : Guard)

namespace Guard

abbrev Bits := Nat → Bool
def tail (x : Bits) : Bits := fun i => x (i+1)
def push (b : Bool) (x : Bits) : Bits
  | 0 => b
  | n+1 => x n

def test : Guard → Bits → Bool
  | leaf b, _ => b
  | branch l h, x => if x 0 then test h (tail x) else test l (tail x)

def live : Guard → Bool
  | leaf b => b
  | branch l h => live l || live h

def pull : Guard → Bits → Bits
  | leaf _, x => x
  | branch l h, x =>
    if (x 0 && live h) || !live l then push true (pull h (tail x))
    else push false (pull l (tail x))

theorem admitted (g : Guard) (x : Bits) : test g x = true → live g = true := by
  induction g generalizing x with
  | leaf b => exact fun h => h
  | branch l h il ih =>
    intro ok
    cases e : x 0 with
    | false =>
      have a := il (tail x) (by simpa [test,e] using ok)
      simp [live,a]
    | true =>
      have a := ih (tail x) (by simpa [test,e] using ok)
      simp [live,a]

theorem maps (g : Guard) (x : Bits) (ok : live g = true) :
    test g (pull g x) = true := by
  induction g generalizing x with
  | leaf b => exact ok
  | branch l h il ih =>
    cases a : live l <;> cases b : live h <;> cases e : x 0 <;>
      simp [live,a,b] at ok <;>
      simp [test,pull,a,b,e,push] <;>
      first | exact ih (tail x) b | exact il (tail x) a

theorem rebuild (x : Bits) : push (x 0) (tail x) = x := by
  funext n
  cases n <;> rfl

theorem fixes (g : Guard) (x : Bits) (ok : test g x = true) :
    pull g x = x := by
  induction g generalizing x with
  | leaf b => rfl
  | branch l h il ih =>
    cases e : x 0 with
    | false =>
      have a : test l (tail x) = true := by simpa [test,e] using ok
      simp only [pull,e,admitted l _ a,Bool.false_and,Bool.not_true,Bool.or_self,
        Bool.false_eq_true,↓reduceIte,il (tail x) a]
      simpa [e] using rebuild x
    | true =>
      have b : test h (tail x) = true := by simpa [test,e] using ok
      simp only [pull,e,admitted h _ b,Bool.true_and,Bool.true_or,↓reduceIte,ih (tail x) b]
      simpa [e] using rebuild x

omit [Zero V] [Add V] in
theorem sameRows (g : Guard) (h : live g = true) (F : Bits → V) (v : V) :
    (∃ x, test g x = true ∧ F x = v) ↔ (∃ y, F (pull g y) = v) := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, by rw [fixes g x hx]⟩
  · rintro ⟨y, rfl⟩
    exact ⟨pull g y, maps g y h, rfl⟩

end Guard
end MBA.Residual
