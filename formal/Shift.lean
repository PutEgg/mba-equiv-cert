/-
Logical shifts and sparse support tests. This development uses no decision
oracle. Coefficients already incorporate the outer affine column. A support
is a bit mask of the input variables that occur in one multilinear monomial.
-/
import Std

namespace MBA.Shift

variable {w n : Nat}

/-- Bits beyond the width of a logical shift are zero. -/
theorem padding (x : BitVec w) (h i : Nat) (edge : w ≤ h+i) :
    (x >>> h).getLsbD i = false := by
  rw [BitVec.getLsbD_ushiftRight]
  exact BitVec.getLsbD_of_ge x _ edge

/-- A positive in-range right shift cannot emit its first bit from
    the current input bit and a fixed initial state. -/
theorem noncausal (h : Nat) (pos : 0 < h) (lt : h < w) :
    ¬ ∃ f : Bool → Bool, ∀ x : BitVec w,
      (x >>> h).getLsbD 0 = f (x.getLsbD 0) := by
  rintro ⟨f, hf⟩
  have z := hf 0
  have b := hf (BitVec.twoPow w h)
  have ne : h ≠ 0 := Nat.ne_of_gt pos
  simp at z
  simp [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_twoPow, lt, ne] at b
  simp [z] at b

def low (k : Nat) (x : BitVec w) : BitVec w := (x.setWidth k).setWidth w

/-- A low prefix of the result only needs a prefix of the source.
    This includes h+k beyond the original width. -/
theorem window (x : BitVec w) (k h : Nat) :
    low k (x >>> h) = (low (k+h) x) >>> h := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases inside : h + i < w
  · have ord : (h+i < k+h) ↔ i < k := by omega
    simp [low, BitVec.getLsbD_setWidth, hi, inside, ord]
  · have outside := BitVec.getLsbD_of_ge x (h+i) (by omega)
    simp [low, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, outside]

theorem highPart (x mask : BitVec w) :
    (x &&& ~~~mask) = x - (x &&& mask) := by
  have disjoint : (x &&& ~~~mask) &&& (x &&& mask) = 0 := by
    calc
      _ = (x &&& x) &&& (mask &&& ~~~mask) := by ac_rfl
      _ = 0 := by simp
  have split : (x &&& ~~~mask) + (x &&& mask) = x := by
    rw [BitVec.add_eq_or_of_and_eq_zero _ _ disjoint, ← BitVec.and_or_distrib_left]
    simp
  calc
    _ = (x &&& ~~~mask) + (x &&& mask) - (x &&& mask) :=
      (BitVec.add_sub_cancel _ _).symm
    _ = _ := by rw [split]

/-- Value of a sparse sum of square-free monomials at input mask x. -/
def eval (c : BitVec n → BitVec w) (x : BitVec n) : List (BitVec n) → BitVec w
  | [] => 0
  | t :: ts => (if t &&& x = t then c t else 0) + eval c x ts

private theorem smaller (t x : BitVec n) (sub : t &&& x = t) (ne : t ≠ x) :
    t.toNat < x.toNat := by
  have le : t.toNat ≤ x.toNat := by
    calc
      _ = (t &&& x).toNat := by rw [sub]
      _ ≤ _ := by rw [BitVec.toNat_and]; exact Nat.and_le_right
  exact Nat.lt_of_le_of_ne le (fun he => ne (BitVec.eq_of_toNat_eq he))

private theorem isolate (c : BitVec n → BitVec w) (x : BitVec n)
    (ts : List (BitVec n)) (nd : ts.Nodup)
    (prev : ∀ t ∈ ts, t.toNat < x.toNat → c t = 0) :
    eval c x ts = if x ∈ ts then c x else 0 := by
  induction ts with
  | nil => simp [eval]
  | cons t ts ih =>
    obtain ⟨fresh, nd'⟩ := List.nodup_cons.mp nd
    have tail := ih nd' (fun u hu => prev u (List.mem_cons_of_mem _ hu))
    by_cases same : t = x
    · subst t
      simp [eval, tail, fresh]
    · have drop : (if t &&& x = t then c t else 0) = 0 := by
        split
        · next h => exact prev t (by simp) (smaller t x h same)
        · rfl
      simp only [eval, drop, tail]
      simp [Ne.symm same]

/-- Unitriangularity on the listed supports. No downward-closure hypothesis. -/
theorem recover (ts : List (BitVec n)) (nd : ts.Nodup) (c : BitVec n → BitVec w)
    (pass : ∀ x ∈ ts, eval c x ts = 0) : ∀ x ∈ ts, c x = 0 := by
  have step : ∀ k : Nat, ∀ x ∈ ts, x.toNat < k → c x = 0 := by
    intro k
    induction k with
    | zero => intros; omega
    | succ k ih =>
      intro x hx bound
      have e := isolate c x ts nd (fun t ht h => ih t ht (by omega))
      rw [if_pos hx, pass x hx] at e
      exact e.symm
  exact fun x hx => step (x.toNat+1) x hx (by omega)

private theorem vanish (c : BitVec n → BitVec w) (x : BitVec n) (ts : List (BitVec n))
    (hz : ∀ t ∈ ts, c t = 0) : eval c x ts = 0 := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have h := hz t (by simp)
    have rest := ih (fun u hu => hz u (List.mem_cons_of_mem _ hu))
    simp [eval, h, rest]

/-- For every scalar column, vanishing on the indicator inputs suffices. -/
theorem complete (ts : List (BitVec n)) (nd : ts.Nodup) (c : BitVec n → BitVec w) :
    (∀ x ∈ ts, eval c x ts = 0) ↔ ∀ x, eval c x ts = 0 := by
  constructor
  · intro h x
    exact vanish c x ts (recover ts nd c h)
  · exact fun h x _ => h x

end MBA.Shift
