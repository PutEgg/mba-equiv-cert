/- At one legal logical shift, separate the choice of high bits from
   the promise about discarded low bits. No reflected computation. -/
import Signedness

namespace MBA.Exact
open BitVec

variable {n : Nat}

theorem recoverBit (x : BitVec n) (c i : Nat) (hi : i < n) :
    ((x >>> c) <<< c).getLsbD i = (decide (c ≤ i) && x.getLsbD i) := by
  rw [getLsbD_shiftLeft, getLsbD_ushiftRight]
  by_cases h : c ≤ i
  · simp [h, hi, Nat.add_sub_of_le h]
  · simp [h]

theorem recoverMask (x : BitVec n) (c : Nat) :
    (x >>> c) <<< c = x &&& (allOnes n <<< c) := by
  apply eq_of_getLsbD_eq
  intro i hi
  rw [recoverBit x c i hi,getLsbD_and,getLsbD_shiftLeft]
  by_cases h : c ≤ i
  · simp [h,hi,show i-c < n by omega]
  · simp [h]

theorem recoverSigned (x : BitVec n) (c : Nat) (h : c ≤ n) :
    (x.sshiftRight c) <<< c = x &&& (allOnes n <<< c) := by
  rw [← recoverMask]
  apply Classical.byContradiction
  intro d
  have r := (Signedness.afterLeft (s := c) x h).mp (Ne.symm d)
  exact (Nat.lt_irrefl c) r.2

theorem exactIff (x : BitVec n) {c : Nat} (hc : c ≤ n) :
    (x >>> c) <<< c = x ↔ ∀ i, i < c → x.getLsbD i = false := by
  constructor
  · intro h i hi
    have hx := congrArg (fun z => z.getLsbD i) h
    change ((x >>> c) <<< c).getLsbD i = _ at hx
    rw [recoverBit _ _ _ (by omega)] at hx
    simpa [show ¬c ≤ i by omega] using hx.symm
  · intro h
    apply eq_of_getLsbD_eq
    intro i hi
    rw [recoverBit x c i hi]
    by_cases b : c ≤ i
    · simp [b]
    · simp [b,h i (by omega)]

/-- If the continuation returns a defined value with a poison operand,
    replacing that operand with any particular word preserves the answer.
    This is monotonicity for the flat order with bottom `none`. -/
def MonotoneAtBottom {α β : Type} (f : Option α → Option β) :=
  ∀ y, f none = some y → ∀ x, f (some x) = some y

def checked {α : Type} (pass : Bool) (x : α) : Option α :=
  if pass then some x else none

/-- Validity of the combined edit is the intersection of validities on
    the original legal domain. Its value there is the signed result. -/
theorem combined {α β : Type} (f : Option α → Option β)
    (hf : MonotoneAtBottom f) (x y : α) (pass : Bool) (z : β)
    (ok : f (some x) = some z) :
    (f (checked pass x) = some z ∧ f (checked pass y) = f (some y)) ∨
    (f (checked pass x) = none ∧ f (checked pass y) = none) := by
  cases pass
  · simp only [checked,Bool.false_eq_true,↓reduceIte]
    cases h : f none with
    | none => exact Or.inr ⟨rfl,rfl⟩
    | some b =>
      exact Or.inl ⟨(hf b h x).symm.trans ok,(hf b h y).symm⟩
  · exact Or.inl ⟨ok,rfl⟩

theorem union {α β : Type} (f : Option α → Option β)
    (hf : MonotoneAtBottom f) (x y : α) (pass : Bool) (z : β)
    (ok : f (some x) = some z) :
    f (checked pass y) ≠ some z ↔ f (some y) ≠ some z ∨ f (checked pass x) ≠ some z := by
  rcases combined f hf x y pass z ok with ⟨a,b⟩|⟨a,b⟩ <;> simp [a,b]

end MBA.Exact
