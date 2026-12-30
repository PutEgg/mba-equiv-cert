/- Logical right shifts with a count given by bits. The domain lemma is
   separate from the software implementing typed graph transformations. -/
import Std

namespace MBA.Barrel

/-- A chain of conditional shifts, reading the low digit of the count first. -/
def stages {w : Nat} (x : BitVec w) (stride k : Nat) : Nat → BitVec w
  | 0 => x
  | n + 1 =>
    let y := if k % 2 = 1 then x >>> stride else x
    stages y (2 * stride) (k / 2) n

theorem exactStages {w : Nat} (n : Nat) (x : BitVec w) (stride k : Nat)
    (fits : k < 2^n) : stages x stride k n = x >>> (k * stride) := by
  induction n generalizing x stride k with
  | zero =>
    have hk : k = 0 := by simpa using fits
    simp [stages, hk]
  | succ n ih =>
    rw [Nat.pow_succ] at fits
    have small : k / 2 < 2 ^ n := by omega
    rw [stages, ih _ _ _ small]
    have twice : k / 2 * (2 * stride) = (k / 2 * 2) * stride := Nat.mul_assoc _ _ _ |>.symm
    rw [twice]
    split
    · rw [← BitVec.shiftRight_add]
      have e : k = 1 + k / 2 * 2 := by omega
      have h : stride + k / 2 * 2 * stride = k * stride := by
        calc
          _ = (1 + k / 2 * 2) * stride := by rw [Nat.add_mul, Nat.one_mul]
          _ = k * stride := by rw [← e]
      rw [h]
    · have e : k / 2 * 2 = k := by omega
      rw [e]

theorem runtime {w m : Nat} (x : BitVec w) (k : BitVec m) :
    stages x 1 k.toNat m = x >>> k := by
  rw [exactStages m x 1 k.toNat k.isLt, Nat.mul_one]
  rfl

/-- An upper bound on the count justifies dropping all higher bits. -/
theorem trim {w : Nat} (k : BitVec w) (n b : Nat) (legal : k.toNat < n)
    (enough : n ≤ 2^b) : ((k.setWidth b).setWidth w) = k := by
  have h : k.toNat < 2^b := Nat.lt_of_lt_of_le legal enough
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt k.isLt]

/-- Each legal tuple is fixed by the transformation. Both the universal
    obligation and the separate nonemptiness requirement are preserved. -/
theorem domain {α : Type} (D Q : α → Prop) (f : α → α)
    (fixes : ∀ x, D x → f x = x) :
    ((∃ x, D (f x)) ∧ (∀ x, D (f x) → Q (f x))) ↔
    ((∃ x, D x) ∧ (∀ x, D x → Q x)) := by
  constructor
  · rintro ⟨⟨x,h⟩,all⟩
    refine ⟨⟨f x,h⟩, ?_⟩
    intro y hy
    have t := all y
    rw [fixes y hy] at t
    exact t hy
  · rintro ⟨⟨x,h⟩,all⟩
    exact ⟨⟨x, by rwa [fixes x h]⟩, fun t => all (f t)⟩

/-- The selected arm of a conditional is the only one whose value matters.
    This fact assumes that its condition is already defined. -/
theorem selected {α : Type} (P : Prop) [Decidable P] (a b c d : α)
    (positive : P → a = c) (negative : ¬P → b = d) :
    (if P then a else b) = (if P then c else d) := by
  split
  · exact positive ‹P›
  · exact negative ‹¬P›

end MBA.Barrel
