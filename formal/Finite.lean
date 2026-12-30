/- Proof by finite cases over an entire input domain. Blocks are checked
   by kernel reduction. Joining intervals only needs their endpoints. -/
import Std
namespace MBA.Finite
def scan (f : Nat → Bool) (start : Nat) : Nat → Bool
  | 0 => true
  | n+1 => f (start+n) && scan f start n

def Covers (f : Nat → Bool) (start count : Nat) : Prop :=
  ∀ i, i < count → f (start+i) = true

theorem block (f : Nat → Bool) (start count : Nat)
    (h : scan f start count = true) : Covers f start count := by
  intro i hi
  induction count with
  | zero => omega
  | succ n ih =>
    have h' := Bool.and_eq_true_iff.mp h
    by_cases k : i = n
    · rw [k]
      exact h'.1
    · exact ih h'.2 (by omega)

theorem join (f : Nat → Bool) (start size : Nat)
    (a : Covers f start size) (b : Covers f (start + size) size) :
    Covers f start (size + size) := by
  intro i hi
  by_cases h : i < size
  · exact a i h
  · have t := b (i-size) (by omega)
    rw [show start+size+(i-size)=start+i by omega] at t
    exact t
end MBA.Finite
