/-
Signed carries for the arithmetic step from a weighted form to one
output stream. Inputs are arbitrary integer digit sequences. Setting
"reduce" to true reduces the next carry modulo the remaining width.
-/
import Std

namespace MBA.Lowering

abbrev Digits := Nat → Int
abbrev Terms := List (Int × Digits)

def tail (g : Digits) : Digits := fun i => g (i+1)

def weight : Nat → Digits → Int
  | 0, _ => 0
  | n+1, g => g 0 + 2 * weight n (tail g)

def nextCarry (reduce : Bool) (n : Nat) (q : Int) : Int :=
  if reduce then q % (2^n) else q

def emit (reduce : Bool) : Nat → Digits → Int → Int
  | 0, _, _ => 0
  | n+1, g, c => (c + g 0) % 2 + 2 *
      emit reduce n (tail g) (nextCarry reduce n ((c + g 0) / 2))

theorem carry (reduce : Bool) (n : Nat) (q : Int) :
    ∃ z : Int, q = nextCarry reduce n q + 2^n*z := by
  cases reduce
  · exact ⟨0, by simp [nextCarry]⟩
  · exact ⟨q / 2^n, (Int.emod_add_mul_ediv q (2^n)).symm⟩

theorem exactMultiple (reduce : Bool) (n : Nat) (g : Digits) (c : Int) :
    ∃ z : Int, c + weight n g = emit reduce n g c + 2^n*z := by
  induction n generalizing g c with
  | zero => exact ⟨c, by simp [weight, emit]⟩
  | succ n ih =>
    have a := Int.emod_add_mul_ediv (c + g 0) 2
    obtain ⟨u, hu⟩ := carry reduce n ((c + g 0) / 2)
    obtain ⟨v, hv⟩ := ih (tail g) (nextCarry reduce n ((c + g 0) / 2))
    refine ⟨u+v, ?_⟩
    rw [weight, emit, Int.pow_succ, Int.mul_comm (2^n : Int) 2,
        Int.mul_assoc, Int.mul_add (2^n : Int)]
    omega

theorem bounds (reduce : Bool) (n : Nat) (g : Digits) (c : Int) :
    0 ≤ emit reduce n g c ∧ emit reduce n g c < 2^n := by
  induction n generalizing g c with
  | zero => simp [emit]
  | succ n ih =>
    have h := ih (tail g) (nextCarry reduce n ((c + g 0) / 2))
    rw [emit, Int.pow_succ]
    omega

theorem correct (reduce : Bool) (n : Nat) (g : Digits) (c : Int) :
    emit reduce n g c = (c + weight n g) % (2^n) := by
  obtain ⟨z, hz⟩ := exactMultiple reduce n g c
  obtain ⟨lo, hi⟩ := bounds reduce n g c
  rw [hz, Int.add_mul_emod_self_left, Int.emod_eq_of_lt lo hi]

def column (k : Digits) : Terms → Digits
  | [] => k
  | (a, x) :: ts => fun i => a*x i + column k ts i

def affine (n : Nat) (k : Digits) : Terms → Int
  | [] => weight n k
  | (a, x) :: ts => a*weight n x + affine n k ts

theorem linear (n : Nat) (a : Int) (x y : Digits) :
    weight n (fun i => a*x i + y i) = a*weight n x + weight n y := by
  induction n generalizing x y with
  | zero => simp [weight]
  | succ n ih =>
    change a*x 0 + y 0 + 2*weight n (fun i => a*tail x i + tail y i) =
      a*(x 0 + 2*weight n (tail x)) + (y 0 + 2*weight n (tail y))
    rw [ih, Int.mul_add, Int.mul_add, ← Int.mul_assoc, Int.mul_comm 2 a,
        Int.mul_assoc]
    omega

theorem collect (n : Nat) (k : Digits) (ts : Terms) :
    weight n (column k ts) = affine n k ts := by
  induction ts with
  | nil => rfl
  | cons h ts ih =>
    obtain ⟨a,x⟩ := h
    rw [column, affine, linear, ih]

/-- Any finite collection of signed coefficients, any column streams,
    and either policy for the carry. The result is the canonical word. -/
theorem compile (reduce : Bool) (n : Nat) (k : Digits) (ts : Terms) :
    emit reduce n (column k ts) 0 = affine n k ts % (2^n) := by
  rw [correct, collect, Int.zero_add]

end MBA.Lowering
