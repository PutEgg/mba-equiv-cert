/-
A concrete optimality theorem for the split-mask family at every positive
word width. This file uses the actual BitVec operations on all five
coefficients and all three input words. No parser or extraction is involved.
-/
import Minimum
namespace MBA.Split

abbrev W (n : Nat) := BitVec (n+1)
structure Words (n : Nat) where
  x : W n
  y : W n
  z : W n

structure Col (n : Nat) where
  k : W n
  a : W n
  b : W n
  c : W n
  d : W n

variable {n : Nat}

def add (u v : Col n) : Col n :=
  ⟨u.k+v.k, u.a+v.a, u.b+v.b, u.c+v.c, u.d+v.d⟩

def term (u : Col n) (p : Words n) : W n :=
  u.k + u.a*p.x + u.b*p.y +
    u.c*((p.x+p.y) &&& p.z) + u.d*((p.x+p.y) &&& ~~~p.z)

private theorem addTerm (u v : Col n) (p : Words n) :
    term (add u v) p = term u p + term v p := by
  simp only [term, add, BitVec.add_mul]
  ac_rfl

private theorem size (n : Nat) : 2^(n+1) = 2^n + 2^n := by
  rw [Nat.pow_succ, Nat.mul_two]

def eval (n : Nat) : MBA.Evaluation (Col n) (Words n) (2^n) where
  value u p := (term u p).toNat
  plus := add
  bounded u p := by
    rw [← size]
    exact (term u p).isLt
  additive u v p := by
    rw [addTerm, BitVec.toNat_add, size]

theorem splitMask (s z : W n) : (s &&& z) + (s &&& ~~~z) = s := by
  have disjoint : (s &&& z) &&& (s &&& ~~~z) = 0 := by
    calc
      _ = (s &&& s) &&& (z &&& ~~~z) := by ac_rfl
      _ = 0 := by simp
  rw [BitVec.add_eq_or_of_and_eq_zero _ _ disjoint, ← BitVec.and_or_distrib_left]
  simp

def tests (n : Nat) : Fin 4 → Words n
  | 0 => ⟨0,0,0⟩
  | 1 => ⟨1,0,0⟩
  | 2 => ⟨0,1,0⟩
  | 3 => ⟨1,0,1⟩

private theorem regroup (a b c d : W n) : a+b+(c+d) = a+c+(b+d) := by
  rw [BitVec.add_assoc, BitVec.add_assoc a c, ← BitVec.add_assoc b, BitVec.add_comm b c,
      BitVec.add_assoc]

theorem enough (u : Col n) (pass : ∀ i, (eval n).value u (tests n i) = 0) :
    ∀ p, (eval n).value u p = 0 := by
  have eq (i : Fin 4) : term u (tests n i) = 0 :=
    BitVec.eq_of_toNat_eq (pass i)
  have h0 := eq 0
  have h1 := eq 1
  have h2 := eq 2
  have h3 := eq 3
  simp [tests, term] at h0
  simp [tests, term, h0] at h1 h2 h3
  have hc : u.c = u.d := (BitVec.add_right_inj u.a).mp (h3.trans h1.symm)
  intro p
  change (term u p).toNat = _
  have hz : term u p = 0 := by
    simp only [term, h0, hc, BitVec.zero_add]
    rw [BitVec.add_assoc _ (u.d * _) (u.d * _), ← BitVec.mul_add, splitMask, BitVec.mul_add]
    calc
      _ = (u.a+u.d)*p.x + (u.b+u.d)*p.y := by
        simp only [BitVec.add_mul]
        exact regroup _ _ _ _
      _ = 0 := by simp [h1, h2]
  rw [hz]
  rfl

def cols (n : Nat) : Fin 4 → Col n
  | 0 => ⟨.intMin _, .intMin _, .intMin _, 0, 0⟩
  | 1 => ⟨0, .intMin _, 0, .intMin _, 0⟩
  | 2 => ⟨0, 0, .intMin _, 0, 0⟩
  | 3 => ⟨0, 0, 0, .intMin _, 0⟩

private theorem four (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega

theorem separates (n : Nat) : (eval n).Separates (tests n) (cols n) := by
  have one : 2^n % 2^(n+1) = 2^n :=
    Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self n))
  have two : (2^n + 2^n) % 2^(n+1) = 0 := by rw [← size, Nat.mod_self]
  have hv := BitVec.toNat_intMin_of_pos (Nat.succ_pos n)
  intro i j
  rcases four i with rfl | rfl | rfl | rfl <;>
    rcases four j with rfl | rfl | rfl | rfl <;>
      simp [eval, tests, cols, term, hv, one, two]

/-- The four displayed inputs decide every coefficient vector at width
    n+1, and no complete list at that width can be shorter. -/
theorem optimal (n : Nat) (s : List (Words n)) (ok : (eval n).Complete s) :
    4 ≤ s.length :=
  (eval n).minimum (Nat.pow_pos (by decide)) (tests n) (cols n) enough (separates n) s ok

end MBA.Split
