/-
  An explicit family where a smallest shared test set is strictly larger
  than either one-side minimum and strictly smaller than the joint minimum.
  Words have modulus m+m. For w-bit words take m = 2^(w-1).

  The observations are the intercept, x and one indicator at each marked x.
  Instead of storing a correction to the affine part at a marked point,
  store the desired value there. These are independent coordinates.
-/
import Minimum

namespace MBA.Shared

abbrev Word (m : Nat) := Fin (m+m)
abbrev Coeff (m : Nat) := Nat × Nat × (Word m → Nat)

variable {m : Nat}

def eval (marked : Word m → Bool) : Evaluation (Coeff m) (Word m) m where
  value c x := (if marked x then c.2.2 x else c.1 + c.2.1*x.val) % (m+m)
  plus c d := (c.1 + d.1, c.2.1 + d.2.1, fun x => c.2.2 x + d.2.2 x)
  bounded := by
    intro _ x
    exact Nat.mod_lt _ (by have := x.isLt; omega)
  additive := by
    intro c d x
    cases h : marked x
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_mul]
      rw [show c.1 + d.1 + (c.2.1*x.val + d.2.1*x.val) =
               c.1 + c.2.1*x.val + (d.1 + d.2.1*x.val) by omega]
      exact Nat.add_mod _ _ _
    · simp only [↓reduceIte]
      exact Nat.add_mod _ _ _

def low (x : Word m) : Bool := decide (x.val + 1 < m)
def high (x : Word m) : Bool := decide (m ≤ x.val ∧ x.val + 1 < m+m)
def both (x : Word m) : Bool := low x || high x

def pulse (a : Word m) : Coeff m := (0, 0, fun x => if a = x then m else 0)

private theorem pulseAt (F : Word m → Bool) {a : Word m} (ha : F a = true) (x : Word m) :
    (eval F).value (pulse a) x = if a = x then m else 0 := by
  by_cases h : a = x
  · subst x
    have hm : m < m+m := by have := a.isLt; omega
    simp [eval, pulse, ha, Nat.mod_eq_of_lt hm]
  · simp [eval, pulse, h]

private theorem markedForces {k : Nat} (F : Word m → Bool) (p : Fin k → Word m)
    (inside : ∀ i, F (p i) = true) (inj : ∀ i j, p i = p j ↔ i = j)
    (s : List (Word m)) :
    (eval F).Forces s F p (fun i => pulse (p i)) where
  binaryOn := by
    intro i x _
    rw [pulseAt F (inside i)]
    split <;> simp
  separated := by
    intro i j
    simp only [pulseAt F (inside i), inj]
  outside := by
    intro i x hx
    rw [pulseAt F (inside i), if_neg]
    intro h
    rw [← h, inside] at hx
    contradiction

def line (m b i : Nat) : Coeff m := (m * (b+i+1), m, fun _ => 0)

private theorem lineAt (F : Word m → Bool) (b i : Nat) (x : Word m) (hx : F x = false) :
    (eval F).value (line m b i) x = m * ((b+i+1+x.val) % 2) := by
  simp only [eval, hx, Bool.false_eq_true, ↓reduceIte, line]
  rw [← Nat.mul_add]
  simpa only [Nat.mul_two] using (Nat.mul_mod_mul_left m (b+i+1+x.val) 2)

private theorem outsideForces (F : Word m → Bool) (q : Fin 2 → Word m)
    (b : Nat) (seq : ∀ i, (q i).val = b+i.val) (off : ∀ i, F (q i) = false)
    (s : List (Word m)) :
    (eval F).Forces s (fun x => !F x) q (fun i => line m b i.val) where
  binaryOn := by
    intro i x _
    cases h : F x with
    | true => left; simp [eval, h, line]
    | false =>
      rw [lineAt F _ _ x h]
      have h2 : (b+i.val+1+x.val)%2 = 0 ∨ (b+i.val+1+x.val)%2 = 1 := by omega
      rcases h2 with h2 | h2 <;> simp [h2]
  separated := by
    intro i j
    rw [lineAt F _ _ _ (off j), seq j]
    by_cases h : i = j
    · rw [if_pos h, show (b+i.val+1+(b+j.val))%2 = 1 by omega, Nat.mul_one]
    · rw [if_neg h, show (b+i.val+1+(b+j.val))%2 = 0 by omega, Nat.mul_zero]
  outside := by
    intro i x hx
    have h : F x = true := by simpa using hx
    simp [eval, h, line]

private theorem cover (F : Word m → Bool) (s : List (Word m))
    (allMarked : ∀ x, F x = true → x ∈ s)
    (a b : Word m) (ha : a ∈ s) (hb : b ∈ s)
    (fa : F a = false) (fb : F b = false) (adj : b.val = a.val+1) :
    (eval F).Complete s := by
  intro c h x
  cases hx : F x with
  | true => exact h x (allMarked x hx)
  | false =>
    have a0 := h a ha
    have b0 := h b hb
    simp only [eval, fa, fb, hx, Bool.false_eq_true, ↓reduceIte] at a0 b0 ⊢
    rw [adj, Nat.mul_succ, ← Nat.add_assoc] at b0
    have da := Nat.dvd_of_mod_eq_zero a0
    have db := Nat.dvd_of_mod_eq_zero b0
    have slope := (Nat.dvd_add_iff_right da).mpr db
    have intercept := (Nat.dvd_add_iff_left (Nat.dvd_mul_right_of_dvd slope a.val)).mpr da
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add intercept (Nat.dvd_mul_right_of_dvd slope x.val))

def leftPoint (i : Fin (m-1)) : Word m := ⟨i.val, by omega⟩
def rightPoint (i : Fin (m-1)) : Word m := ⟨m+i.val, by omega⟩

private theorem leftForced (s : List (Word m)) :
    (eval low).Forces s low leftPoint (fun i => pulse (leftPoint i)) := by
  apply markedForces
  · intro i; simp [low, leftPoint]; omega
  · intro i j; exact ⟨fun h => Fin.ext (congrArg (@Fin.val (m+m)) h), congrArg leftPoint⟩

private theorem rightForced (s : List (Word m)) :
    (eval high).Forces s high rightPoint (fun i => pulse (rightPoint i)) := by
  apply markedForces
  · intro i; simp [high, rightPoint]; omega
  · intro i j
    constructor
    · intro h
      have e : m+i.val = m+j.val := congrArg Fin.val h
      exact Fin.ext (Nat.add_left_cancel e)
    · exact congrArg rightPoint


def loList (m : Nat) := List.ofFn (@leftPoint m)
def hiList (m : Nat) := List.ofFn (@rightPoint m)

private theorem loMem (x : Word m) (h : low x = true) : x ∈ loList m := by
  simp [low] at h
  exact List.mem_ofFn.mpr ⟨⟨x.val, by omega⟩, rfl⟩

private theorem hiMem (x : Word m) (h : high x = true) : x ∈ hiList m := by
  simp [high] at h
  refine List.mem_ofFn.mpr ⟨⟨x.val-m, by omega⟩, Fin.ext ?_⟩
  change m+(x.val-m) = x.val
  omega

def fromZero (hm : 4 ≤ m) (i : Fin 2) : Word m := ⟨i.val, by omega⟩
def fromHalf (hm : 4 ≤ m) (i : Fin 2) : Word m := ⟨m+i.val, by omega⟩

theorem separateLeft (hm : 4 ≤ m) :
    (∃ s : List (Word m), s.length = m+1 ∧ (eval low).Complete s) ∧
    ∀ s : List (Word m), (eval low).Complete s → m+1 ≤ s.length := by
  have off : ∀ i, low (fromHalf hm i) = false := by
    intro i; simp [low, fromHalf] <;> omega
  constructor
  · refine ⟨loList m ++ [fromHalf hm 0, fromHalf hm 1], ?_, ?_⟩
    · simp [loList]; omega
    · exact cover low _ (fun x hx => List.mem_append_left _ (loMem x hx))
        _ _ (by simp) (by simp) (off 0) (off 1) rfl
  · intro s hs
    have a := (eval low).sharedLower (eval low) (by omega) hs hs (leftForced s)
      (outsideForces low (fromHalf hm) m (fun _ => rfl) off s) s hs hs
    omega

theorem separateRight (hm : 4 ≤ m) :
    (∃ s : List (Word m), s.length = m+1 ∧ (eval high).Complete s) ∧
    ∀ s : List (Word m), (eval high).Complete s → m+1 ≤ s.length := by
  have off : ∀ i, high (fromZero hm i) = false := by
    intro i; simp [high, fromZero]; omega
  constructor
  · refine ⟨hiList m ++ [fromZero hm 0, fromZero hm 1], ?_, ?_⟩
    · simp [hiList]; omega
    · exact cover high _ (fun x hx => List.mem_append_left _ (hiMem x hx))
        _ _ (by simp) (by simp) (off 0) (off 1) rfl
  · intro s hs
    have a := (eval high).sharedLower (eval high) (by omega) hs hs (rightForced s)
      (outsideForces high (fromZero hm) 0 (fun i => (Nat.zero_add i.val).symm) off s) s hs hs
    omega

theorem shared (hm : 4 ≤ m) :
    (∃ s : List (Word m), s.length = m+m-2 ∧ (eval low).Complete s ∧ (eval high).Complete s) ∧
    ∀ s : List (Word m), (eval low).Complete s → (eval high).Complete s → m+m-2 ≤ s.length := by
  constructor
  · have lh : ∀ i, fromHalf hm i ∈ hiList m := by
      intro i; apply hiMem; simp [high, fromHalf]; omega
    have hl : ∀ i, fromZero hm i ∈ loList m := by
      intro i; apply loMem; simp [low, fromZero]; omega
    refine ⟨loList m ++ hiList m, ?_, ?_, ?_⟩
    · simp [loList, hiList]; omega
    · refine cover low _ (fun x hx => List.mem_append_left _ (loMem x hx)) _ _
        (List.mem_append_right _ (lh 0)) (List.mem_append_right _ (lh 1)) ?_ ?_ rfl
      all_goals simp [low, fromHalf] <;> omega
    · refine cover high _ (fun x hx => List.mem_append_right _ (hiMem x hx)) _ _
        (List.mem_append_left _ (hl 0)) (List.mem_append_left _ (hl 1)) ?_ ?_ rfl
      all_goals simp [high, fromZero] <;> omega
  · intro s hs ht
    have rf := rightForced s
    have cut : (eval high).Forces s (fun x => !low x) rightPoint (fun i => pulse (rightPoint i)) := by
      refine ⟨rf.binaryOn, rf.separated, ?_⟩
      intro i x hx
      apply rf.outside
      simp [low] at hx
      simp [high]; omega
    have a := (eval low).sharedLower (eval high) (by omega) hs ht (leftForced s) cut s hs ht
    omega


def isolate (a : Word m) : Coeff m :=
  if both a then pulse a else (if a.val+1 = m then 1 else m+1, 1, fun _ => 0)

private theorem rest (x : Word m) (hx : both x = false) :
    x.val+1 = m ∨ x.val+1 = m+m := by
  simp [both, low, high] at hx
  omega

private theorem isolateAt (hm : 4 ≤ m) (a x : Word m) :
    (eval both).value (isolate a) x = if a = x then m else 0 := by
  unfold isolate
  cases ha : both a with
  | true => exact pulseAt both ha x
  | false =>
    cases hx : both x with
    | true =>
      have ne : a ≠ x := by intro h; rw [h, hx] at ha; contradiction
      simp [eval, hx, ne]
    | false =>
      have aa := rest a ha
      have xx := rest x hx
      have ext : a = x ↔ a.val = x.val := Fin.ext_iff
      have mm : m % (m+m) = m := Nat.mod_eq_of_lt (by omega)
      simp only [eval, Bool.false_eq_true, ↓reduceIte, hx, Nat.one_mul]
      by_cases h : a.val+1 = m
      · rw [if_pos h]
        rcases xx with u | u
        · rw [if_pos (ext.mpr (by omega)), show 1+x.val=m by omega, mm]
        · rw [if_neg (mt ext.mp (by omega)), show 1+x.val=m+m by omega, Nat.mod_self]
      · rw [if_neg h]
        rcases xx with u | u
        · rw [if_neg (mt ext.mp (by omega)), show m+1+x.val=m+m by omega, Nat.mod_self]
        · rw [if_pos (ext.mpr (by omega)), show m+1+x.val=m+(m+m) by omega, Nat.add_mod_right, mm]

theorem joint (hm : 4 ≤ m) :
    (∃ s : List (Word m), s.length = m+m ∧ (eval both).Complete s) ∧
    ∀ s : List (Word m), (eval both).Complete s → m+m ≤ s.length := by
  constructor
  · exact ⟨List.finRange _, by simp, fun _ h x => h x (List.mem_finRange x)⟩
  · exact (eval both).minimum (by omega) id isolate (fun _ h => h) (isolateAt hm)

/-- The three cardinalities are strict for every m ≥ 4. -/
theorem gaps (hm : 4 ≤ m) : m+1 < m+m-2 ∧ m+m-2 < m+m := by omega

end MBA.Shared
