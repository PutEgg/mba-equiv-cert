/- A semantic cut rule for straight-line, totalized value traces.
   Each instruction has a value and a separate side condition.
   The input projection can read any finite portion of the environment.
   A fresh word is shared between the two abstract executions at each
   omitted instruction. Its two real executions need agree only when
   we use the abstract execution to classify a point. -/
import Std

namespace MBA.Cuts

variable {V A : Type}

structure Step (V A : Type) where
  read : List V → A
  val : Bool → A → V
  ok : Bool → A → Prop
  keep : Bool
  common : keep = false → ∀ x, val true x = val false x ∧ (ok true x ↔ ok false x)

structure State (V : Type) where
  env : List V
  live : Prop

structure Pair (V : Type) where
  src : State V
  tgt : State V
  agree : Prop

def check (p : Prop) (r : State V) : State V := ⟨r.env, p ∧ r.live⟩

def run (b : Bool) : List (Step V A) → List V → State V
  | [], s => ⟨s, True⟩
  | i::is, s =>
    let x := i.read s
    check (i.ok b x) (run b is (i.val b x :: s))

def cut : List (Step V A) → List V → List V → List V → Pair V
  | [], _, s, t => ⟨⟨s, True⟩, ⟨t, True⟩, True⟩
  | _::_, [], s, t => ⟨⟨s, False⟩, ⟨t, False⟩, False⟩
  | i::is, v::vs, s, t =>
    let x := i.read s
    let y := i.read t
    if i.keep then
      let r := cut is vs (i.val false x :: s) (i.val true y :: t)
      ⟨check (i.ok false x) r.src, check (i.ok true y) r.tgt, r.agree⟩
    else
      let r := cut is vs (v :: s) (v :: t)
      ⟨r.src, r.tgt, x = y ∧ r.agree⟩

/-- Instantiate the free values with source results. At an omitted
    instruction, a source-valid call is also target-valid if its
    operands are equal. The remaining target values then agree. -/
theorem realize (p : List (Step V A)) (s t : List V) (h : (run false p s).live) :
    ∃ vs, vs.length = p.length ∧
      (cut p vs s t).src.env = (run false p s).env ∧
      (cut p vs s t).src.live ∧
      ((cut p vs s t).agree → (cut p vs s t).tgt = run true p t) := by
  induction p generalizing s t with
  | nil => exact ⟨[], rfl, rfl, trivial, fun _ => rfl⟩
  | cons i is ih =>
    have hl : i.ok false (i.read s) := h.1
    have hr : (run false is (i.val false (i.read s) :: s)).live := h.2
    cases hk : i.keep with
    | true =>
      obtain ⟨vs,len,env,l,a⟩ := ih _ (i.val true (i.read t) :: t) hr
      refine ⟨i.val false (i.read s) :: vs, by simp [len], ?_⟩
      simp only [cut,hk,if_true,run,check]
      exact ⟨env,⟨hl,l⟩,fun e => by rw [a e]⟩
    | false =>
      obtain ⟨vs,len,env,l,a⟩ := ih _ (i.val false (i.read s) :: t) hr
      refine ⟨i.val false (i.read s) :: vs, by simp [len], ?_⟩
      simp only [cut,hk,Bool.false_eq_true,if_false,run,check]
      refine ⟨env,l,?_⟩
      rintro ⟨e,g⟩
      obtain ⟨v,ok⟩ := i.common hk (i.read s)
      rw [← e,v,a g]
      simp only [ok.mpr hl,true_and]

def possible (observe : List V → V) (r : Pair V) (pass : Prop) : Prop :=
  r.src.live ∧ (r.agree → ((r.tgt.live ∧ observe r.src.env = observe r.tgt.env) ↔ pass))

/-- A property checked under either enlarged color guard holds for
    that color in the concrete execution. -/
theorem transfer (p : List (Step V A)) (s : List V) (observe : List V → V)
    (pass : Prop) (P : List V → Prop)
    (localProof : ∀ vs, vs.length = p.length →
      possible observe (cut p vs s s) pass → P (cut p vs s s).src.env)
    (live : (run false p s).live)
    (color : ((run true p s).live ∧ observe (run false p s).env = observe (run true p s).env) ↔ pass) :
    P (run false p s).env := by
  obtain ⟨vs,len,env,on,a⟩ := realize p s s live
  rw [← env]
  apply localProof vs len
  exact ⟨on,fun e => by rw [env,a e]; exact color⟩

/-- Preserve the whole domain test when shortening a barrel.
    The function argument includes both the word and its flag checks. -/
theorem shortCount {n k : Nat} (h : n ≤ 2^k) (x : Nat) (P : Nat → Prop) :
    (x < n ∧ P (x % 2^k)) ↔ (x < n ∧ P x) := by
  by_cases h' : x < n
  · rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h' h)]
  · simp [h']

/-- Same guard on both branches. -/
theorem cofactor {n : Nat} (g : Prop) (lo hi : BitVec n) :
    (g → lo = 0 ∧ hi = 0) ↔ (g → lo = 0 ∧ hi - lo = 0) := by
  constructor
  · intro eq a
    obtain ⟨l,h⟩ := eq a
    simp [l,h]
  · intro eq a
    obtain ⟨l,h⟩ := eq a
    exact ⟨l,by simpa [l] using h⟩

end MBA.Cuts
