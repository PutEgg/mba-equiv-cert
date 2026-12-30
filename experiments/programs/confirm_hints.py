"""Additional ordinary proofs for the third prospective acyclic sample.

Use each frozen statement verbatim. Array subscripts in these proofs refer
to the let-bound instructions in those statements.
"""


def turn(width, direction):
    if width == 32:
        u, v = 2, 7
        first = "low32 x1"
        second = "back32 x1 (Or.inr rfl)"
        target = "x1"
        limit = "rfl"
    else:
        u, v = 3, 9
        first = "low64 x1"
        second = "back64 x1"
        target = "b0"
        limit = """by
    change ((x1.setWidth 64) % 64#64).toNat = _
    rw [BitVec.toNat_umod, BitVec.toNat_setWidth, Nat.mod_eq_of_lt
      (show x1.toNat < 2^64 by have := x1.isLt; omega)]
    rfl"""
    left, right = ("<<<", ">>>") if direction == "Left" else (">>>", "<<<")
    start = 0 if direction == "Right" else width
    return f"""  intro _
  let r := x1.toNat % {width}
  have hr : r < {width} := Nat.mod_lt _ (by decide)
  have hv : back {width} r < {width} := Nat.mod_lt _ (by decide)
  have p : a{u}.toNat = r := chosen (t := {width}#{width}) ({first}) hr
  have q : a{v}.toNat = back {width} r := chosen (t := {width}#{width}) ({second}) hv
  have b : ({target} % {width}#{width}).toNat = r := {limit}
  refine ⟨?_,by decide⟩
  change (x0 {left} a{u}.toNat ||| x0 {right} a{v}.toNat) =
      BitVec.extractLsb' {start} {width} ((x0 ++ x0) {left} ({target} % {width}#{width}).toNat)
  rw [p,q,b,pair{direction} x0 hr,funnel{direction} x0 hr]"""


HINTS = {
    "039f7a8d": turn(32, "Left"),
    "092dcc1e": turn(32, "Right"),
    "c3a40945": turn(64, "Left"),
    "a4992826": turn(64, "Right"),
    "7e6e53d6": """  rintro ⟨_,_,u⟩
  have both : ∀ z t : BitVec 1, z &&& t = 1#1 → z = 1#1 := by decide
  have good : a1 = 1#1 := both a1 a13 (one _ u)
  have ult : a0.ult 32#32 = true := by
    dsimp only [a1] at good
    cases e : a0.ult 32#32
    · rw [e] at good
      contradiction
    · rfl
  have hr : a0.toNat < 32 := MBA.ShiftBounds.count ult
  have m : a0.toNat%32 = a0.toNat := Nat.mod_eq_of_lt hr
  have p : a2.toNat = a0.toNat := chosen (c := a0) (t := 32#32) rfl hr
  have q : a11.toNat = back 32 a0.toNat := by
    have le : back 32 (a0.toNat%32) < 32 := Nat.mod_lt _ (by decide)
    have e := chosen (t := 32#32) (back32 a0 (Or.inl rfl)) le
    rw [m] at e
    exact e
  have b : (b0 % 32#32).toNat = a0.toNat := m
  refine ⟨?_,by decide⟩
  change (x0 >>> a2.toNat ||| x0 <<< a11.toNat) =
      BitVec.extractLsb' 0 32 ((x0 ++ x0) >>> (b0 % 32#32).toNat)
  rw [p,q,b,pairRight x0 hr,funnelRight x0 hr]""",
    "037609c8": """  rintro ⟨p,q,u⟩
  refine ⟨BitVec.or_comm a3 a11,p,q,?_⟩
  have same : b14 = a14 := BitVec.and_comm b12 b1
  dsimp only [b15]
  rw [same]
  exact u""",
    "0e13330b": """  rintro ⟨p,q,u⟩
  have h : b7 = a3 := dropGuard a1
  have j : b14 = a10 := by
    dsimp only [b14,b13]
    rw [h]
    exact reuseGuard a0 a3
  refine ⟨rfl,p,q,?_⟩
  dsimp only [b15]
  rw [j]
  exact u""",
    "0f076b38": """  rintro ⟨p,h⟩
  have ht : a3.toNat < 64 := MBA.ShiftBounds.count p
  have ok : b7 = 1#1 := predicate (shiftOne ht)
  have k : b8 = a2 := dropGuard a0
  refine ⟨?_,p,p,?_⟩
  · dsimp only [b11,b10]
    rw [BitVec.and_comm]
    exact congrArg BitVec.ofBool (bitTest x0 a3.toNat ht).symm
  · dsimp only [b12,b9]
    rw [ok,k,andRight]
    exact h""",
    "4f5a4a00": """  rintro ⟨p,q,u⟩
  have h : a16 = 1#1 := (by decide : ∀ t : BitVec 1, t ||| (t ^^^ 1#1) = 1#1) a0
  refine ⟨rfl,p,q,?_⟩
  dsimp only [a20,a19] at u
  rw [h,andLeft] at u
  exact u""",
    "bef207df": """  rintro ⟨p,h⟩
  have e : a5 = b1 := by
    change (3#32 - x1) * 8#32 = 24#32 - (x1 <<< 3)
    rw [BitVec.mul_comm,BitVec.mul_sub,BitVec.shiftLeft_eq_mul_twoPow,BitVec.mul_comm 8#32 x1]
    rfl
  have ok : a12 = 1#1 := (by decide : ∀ u v : BitVec 1, u &&& v = 1#1 → v = 1#1)
    a11 a12 (one _ h)
  have guard : b2 = a12 := congrArg (fun x : BitVec 32 => BitVec.ofBool (x.ult 32#32)) e.symm
  have sel : b3 = a13 := by
    dsimp only [b3,a13]
    rw [← e,guard]
  refine ⟨?_,?_,validFlag b2 (guard.trans ok)⟩
  · dsimp only [b5,b4]
    rw [sel]
  · rw [sel]; exact p""",
}
