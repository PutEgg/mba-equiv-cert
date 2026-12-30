"""Ordinary proofs of the universal signedness controls.

The names sN and tN refer to the original let-bound values. No
assumptions beyond those of the original theorems are introduced.
"""


def positive(site, arg, count, folded, fact="by decide"):
    return f"""  intro h
  have eq : t{site} = s{site} := MBA.ShiftBounds.positive {arg} s{count}.toNat ({fact})
  refine ⟨h,?_⟩
  dsimp only [{folded}]; rw [eq]"""


def masked(d):
    w = {8:32,10:64}[d]
    return f"""  intro h
  have small : s22.toNat + {d} ≤ {w} := by
    dsimp only [s22,s20]
    split <;> try split
    all_goals decide
  have low : s32 = t32 := maskedLow (k := s22.toNat) (d := {d}) x0 s29 small
  refine ⟨h,?_⟩
  dsimp only [s40,s38,s36,s33]
  rw [low]"""


BYTE = "zeroPad x0 (show 8 < 32 by decide)"
HINTS = {
    "0f05b8e2": positive(8,"s0",7,"t12,t10",BYTE),
    "2e309824": positive(5,"s1",4,"t6",BYTE),
    "7351a6a7": positive(8,"s0",7,"t11,t9",BYTE),
    "b712a058": positive(8,"s0",7,"t11,t9",BYTE),
    "72d9c66a": positive(12,"52428#64",11,"t17,t16,t14"),
    "cf1a6370": positive(9,"52428#64",8,"t14,t13,t12,t10"),
    "8eaf7b6c": positive(4,"1513049092259536159#64",3,"t7,t6"),
    "f1c419a1": """  intro h
  exact ⟨h,(MBA.ShiftBounds.positive 268435456#64 s18.toNat (by decide)).symm⟩""",
    "663d12b9": """  intro h
  exact ⟨h,keepLSB x0 (MBA.ShiftBounds.count h.1)⟩""",
    "a689aac4": """  intro h
  exact ⟨h,keepLSB s0 (MBA.ShiftBounds.count h.1)⟩""",
    "d2a83d21": masked(8),
    "e92a9999": masked(10),
    "16e04574": """  intro h
  have join : ∀ u v x y : BitVec 1,
      (u &&& (x ^^^ 1#1)) ||| (v ||| (u &&& x)) =
      (u &&& (y ^^^ 1#1)) ||| (v ||| (u &&& y)) := by decide
  have eq : t17 = s17 := join s12 s15 t10 s10
  refine ⟨⟨h.1,?_⟩,rfl⟩
  dsimp only [t18]; rw [eq]; exact h.2""",
}
