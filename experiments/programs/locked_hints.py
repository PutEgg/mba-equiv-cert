"""Ordinary Lean proofs for the locked compiler comparisons and the widening follow-up.

Only proof instructions ship. Let names refer to the original, regenerated
statements. These proofs were constructed after the recorded experiment.
"""


def product(k):
    return f"""  rintro ⟨p,h⟩
  have same : a1 = b0 := by
    change a0 <<< {k} = b0
    dsimp only [a0]
    rw [BitVec.shiftLeft_eq_mul_twoPow,BitVec.mul_assoc]
    rfl
  have guard : b7 = a4 := dropGuard a2
  refine ⟨?_,p,?_⟩
  · dsimp only [a6]; rw [same]
  · dsimp only [b8]; rw [guard]; exact h"""


def guard(bound):
    relation = "rfl" if bound == 0 else """by
    dsimp only [a0,b0]
    apply congrArg BitVec.ofBool
    rw [BitVec.ult,BitVec.ule]
    simp only [BitVec.toNat_ofNat]
    simp only [show ("""+str(bound-1)+""":Nat)%2^32 = """+str(bound-1)+""" by decide,
      show ("""+str(bound)+""":Nat)%2^32 = """+str(bound)+""" by decide]
    exact decide_eq_decide.mpr (by omega)"""
    return f"""  rintro ⟨p,h⟩
  have pred : b0 = a0 := {relation}
  have top : a5 = 1#1 := (by decide : ∀ t : BitVec 1, t ||| (t ^^^ 1#1) = 1#1) a0
  refine ⟨?_,p,?_⟩
  · {"rfl" if bound == 0 else "dsimp only [b4]; rw [pred]"}
  · dsimp only [a9,a8] at h
    rw [top,andLeft] at h
    dsimp only [b6,b5]; rw [pred]; exact h"""


HINTS = {
    "1ae82fcc": product(16),
    "7378ed57": product(24),
    "bb94fa96": product(8),
    "6a3b18fc": """  rintro ⟨p,h⟩
  refine ⟨?_,p,h⟩
  dsimp only [b7,b4,b3,b2]
  rw [BitVec.mul_comm]""",
    "0dda8feb": """  intro _
  exact ⟨rfl,rfl⟩""",
    "846eb7eb": """  rintro ⟨p,h⟩
  have guard : b5 = a1 := dropGuard x1
  refine ⟨rfl,p,?_⟩
  dsimp only [b6]; rw [guard]; exact h""",
    "b3ed8b4e": """  rintro ⟨p,h⟩
  have guard : b5 = a1 := dropGuard x0
  refine ⟨rfl,p,?_⟩
  dsimp only [b8]; rw [guard]; exact h""",
    "1a4b3579": """  rintro ⟨p,q,h⟩
  have eq : b9 = a9 := BitVec.or_comm b8 b3
  have guard : b10 = a10 := BitVec.and_comm b6 b1
  refine ⟨?_,p,q,?_⟩
  · dsimp only [b11]; rw [eq]
  · dsimp only [b12]; rw [guard]; exact h""",
    "6654148b": """  rintro ⟨p,q,h⟩
  have cut : b7 = a5 := by
    dsimp only [a5,a4]; rw [BitVec.setWidth_and]; rfl
  have count : b8 = a6 := by dsimp only [b8]; rw [cut]
  have sel : b9 = a7 := by dsimp only [b9]; rw [count,cut]
  have first : b5 = a1 := dropGuard x0
  refine ⟨?_,p,?_,?_⟩
  · dsimp only [b12,b10]; rw [sel]
  · rw [sel]; exact q
  · dsimp only [b13,b11]; rw [first,count]; exact h""",
    "721acd4a": """  rintro ⟨p,q,h⟩
  have first : b5 = a1 := dropGuard x1
  have next : b13 = a7 := dropGuard a5
  refine ⟨BitVec.or_comm a3 a9,p,q,?_⟩
  dsimp only [b16,b15]
  rw [first,next,BitVec.and_comm]
  exact h""",
    "2b61719e": """  rintro ⟨p,q,h⟩
  have first : b5 = a1 := dropGuard x0
  have next : b13 = a7 := dropGuard a5
  have eq : b14 = a10 := BitVec.or_comm b12 b4
  refine ⟨?_,p,q,?_⟩
  · dsimp only [b17,b16]; rw [eq]; exact swapByte a10
  · dsimp only [b18,b15]; rw [first,next,BitVec.and_comm]; exact h""",
    "be2daa30": """  rintro ⟨p,q,h⟩
  have first : b5 = a1 := dropGuard x0
  have next : b17 = a13 := reuseGuard a4 a8
  have eq : b18 = a14 := BitVec.or_comm b16 b4
  refine ⟨?_,p,q,?_⟩
  · dsimp only [b21,b20]; rw [eq]; exact funnelByte a16
  · dsimp only [b22,b19]; rw [first,next,BitVec.and_comm]; exact h""",
    "49bd4be0": guard(8),
    "a16242ac": guard(32),
    "860a1083": guard(0),
    "5ba4ca66": """  rintro ⟨p,q,r,h⟩
  have eq : b10 = a8 := by dsimp only [b10,b9,b8,a8,a7,a6]; rw [BitVec.sub_sub]
  have sel : b14 = a11 := by simp only [b14,b13,b11,eq]; rfl
  have gp : b7 = a3 := dropGuard x1
  have gq : b16 = a10 := by
    have e : b16 = b13 := dropGuard b10
    rw [e]; dsimp only [b13,b11]; rw [eq]
  have gr : b24 = a18 := by
    have e : b24 = b16 &&& b20 := reuseGuard b17 b16
    rw [e,gq]
  refine ⟨?_,p,?_,r,?_⟩
  · dsimp only [b26,b22,b15]; rw [sel]
  · rw [sel]; exact q
  · dsimp only [b29,b28,b27]; rw [gr,gp]; exact h""",
    "fae1ac10": """  rintro ⟨p,q,r,h⟩
  have eq : b17 = a13 := by dsimp only [b17,b16,b15,a13,a12,a11]; rw [BitVec.sub_sub]
  have sel : b21 = a16 := by simp only [b21,b20,b18,eq]; rfl
  have gp : b7 = a3 := dropGuard x1
  have gq : b14 = a8 := dropGuard a6
  have gr : b24 = a18 := by
    have e : b24 = b14 &&& b20 := reuseGuard b17 b14
    rw [e,gq]; dsimp only [b20,b18]; rw [eq]
  refine ⟨?_,p,q,?_,?_⟩
  · dsimp only [b26,b22]; rw [sel]
  · rw [sel]; exact r
  · dsimp only [b29,b28,b27]; rw [gr,gp]; exact h""",
    "4aaf5b58": """  rintro ⟨p,q,r,h⟩
  have eq : b4 = a8 := by dsimp only [b4,b3,b2,a8,a7,a6]; rw [BitVec.sub_sub]
  have sel : b8 = a11 := by simp only [b8,b7,b5,eq]; rfl
  have gq : b10 = a10 := by
    have e : b10 = b7 := dropGuard b4
    rw [e]; dsimp only [b7,b5]; rw [eq]
  have gr : b22 = b15 &&& b18 := reuseGuard b13 b15
  have flip : b1 = 1#1 ↔ ¬ a0 = 1#1 :=
    (by decide : ∀ t : BitVec 1, (t ^^^ 1#1) = 1#1 ↔ ¬ t = 1#1) a0
  have val : b9 = a12 := by dsimp only [b9]; rw [sel]
  refine ⟨?_,?_,?_,?_⟩
  · dsimp only [b20,b19,b18,b16,b14,b13,a20]
    simp only [val,flip]; by_cases t : a0 = 1#1
    · simp only [t,not_true_eq_false,if_false,if_true]; rfl
    · simp only [t,not_false_eq_true,if_false,if_true]; rfl
  · rw [sel]; exact q
  · dsimp only [b19,b18,b16,b13]
    simp only [flip]; by_cases t : a0 = 1#1
    · simp only [t,not_true_eq_false,if_false]; exact p
    · simp only [t,not_false_eq_true,if_true]; exact r
  · have gl : b22 = a21 := by
      rw [gr]
      dsimp only [b15,b18,b16,b13,a21]
      simp only [flip,gq]; by_cases t : a0 = 1#1
      · simp only [t,not_true_eq_false,if_false,if_true,andLeft]; rfl
      · simp only [t,not_false_eq_true,if_false,if_true]; rfl
    dsimp only [b24,b23]; rw [gl]; exact h""",
    "88552f91": """  rintro ⟨p,_,_,_,_,_,q,_,_,_,_,_,h⟩
  have both : ∀ u v : BitVec 1, u &&& v = 1#1 → u = 1#1 ∧ v = 1#1 := by decide
  obtain ⟨p40,p5⟩ := both a40 a5 (one a45 h)
  have p38 := (both a30 a38 p40).2
  have p36 := (both a5 a36 p38).2
  have p22 := (both a35 a22 p36).2
  have small : a4.ult 64#64 = true := by
    dsimp only [a5] at p5
    cases t : a4.ult 64#64
    · rw [t] at p5; contradiction
    · rfl
  have eq : b0 = a0 := twice x2
  have test : b2 = 1#1 := predicate (recover x2 small)
  have hi : b21 = a22 := by dsimp only [b21,b20]; rw [eq]
  have lo : b4 = a5 := rfl
  have sel : b22 = a23 := by simp only [b22,b21,b20,eq]; rfl
  have valid : b44 = 1#1 := by
    dsimp only [b44,b39,b37,b35,b34,b29,b27,b25,b24]
    rw [hi,lo,test,p5,p22]
    rfl
  have u : b7 = a8 := BitVec.and_comm b6 x1
  have v : b9 = a10 := BitVec.and_comm b8 x1
  have left : b12 = a13 := by
    change ((b7 ||| x0) <<< a6.toNat) &&& x1 = a13
    rw [u,BitVec.shiftLeft_or_distrib,BitVec.and_or_distrib_right,
      BitVec.or_comm,BitVec.and_comm _ x1,BitVec.and_comm _ x1]
    rfl
  have right : b15 = a16 := by
    change ((b9 ||| x0) >>> a6.toNat) &&& x1 = a16
    rw [v,BitVec.ushiftRight_or_distrib,BitVec.and_or_distrib_right,
      BitVec.or_comm,BitVec.and_comm _ x1,BitVec.and_comm _ x1]
    rfl
  have maskL : b17 = a18 := BitVec.and_comm b16 x1
  have maskR : b19 = a20 := BitVec.and_comm b18 x1
  have l1 : b28 = a29 := by
    dsimp only [b28,b26,b23]
    rw [left,sel,maskL,BitVec.or_comm,BitVec.and_comm]
  have r1 : b32 = a33 := by
    dsimp only [b32,b31,b30]
    rw [right,sel,maskR,BitVec.or_comm,BitVec.and_comm]
  have l2 : b38 = a39 := by
    dsimp only [b38,b36,b33]
    rw [l1,sel,maskL,BitVec.or_comm,BitVec.and_comm]
  have r2 : b42 = a43 := by
    dsimp only [b42,b41,b40]
    rw [r1,sel,maskR,BitVec.or_comm,BitVec.and_comm]
  have two : b22.ult 64#64 = true := by rw [sel]; exact q
  refine ⟨?_,p,p,p,p,p,p,two,two,two,two,p,p,validFlag b44 valid⟩
  dsimp only [b46,b43,b45]; rw [l2,r2]""",
}
