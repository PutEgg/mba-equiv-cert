"""Supplementary Lean proofs for L, keyed by unique prefixes of the frozen ids.

All hints below are tactics applied after the theorem has been emitted.
Repeated cases share a proof with shifted indices for later let bindings.
"""
import re

AUTO = set("1e42672d 7fce64d8 880be60c 9e1abaf1 ab2c7ed8".split())
SWAP = set("050d01f5 0cf14284 1117f390 2d6c0c03 37b8a102 65b7a999 c8a53508 e0bc00a0".split())


def shift(body, start):
    def replace(m):
        i = int(m[2])
        return m[1]+str(i+2) if i>=start else m[0]
    return re.sub(r"\b([ab])(\d+)\b",replace,body)


MERGE = """  have same : b0 = a0 := rfl
  have eq : a29 = b25 ∧ a31 = b27 := by
    simp only [a29,a31,a30,a28,a27,a25,a26,a24,a23,a22,a9,a8,a7,a5,a4,a3,a1,
               b27,b26,b25,b24,b23,b22,b21,b11,b10,b5,b4,b3,b1,same]
    rcases signs with ⟨d,e⟩|⟨d,e⟩
    · rcases z a2 with v|v <;> rcases z a6 with t|t <;> rcases z b6 with u|u <;>
        simp only [d,e,v,t,u] <;> exact ⟨rfl,rfl⟩
    · rcases z a2 with v|v <;> rcases z a6 with t|t <;> rcases z b2 with u|u <;>
        simp only [d,e,v,t,u] <;> exact ⟨rfl,rfl⟩
  refine ⟨eq.1,j,i,?_⟩
  dsimp only [b28]
  rw [← eq.2]
  exact h"""

HINTS = {
"0d7276a5": """  rintro ⟨i,h⟩
  have split : ∀ a b : BitVec 1, a &&& b = 1#1 → a = 1#1 ∧ b = 1#1 := by decide
  obtain ⟨path,ok⟩ := split a10 a12 (one _ h)
  have on : a1 = 1#1 := (by decide : ∀ a b : BitVec 1,
      (a &&& b) ||| (a &&& (b ^^^ 1#1)) = 1#1 → a = 1#1) a1 a2 path
  have cmp : b0 = a2 := (by decide : ∀ x : BitVec 8, BitVec.ofBool (x == 0#8) =
      BitVec.ofBool (x.zeroExtend 32 == 0#32)) x1
  have yes : a4 = b0 := by dsimp only [a4]; rw [on,andLeft,cmp]
  refine ⟨?_,i,validFlag b11 ?_⟩
  · dsimp only [a11]; rw [yes]
  · have yes8 : b8 = 1#1 :=
      (by decide : ∀ x : BitVec 1, (x ||| (x ^^^ 1#1)) = 1#1) b0
    dsimp only [b11]
    rw [yes8,andLeft]
    dsimp only [a12] at ok
    rw [yes] at ok
    exact ok""",
"0e945776": """  rintro ⟨i,j,h⟩
  have z : a0 = 0#1 ∨ a0 = 1#1 := (by decide : ∀ x : BitVec 1, x = 0#1 ∨ x = 1#1) a0
  change a19 = (if a0 = 1#1 then x0 else a16) ∧ _ ∧ _ ∧
    BitVec.ult ((if a0 = 1#1 then 1#1 else a17) ^^^ 1#1) 1#1 = true
  refine ⟨?_,i,j,?_⟩
  · dsimp only [a19,a1]
    rcases z with l|l <;> simp only [l] <;> rfl
  · dsimp only [a22,a21,a18,a20,a1] at h
    have taut : ∀ x : BitVec 1, ((x ^^^ 1#1) ||| x) = 1#1 := by decide
    rw [taut,andLeft] at h
    have e : (if a0 ^^^ 1#1 = 1#1 then a17 else 1#1) =
        (if a0 = 1#1 then 1#1 else a17) := by
      rcases z with l|l <;> simp only [l] <;> rfl
    simp only [e] at h
    exact h""",
"15605cd5": """  rintro ⟨i,h⟩
  have product : a1 = b0 := by
    change (x0 <<< 24) * _ = x0 * _
    rw [BitVec.shiftLeft_eq_mul_twoPow, BitVec.mul_assoc]
    rfl
  have c : a7 = b1 := by
    apply BitVec.eq_of_toNat_eq
    simp only [a7,a2,b1,BitVec.toNat_sub,BitVec.toNat_ofNat]
    omega
  have f : a13 = b2 := congrArg (BitVec.zeroExtend 64) c
  have g : a14 = 1#1 := (by decide : ∀ x y : BitVec 1, x &&& y = 1#1 →
      y = 1#1) a12 a14 (one _ h)
  have e : a15 = b5 := by simp only [a15,a14,b5,b4,f]
  refine ⟨?_,?_,?_⟩
  · simp only [a18,b8,a16,b6,product,e]
  · rw [← e]; exact i
  · have z : b7 = b4 := dropGuard b1
    dsimp only [b9]
    rw [z]
    dsimp only [b4]
    rw [← f]
    exact validFlag a14 g""",
"1663a297": """  rintro ⟨i,j,m,n,h⟩
  have z : ∀ x : BitVec 1, x = 0#1 ∨ x = 1#1 := by decide
  refine ⟨?_,i,j,m,n,?_⟩
  · change (if a5 = 1#1 then x0 else if a9 = 1#1 then a24 else a38) =
      (if a9 = 1#1 then a24 else if a10 = 1#1 then a38 else x0)
    dsimp only [a9,a10,a8,a6]
    rcases z a5 with u|u <;> rcases z a7 with v|v <;> simp only [u,v] <;> rfl
  · have eq : a45 = b45 := by
      change (if a5 = 1#1 then 1#1 else if a9 = 1#1 then a25 else a39) =
        (if a9 = 1#1 then a25 else if a10 = 1#1 then a39 else 1#1)
      dsimp only [a9,a10,a8,a6]
      rcases z a5 with u|u <;> rcases z a7 with v|v <;> simp only [u,v] <;> rfl
    dsimp only [a47,a46] at h
    rw [eq] at h
    exact h""",
"1d88c95c": """  rintro ⟨i,j,h⟩
  have z : ∀ x : BitVec 1, x = 0#1 ∨ x = 1#1 := by decide
  have signs : (a0 = 1#1 ∧ b2 = a2) ∨ (a0 = 0#1 ∧ b6 = a6) := by
    have n := x1.isLt
    have rep := BitVec.toInt_eq_toNat_cond x1
    by_cases neg : x1.toInt < 0
    · left
      constructor
      · dsimp only [a0]
        rw [BitVec.slt,BitVec.toInt_zero,decide_eq_true neg]
        rfl
      · dsimp only [b2,a2]
        apply congrArg BitVec.ofBool
        apply Bool.eq_iff_iff.mpr
        have d : (18446744073709551552#64).toInt = -64 := by decide
        have e : (18446744073709551553#64).toNat = 18446744073709551553 := by decide
        simp only [BitVec.ult_iff_toNat_lt,BitVec.sle,decide_eq_true_eq,d,e]
        split at rep <;> omega
    · right
      constructor
      · dsimp only [a0]
        rw [BitVec.slt,BitVec.toInt_zero,decide_eq_false neg]
        rfl
      · dsimp only [b6,a6]
        apply congrArg BitVec.ofBool
        apply Bool.eq_iff_iff.mpr
        have d : (64#64).toInt = 64 := by decide
        have e : (63#64).toNat = 63 := by decide
        simp only [BitVec.ult_iff_toNat_lt,BitVec.sle,decide_eq_true_eq,d,e]
        split at rep <;> omega
"""+MERGE,
"f1792a6b": """  rintro ⟨i,j,h⟩
  have z : ∀ x : BitVec 1, x = 0#1 ∨ x = 1#1 := by decide
  have signs : (a0 = 1#1 ∧ b2 = a2) ∨ (a0 = 0#1 ∧ b6 = a6) :=
    (z a0).elim (fun u => .inr ⟨u,rfl⟩) (fun u => .inl ⟨u,rfl⟩)
"""+MERGE,
"254589e7": """  rintro ⟨i,j,h⟩
  have taut : ∀ x : BitVec 1, (x ||| (x ^^^ 1#1)) = 1#1 := by decide
  have ok : a7 = 1#1 := taut a1
  have u : a11 = a9 := by dsimp only [a11]; rw [ok,andLeft]
  have v : a12 = a10 := by dsimp only [a12]; rw [ok,andLeft]
  have last : a31 = 1#1 := by dsimp only [a31]; rw [u,v]; exact taut a9
  refine ⟨?_,i,j,?_⟩
  · dsimp only [a32]
    rw [u]
  · dsimp only [a35,a34,a33] at h
    rw [last,andLeft,u] at h
    exact h""",
"291114c7": """  rintro ⟨i,h⟩
  have agree : ∀ x : BitVec 8,
      BitVec.ofBool ((x.zeroExtend 32).slt 32#32) = BitVec.ofBool (x.ult 32#8) ∧
      BitVec.ofBool ((0#8).sle x) &&& BitVec.ofBool ((x.zeroExtend 32).ult 32#32) =
        BitVec.ofBool ((x.zeroExtend 32).ult 32#32) := by decide
  have c : a3 = b2 := (agree x1).1
  have d : b11 = a7 := (agree x1).2
  have e : b1 = a0 := by
    dsimp only [a0,b1,b0]
    rw [beqSwap]
    cases x1 == 0#8 <;> rfl
  have f : b0 = a1 := by
    dsimp only [a1]
    rw [← e]
    exact (invertTwice b0).symm
  have l : a5 = b4 := by dsimp only [a5]; rw [c,← e]
  have r : a6 = b5 := by dsimp only [a6,a4]; rw [c,← e]
  refine ⟨?_,i,?_⟩
  · dsimp only [a13,a12]; rw [l,r]
  · dsimp only [a16,a15,a14,a11,a10] at h
    rw [l,r,← f,← d] at h
    exact h""",
"2d413d09": """  rintro ⟨i,j,h⟩
  have e : b1 = a0 := by
    dsimp only [a0,b1,b0]
    rw [beqSwap]
    cases x1 == 0#32 <;> rfl
  have d : b0 = a1 := by
    dsimp only [a1]
    rw [← e]
    exact (invertTwice b0).symm
  refine ⟨?_,i,j,?_⟩
  · dsimp only [b19]
    rw [e]
  · dsimp only [b22,b21,b18,b20]
    rw [e,d]
    exact h""",
"4583900c": """  rintro ⟨i,h⟩
  have mul : a0 = b0 := by
    change 8#32 * x1 = (x1 <<< 3)
    rw [BitVec.shiftLeft_eq_mul_twoPow,BitVec.mul_comm]
    rfl
  have g : a1 = b3 := congrArg (BitVec.zeroExtend 64) mul
  have cnt : a7 = b7 := by simp only [a7,a6,b7,b6,g]
  have both : ∀ x y : BitVec 1, x &&& y = 1#1 → x = 1#1 ∧ y = 1#1 := by decide
  obtain ⟨m,n⟩ := both a5 a6 (one _ h)
  have eq : a1 = a4 := by
    dsimp only [a5] at m
    cases t : a1 == a4
    · rw [t] at m; contradiction
    · exact eq_of_beq t
  have bound : a1.ult 64#64 = true := by
    dsimp only [a6] at n
    cases t : a1.ult 64#64
    · rw [t] at n; contradiction
    · rfl
  have val : a1.toNat = b0.toNat := by
    rw [g]
    exact BitVec.toNat_setWidth_of_le (by decide)
  have exactMul : b0.toNat = 8*x1.toNat := by
    have s := congrArg BitVec.toNat eq
    have p : a2.toNat = 8 := rfl
    have q : a3.toNat = x1.toNat := BitVec.toNat_setWidth_of_le (by decide)
    dsimp only [a4] at s
    rw [BitVec.toNat_mul,p,q,val] at s
    have := x1.isLt
    omega
  have rev : b1 = x1 := by
    apply BitVec.eq_of_toNat_eq
    change (b0 >>> 3).toNat = _
    rw [BitVec.toNat_ushiftRight,exactMul,Nat.shiftRight_eq_div_pow]
    omega
  have pos : b4 = 1#1 := by
    dsimp only [b4]
    have t : b3.ult 64#64 = true := g ▸ bound
    rw [smallSign b0 t]
    rfl
  have ok : b2 = 1#1 := predicate rev
  have lim : b6 = 1#1 := by dsimp only [b6]; rw [← g]; exact n
  refine ⟨?_,?_,validFlag b9 ?_⟩
  · simp only [a10,a8,b10,b8,cnt]
  · rw [← cnt]; exact i
  · dsimp only [b9,b5]; rw [ok,pos,lim,andLeft,andLeft]""",
"467241f9": """  rintro ⟨_,_,u⟩
  refine ⟨?_,by decide⟩
  by_cases z : x1 = 0#32
  · have f : a0 = 1#1 := predicate z
    dsimp only [a17,b0]
    rw [if_pos f,z]
    change x0 = BitVec.extractLsb' 0 32 ((x0 ++ x0) >>> 0)
    rw [funnelRight x0 (by decide)]
    simp [BitVec.rotateRight_def]
  have f : a0 ≠ 1#1 := by
    dsimp only [a0]
    cases v : x1 == 0#32
    · decide
    · exact (z (eq_of_beq v)).elim
  have ok := one a18 u
  dsimp only [a18] at ok
  rw [if_neg f] at ok
  have g : a1 = 1#1 := (by decide : ∀ x y : BitVec 1,
      x &&& y = 1#1 → x = 1#1) a1 a14 ok
  have h : x1.ult 32#32 = true := by
    dsimp only [a1] at g
    cases e : x1.ult 32#32
    · rw [e] at g; contradiction
    · rfl
  have hr : x1.toNat < 32 := MBA.ShiftBounds.count h
  have pos : 0 < x1.toNat := Nat.pos_of_ne_zero (fun n => z (BitVec.eq_of_toNat_eq n))
  have p : a2.toNat = x1.toNat := chosen (c:=x1) (t:=32#32) rfl hr
  have q : a12.toNat = back 32 x1.toNat := by
    have e : a4.toNat = back 32 x1.toNat := by
      simp only [a4,BitVec.toNat_sub,BitVec.toNat_ofNat,back]
      omega
    exact chosen (t:=32#32) e (show (32-x1.toNat)%32 < 32 from Nat.mod_lt _ (by decide))
  have b : (x1 % 32#32).toNat = x1.toNat := Nat.mod_eq_of_lt hr
  dsimp only [a17]
  rw [if_neg f]
  change (x0 >>> a2.toNat ||| x0 <<< a12.toNat) =
      BitVec.extractLsb' 0 32 ((x0 ++ x0) >>> (x1 % 32#32).toNat)
  rw [p,q,b,pairRight x0 hr,funnelRight x0 hr]""",
"6100f80e": """  rintro ⟨u,v⟩
  refine ⟨rfl,u,?_⟩
  have e : b7 = a3 := dropGuard x3
  dsimp only [b9]
  rw [e]
  exact v""",
"66824fac": """  rintro ⟨u,v⟩
  refine ⟨?_,u,?_⟩
  · let z := View.var a3
    exact View.equal ((z.land (View.num 64 1)).resize 32)
      ((z.resize 32).land (View.num 32 1)) (by rfl)
  · have e : b5 = a1 := dropGuard x1
    dsimp only [b8]
    rw [e]
    exact v""",
"67bf5bbd": """  rintro ⟨i,j,k,l,h⟩
  have cnt : a15 = b15 := by
    dsimp only [a15,a0,b15]
    rw [BitVec.zero_sub,BitVec.sub_neg,BitVec.add_comm]
  have guard : a21 = b20 := congrArg (fun x => BitVec.ofBool (x.ult 32#32)) cnt
  have shift : a22 = b21 := by simp only [a22,b21,guard,cnt]
  have both : ∀ x y : BitVec 1, x &&& y = 1#1 → x = 1#1 ∧ y = 1#1 := by decide
  have pass : a9 = 1#1 → a26 = 1#1 → b25 = 1#1 := by
    intro branch ok
    have sign := (both a6 a7 branch).2
    have neg : x1.msb = true := by
      dsimp only [a7] at sign
      rw [BitVec.msb_eq_toInt]
      cases u : decide (x1.toInt < 0)
      · rw [BitVec.slt,BitVec.toInt_zero,u] at sign
        contradiction
      · rfl
    have safe : b19 = 1#1 := by
      apply msbFree
      dsimp only [b18,b16,b17]
      rw [BitVec.msb_and,BitVec.msb_xor,BitVec.msb_xor,neg]
      cases b15.msb <;> decide
    obtain ⟨m,n⟩ := both a14 a24 ok
    have t : b20 = 1#1 := guard ▸ (both a20 a21 n).2
    have d : b14 = 1#1 := m
    dsimp only [b25,b23]
    rw [d,safe,t,andLeft,andLeft]
  refine ⟨?_,i,?_,k,l,validFlag b46 ?_⟩
  · have data : a25 = b24 := by simp only [a25,a23,b24,b22,shift] <;> rfl
    simp only [a45,a43,b44,b42,data] <;> rfl
  · rw [← shift]; exact j
  · obtain ⟨reach,ok⟩ := both a42 a46 (one _ h)
    have e : b41 = 1#1 := reach
    dsimp only [b46]
    rw [e,andLeft]
    change (if a5 = 1#1 then 1#1 else if a9 = 1#1 then b25 else a40) = _
    dsimp only [a46,a44] at ok
    split
    · rfl
    next hz =>
      rw [if_neg hz] at ok
      split
      next hu => rw [if_pos hu] at ok; exact pass hu ok
      next hu => rw [if_neg hu] at ok; exact ok""",
"7b94a89a": """  rintro ⟨i,j,h⟩
  have c : a11 = b7 := by
    apply BitVec.eq_of_toNat_eq
    change ((64#32-x1) &&& 63#32).toNat = ((0#32-x1) &&& 63#32).toNat
    have mask (y : BitVec 32) : (y &&& 63#32).toNat = y.toNat%64 :=
      Nat.and_two_pow_sub_one_eq_mod y.toNat 6
    rw [mask,mask,BitVec.toNat_sub,BitVec.toNat_sub,BitVec.toNat_ofNat,BitVec.toNat_zero]
    omega
  have e : a16 = b11 := by simp only [a16,a15,a12,b11,b10,b8,c]
  refine ⟨?_,i,?_,validFlag b15 ?_⟩
  · simp only [a19,a17,b14,b12,e] <;> rfl
  · rw [← e]; exact j
  · have split : ∀ x y : BitVec 1, x &&& y = 1#1 → x = 1#1 ∧ y = 1#1 := by decide
    obtain ⟨f,g⟩ := split a5 a18 (one _ h)
    obtain ⟨v,t⟩ := split a14 a15 g
    have good : b9 = 1#1 := by
      dsimp only [b9]
      rw [← c]
      exact (split a10 a13 v).2
    have good2 : b10 = 1#1 := by simp only [b10,b8,← c]; exact t
    dsimp only [b15,b13]
    rw [good,good2,andLeft,andRight]
    exact f""",
"8a21bcfa": """  rintro ⟨i,j,h⟩
  have l : b2 = a2 := by
    dsimp only [b2,a2]
    apply congrArg BitVec.ofBool
    apply Bool.eq_iff_iff.mpr
    have e : (18446744073709551553#64).toInt = -63 := by decide
    have d : (18446744073709551552#64).toInt = -64 := by decide
    simp only [BitVec.slt, BitVec.sle, decide_eq_true_eq,e,d]
    omega
  have m : b6 = a6 := by
    dsimp only [b6,a6]
    apply congrArg BitVec.ofBool
    apply Bool.eq_iff_iff.mpr
    have e : (63#64).toInt = 63 := by decide
    have d : (64#64).toInt = 64 := by decide
    simp only [BitVec.slt, BitVec.sle, decide_eq_true_eq,e,d]
    omega
  refine ⟨?_,i,j,?_⟩
  · dsimp only [b29,b27,b25,b8,b5,b4,b3]
    simp only [l,m] <;> rfl
  · dsimp only [b32,b31,b30,b28,b26,b24,b23,b22,b9,b8,b7,b5,b4,b3]
    simp only [l,m] <;> exact h""",
"990d1232": """  rintro ⟨i,j,h⟩
  let v := View.var x0
  have e : a3 = b2 :=
    View.equal ((v.lshr 3).shl 3) (v.land (View.num 8 248)) (by rfl)
  have p : a13 = b6 := by simp only [a13,a12,a9,b6,b5,b3,e]
  have q : a21 = b13 := by simp only [a21,a20,a17,a16,b13,b12,b10,b9,e]
  have split : ∀ a b : BitVec 1, a &&& b = 1#1 → a = 1#1 ∧ b = 1#1 := by decide
  have s : a24 = 1#1 := (split a24 a26 (one _ h)).1
  have g : a26 = 1#1 := (split a24 a26 (one _ h)).2
  refine ⟨?_,?_,?_,validFlag b19 ?_⟩
  · simp only [a25,a14,a22,b17,b7,b14,p,q] <;> rfl
  · rw [← p]; exact i
  · rw [← q]; exact j
  · have t : b16 = 1#1 := s
    dsimp only [b19]
    rw [t,andLeft]
    dsimp only [a26] at g
    by_cases on : a0 = 1#1
    · rw [if_pos on] at g
      have ok : b0 = 1#1 := on
      dsimp only [b18]
      rw [if_pos ok]
      obtain ⟨x,y⟩ := split a11 a12 g
      have z := (split a8 a10 x).2
      dsimp only [b8,b4,b5,b3]
      rw [← e]
      exact (show a10 &&& a12 = 1#1 by rw [z,y,andLeft])
    · rw [if_neg on] at g
      have ok : b0 ≠ 1#1 := on
      dsimp only [b18]
      rw [if_neg ok]
      obtain ⟨x,y⟩ := split a19 a20 g
      have z := (split a8 a18 x).2
      dsimp only [b15,b11,b12,b10,b9]
      rw [← e]
      exact (show a18 &&& a20 = 1#1 by rw [z,y,andLeft])""",
"99c62def": """  rintro ⟨_,_,_⟩
  have z : a2 = b0 := (by decide : ∀ x : BitVec 8,
    ((x.zeroExtend 32) &&& 31#32).setWidth 8 = x &&& 31#8) x1
  have branch : a3 = b2 := by
    dsimp only [a3,b2,b1]
    rw [z,beqSwap]
    cases b0 == 0#8 <;> rfl
  have ok : b5 = 1#1 := (by decide : ∀ x : BitVec 1, (x ^^^ 1#1) ||| x = 1#1) b1
  refine ⟨?_,validFlag b5 ok⟩
  dsimp only [a26,b6]
  rw [branch]
  split
  next active =>
    have trimmed : a5 = a1 := (by decide : ∀ x : BitVec 8,
        (((x.zeroExtend 32) &&& 31#32).setWidth 8).zeroExtend 32 =
          ((x.zeroExtend 32) &&& 31#32)) x1
    have same : a5.toNat = a0.toNat%32 := by rw [trimmed]; exact low32 a0
    have hr : a5.toNat < 32 := by rw [same]; omega
    have pos : 0 < a5.toNat := by
      have nz : a2 ≠ 0#8 := by
        intro y
        have e := branch.trans active
        dsimp only [a3] at e
        rw [y] at e
        contradiction
      have t : a5.toNat = a2.toNat := BitVec.toNat_setWidth_of_le (by decide)
      rw [t]
      exact Nat.pos_of_ne_zero (fun n => nz (BitVec.eq_of_toNat_eq n))
    have l : a8.toNat = a5.toNat := chosen (c:=a5) (t:=32#32) rfl hr
    have r : a20.toNat = back 32 a5.toNat := by
      have e : a11.toNat = back 32 a5.toNat := by
        simp only [a11,BitVec.toNat_sub,BitVec.toNat_ofNat,back]
        omega
      exact chosen (t:=32#32) e (show (32-a5.toNat)%32 < 32 from Nat.mod_lt _ (by decide))
    have b : (b3 % 32#32).toNat = a5.toNat := same.symm
    change (x0 >>> a8.toNat ||| x0 <<< a20.toNat) =
        BitVec.extractLsb' 0 32 ((x0 ++ x0) >>> (b3 % 32#32).toNat)
    rw [l,r,b,pairRight x0 hr,funnelRight x0 hr]
  next => rfl""",
"ba89525c": """  rintro ⟨u,v⟩
  have e : b13 = a13 := by
    change a0 ||| a5 ||| a4 = a0 ||| a4 ||| a5
    rw [BitVec.or_assoc,BitVec.or_comm a5,←BitVec.or_assoc]
  refine ⟨rfl,u,?_⟩
  dsimp only [b18,b17]
  rw [e]
  exact v""",
"ca3e6787": """  rintro ⟨u,v⟩
  exact ⟨(BitVec.shiftRight_add a6 56 1).symm,u,v⟩""",
"f37967d9": """  rintro ⟨_,_,u⟩
  have both : ∀ z t : BitVec 1, z &&& t = 1#1 → z = 1#1 := by decide
  have good : a0 = 1#1 := both a0 a12 (one _ u)
  have ult : x1.ult 32#32 = true := by
    dsimp only [a0] at good
    cases e : x1.ult 32#32
    · rw [e] at good
      contradiction
    · rfl
  have hr : x1.toNat < 32 := MBA.ShiftBounds.count ult
  have m : x1.toNat%32 = x1.toNat := Nat.mod_eq_of_lt hr
  have p : a1.toNat = x1.toNat := chosen (c := x1) (t := 32#32) rfl hr
  have q : a10.toNat = back 32 x1.toNat := by
    have le : back 32 (x1.toNat%32) < 32 := Nat.mod_lt _ (by decide)
    have e := chosen (t := 32#32) (back32 x1 (Or.inr rfl)) le
    rw [m] at e
    exact e
  have b : (x1 % 32#32).toNat = x1.toNat := m
  refine ⟨?_,by decide⟩
  change (x0 >>> a1.toNat ||| x0 <<< a10.toNat) =
      BitVec.extractLsb' 0 32 ((x0 ++ x0) >>> (x1 % 32#32).toNat)
  rw [p,q,b,pairRight x0 hr,funnelRight x0 hr]""",
"fad5b403": """  rintro ⟨i,h⟩
  have e : a2 = b1 := View.equal (((View.var x1).resize 32).resize 64)
      ((View.var x1).resize 64) (by rfl)
  have v : a5 = b4 := by
    simp only [a5,a4,b4,b3,e]
  have g : a4 = 1#1 := ((by decide : ∀ x y : BitVec 1, x &&& y = 1#1 →
      y = 1#1) a3 a4 (one _ h))
  have ok : b2 = 1#1 := by
    dsimp only [a4] at g
    rw [e] at g
    have b : b1.ult 64#64 = true := by
      cases u : b1.ult 64#64
      · rw [u] at g; contradiction
      · rfl
    have lim := MBA.ShiftBounds.cropLow (x:=x1) b (by decide)
    exact msbFree (U.nneg (p:=63) ⟨Nat.le_of_lt_succ lim⟩ (by decide))
  refine ⟨?_,v ▸ i,?_⟩
  · simp only [a10,a9,a8,a6,b9,b8,b7,b5,v,BitVec.mul_comm]
    <;> rfl
  · have t : b3 = 1#1 := by dsimp only [b3]; rw [← e]; exact g
    dsimp only [b10,b6]
    rw [ok,t]
    rfl""",
}

HINTS["2b6c0765"] = shift(HINTS["67bf5bbd"],38)
HINTS["668e2b16"] = shift(HINTS["1663a297"],38)


def hint(uid,names):
    if uid in AUTO:
        return "  bv_normalize"
    if uid in SWAP:
        extra="" if uid in {"65b7a999","c8a53508","e0bc00a0"} else "BitVec.or_comm, "
        return "  simp only [BitVec.and_comm, "+extra+"true_and, imp_self]"
    return "  intro "+" ".join(names)+"\n"+HINTS[uid]
