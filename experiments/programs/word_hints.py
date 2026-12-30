"""Tactics for unchecked proof search. Only kernel-checked terms are counted."""
WHOLE = {
    "5e07ae14": """  have mask (t : BitVec 32) : t &&& t.sshiftRight 31 =
      (if t.slt 0#32 then t else 0#32) := MBA.Word.signMask t
  dsimp only
  simp only [mask, BitVec.sub_sub, BitVec.add_comm]""",
    "6171b9f2": """  have comp (t : BitVec 32) : (t - 1#32) ^^^ 4294967295#32 = 0#32-t :=
    MBA.Word.complement t
  have pred (t : BitVec 32) : t - 1#32 = t + 4294967295#32 := BitVec.sub_eq_add_neg t _
  dsimp only
  rw [comp, pred, pred, BitVec.add_comm x1 4294967295#32, ← BitVec.add_assoc]
  exact MBA.Word.addChoice _ _ _""",
    "f341d9d0": """  have lem : ∀ i : Fin 256,
      let t := BitVec.ofNat 8 i.val
      let k := BitVec.zeroExtend 64 (64#32 - BitVec.zeroExtend 32 t)
      k = ((64#64 - BitVec.zeroExtend 64 t) &&& 4294967295#64) ∧
      BitVec.ssubOverflow 64#64 (BitVec.zeroExtend 64 t) = false := by decide +kernel
  have h := lem ⟨x1.toNat, x1.isLt⟩
  simp at h
  dsimp only
  rw [← h.1]
  exact fun hk => ⟨rfl, h.2, hk⟩"""
}

TRACE = {
    "7eb2176a": """  dsimp only
  intro _
  refine ⟨?_, rfl⟩
  rw [← BitVec.mul_add, show (1640531535#32 + 2654435761#32) = 0#32 from rfl,
    BitVec.mul_zero]""",
    "f341d9d0": """  have lem : ∀ i : Fin 256,
      let t := BitVec.ofNat 8 i.val
      let v := BitVec.zeroExtend 32 t
      let k := BitVec.zeroExtend 64 (64#32 - v)
      BitVec.ult k 64#64 = true →
      BitVec.setWidth 64 v = BitVec.setWidth 64 t ∧ BitVec.setWidth 64 v + k = 64#64 := by
    decide +kernel
  have h := lem ⟨x1.toNat, x1.isLt⟩
  simp only [BitVec.ofNat_toNat] at h
  dsimp only
  intro hk
  refine ⟨?_, ?_, (h hk).1, (h hk).2, rfl, rfl⟩
  · open MBA.Columns in
      exact View.equal (View.resize (View.land (View.var x0) (View.num 64 281474976710655)) 48)
        (View.resize (View.var x0) 48) (by rfl)
  · rw [← BitVec.mul_add, show (7046029254386353131#64 + 11400714819323198485#64) = 0#64 from rfl,
      BitVec.mul_zero]"""
}
