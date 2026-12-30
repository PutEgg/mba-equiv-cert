"""After scoring, prove the same acyclic implications with ordinary Lean terms."""
from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import csv
from pathlib import Path
import os
import subprocess

from .confirm_hints import HINTS as LATER
from .locked_hints import HINTS as LOCKED
from .post_e import index
from .whole_lean import full_statement, check
from .word_replay import verify
from .run import ROOT

HINTS = {
"b15c4049": """  rintro ⟨k0,k1,k2,k3,h⟩
  have both : ∀ u v : BitVec 1, u &&& v = 1#1 → u = 1#1 ∧ v = 1#1 := by decide
  obtain ⟨ph,qh⟩ := both a14 a29 (one _ h)
  obtain ⟨pa,pb⟩ := both a5 a11 ph
  obtain ⟨qa,qb⟩ := both a19 a26 qh
  let vx := (View.var x2).sext 32
  have fit : b2 = b0 := View.equal ((vx.shl 3).ashr 3) vx (by rfl)
  have ok3 : b3 = 1#1 := predicate fit
  have ok8 : b8 = 1#1 := signedAddGuard b1 56#32 (leftBound x2 fit) (U.num 32 56)
  have ok32 : b32 = 1#1 :=
    signedAddGuard b18 7#32 (extendBound x1) (show U 7#32 56 from ⟨by decide⟩)
  have lim : U b33 7 := U.land (U.top _) (U.num 32 7)
  have ok12 : b12 = 1#1 := msbFree (U.nneg (U.land (U.top b4) (U.num 32 56)) (by decide))
  have ok35 : b35 = 1#1 := msbFree (U.nneg lim (by decide))
  have ok20 : b20 = 1#1 := by
    have e : b20 &&& a11 = a11 := dropGuard b18
    rw [pb,andRight] at e
    exact e
  have ok22 : b22 = 1#1 := by
    have e : b22 &&& a19 = a19 := dropGuard b1
    rw [qa,andRight] at e
    exact e
  have e11 : b11 = a4 := congrArg (BitVec.zeroExtend 64) (octetShift a0)
  have e34 : b34 = a25 := congrArg (BitVec.zeroExtend 64) (octet a9)
  have e15 : b15 = a6 := pick _ _ e11
  have e50 : b50 = a27 := pick _ _ e34
  have ok14 : b14 = 1#1 := by
    dsimp only [b14]
    rw [e11]
    exact pa
  have ok49 : b49 = 1#1 := onSmall b33 lim (by decide)
  have ok37 : b37 = 1#1 := pb
  have ok24 : b24 = 1#1 := qa
  have tiny : b50.toNat < 8 := by
    dsimp only [b50]
    rw [ok49, if_pos rfl]
    exact Nat.lt_of_le_of_lt (U.crop lim 64).valid (by decide)
  have ok41 : b41 = 1#1 := predicate (shiftOne (MBA.ShiftBounds.count k1))
  have ok53 : b53 = 1#1 := predicate (shiftOne (Nat.lt_trans tiny (by decide)))
  have ok55 : b55 = 1#1 := predicate (shiftOneSigned (Nat.lt_trans tiny (by decide)))
  have overflow : b64 = 1#1 ∧ b68 = 1#1 :=
    carryOK (U.crop (U.top b47) 8) (U.crop (U.top b61) 8) (by decide)
  have ready : b71 = 1#1 := by
    dsimp only [b71,b70,b69,b60,b58,b57,b56,b46,b43,b42,b36,b27,b23,b17,b13,b9]
    rw [ok3,ok8,ok12,ok14,ok20,ok22,ok24,ok32,ok35,ok37,ok41,ok49,ok53,ok55,
        overflow.1,overflow.2]
    rfl
  have w16 : b16 = a7 := congrArg (fun z : BitVec 64 => x0 >>> z.toNat) e15
  have p : b47 = a32 := by
    dsimp only [b47,b45]
    rw [w16]
    exact congrArg BitVec.ofBool (maskLeft a7 a12.toNat (MBA.ShiftBounds.count k1))
  have r : b61 = a36 := by
    dsimp only [b61,b59,b51]
    rw [e50]
    rw [e50] at tiny
    exact congrArg BitVec.ofBool (maskRight a21 a27.toNat tiny)
  refine ⟨?_,?_,k2,k1,k1,?_,?_,?_,validFlag b71 ready⟩
  · dsimp only [a42,a40,a35,a39,a34,a33,a38,a37,b63,b48,b62]
    rw [p,r,invertTwice,invertTwice,BitVec.setWidth_add _ _ (by decide)]
    have resize (x : BitVec 1) : (x.zeroExtend 32).setWidth 8 = x.zeroExtend 8 :=
      View.equal (((View.var x).resize 32).resize 8) ((View.var x).resize 8) (by rfl)
    rw [resize,resize]
  · rw [e15]; exact k0
  · rw [e50]; exact k3
  · rw [e50]; exact k3
  · rw [e50]; exact k3""",
"0981e2d8": """  rintro ⟨h0,h1⟩
  let x := View.var x0
  let p := (x.resize 32).ashr 8
  let q := (x.resize 32).land (View.num 32 255)
  let lo := q.land (View.num 32 3)
  let hi := (p.land (View.num 32 3)).shl 2
  let t := x.land (View.num 16 3)
  let u := (x.lshr 6).land (View.num 16 12)
  let v := u.lor t
  let w := v.shl 2
  have cond : b4 = a5 :=
    View.equal ((((x.resize 32).lshr 2).land (View.num 32 63)).lor ((x.resize 32).lshr 10))
      ((q.ashr 2).lor (p.ashr 2)) (by rfl)
  have split : a15 = a12 ||| a14 :=
    BitVec.add_eq_or_of_and_eq_zero a12 a14 (View.equal (lo.land hi) (View.num 32 0) (by rfl))
  have idx : b19 = a19 := by
    dsimp only [a19,a18,a17,a16]
    rw [split]
    exact View.equal (w.resize 64)
      (((((lo.lor hi).resize 8).resize 32).shl 2).resize 64) (by rfl)
  have shift : b23 = a21 := by
    exact congrArg (fun y : BitVec 64 => if BitVec.ofBool (y.ult 64#64) = 1#1 then y else 0#64) idx
  have c0 : b11 = 1#1 := predicate (View.equal (u.land t) (View.num 16 0) (by rfl))
  have c1 : b14 = 1#1 := predicate (View.equal (w.lshr 2) v (by rfl))
  have c2 : b16 = 1#1 := predicate (View.equal (w.ashr 2) v (by rfl))
  have c3 : b20 = 1#1 := msbFree
    (U.nneg (U.shl (MBA.ShiftBounds.bor 4 (U.land (U.top b7) (U.num 16 12)) (U.land (U.top x0) (U.num 16 3)) (by decide) (by decide)) 2) (by decide))
  have ready : b25 = 1#1 := by
    dsimp only [b25,b21,b18,b17,b22]
    rw [c0,c1,c2,c3,idx,show BitVec.ofBool (a19.ult 64#64) = 1#1 from one a20 h1]
    rfl
  have key : b24 = a22 :=
    congrArg (fun c : BitVec 64 => 18277555020243244320#64 >>> c.toNat) shift
  have number : b27 = a24 := by
    dsimp only [b27,b26]
    rw [key]
    let s := View.var a22
    exact View.equal ((s.resize 8).land (View.num 8 15)) ((s.land (View.num 64 15)).resize 8) (by rfl)
  refine ⟨?_,shift.symm ▸ h0,?_⟩
  · have eq := View.equal (((View.var a24).resize 32).lor ((View.var a11).resize 32) |>.resize 8)
       ((View.var a24).lor (View.var a11)) (by rfl)
    change a28 = (a24 ||| a11) at eq
    rw [eq]
    have c5 : b5 = BitVec.ofBool (a5 == 0#32) := congrArg (fun x : BitVec 32 => BitVec.ofBool (x == 0#32)) cond
    have choose (p : Bool) (v : BitVec 8) :
        v ||| (0#32 - (BitVec.ofBool (!p)).zeroExtend 32).setWidth 8 =
        (if BitVec.ofBool p = 1#1 then v else 255#8) := by
      cases p
      · exact BitVec.or_allOnes
      · exact BitVec.or_zero
    dsimp only [b28,a11,a10,a9,a8,a7,a6]
    rw [c5,number,invertTwice,beqSwap]
    exact choose _ _
  · have mask : b29 = 1#1 := by
      dsimp only [b29]
      rw [ready]; split <;> rfl
    dsimp only [b30]
    rw [mask]
    decide""",
"42634509": """  rintro ⟨h0,h1,h2,h3⟩
  let v := View.var x2
  let u := (v.resize 64).shl 3
  have first : b1 = a2 :=
    View.equal u (((v.resize 32).shl 3).resize 64) (by rfl)
  have ok1 : b3 = 1#1 := predicate (View.equal (u.lshr 3) (v.resize 64) (by rfl))
  have ok2 : b5 = 1#1 := predicate (View.equal (u.ashr 3) (v.resize 64) (by rfl))
  have shift : b8 = a4 := by
    exact congrArg (fun y : BitVec 64 => if BitVec.ofBool (y.ult 64#64) = 1#1 then y else 0#64) first
  have equal : b9 = a5 := congrArg (fun s : BitVec 64 => x0 >>> s.toNat) shift
  let w := View.var a5
  let low := w.land (View.num 64 65535)
  let byte := View.num 64 255
  let firstByte := ((low.land byte).resize 16).resize 32
  let nextByte := (((low.lshr 8).land byte).resize 16).resize 32
  have oneB : b13 = a20 := by
    dsimp only [b13,b11]
    rw [equal]
    exact View.equal ((w.resize 32).land (View.num 32 255)) firstByte (by rfl)
  have twoB : b14 = a12 := by
    dsimp only [b14,b12,b11]
    rw [equal]
    exact View.equal (((w.resize 32).lshr 8).land (View.num 32 255)) nextByte (by rfl)
  have left : b18 = a16 := by
    dsimp only [b18]
    rw [twoB]
    exact (MBA.ShiftBounds.positive a12 a15.toNat
      (U.nneg (U.crop (U.top a9) 32) (by decide))).symm
  have right : b21 = a21 := by
    dsimp only [b21]
    rw [oneB]
    exact (MBA.ShiftBounds.positive a20 a15.toNat
      (U.nneg (U.crop (U.top a11) 32) (by decide))).symm
  let p := (View.var b18).land (View.num 32 1)
  let q := (View.var b21).land (View.num 32 2)
  have disjoint : b25 = 1#1 := predicate (View.equal (p.land q) (View.num 32 0) (by rfl))
  have side : b23 = a26 := by
    rw [show b23 = b20 ||| b22 by rfl, BitVec.or_comm]
    have a : b22 ||| b20 =
        ((b21 &&& 2#32).setWidth 8).setWidth 32 ||| ((b18 &&& 1#32).setWidth 8).setWidth 32 :=
      View.equal (q.lor p) (((q.resize 8).resize 32).lor ((p.resize 8).resize 32)) (by rfl)
    rw [a,right,left]
  have good : b26 = a17 := by
    dsimp only [b26,b19,b10,b6,b7]
    rw [ok1,ok2,disjoint,first,andLeft,andLeft,andRight]
  refine ⟨?_,shift.symm ▸ h0,h1,h2,?_⟩
  · have eq : b27 = a27 := congrArg (fun x : BitVec 32 => BitVec.ofBool (x != 0#32)) side
    dsimp only [a31,a30,a29,a28,b28]
    rw [eq,invertTwice]
    exact View.equal (((View.var a27).resize 32).resize 8) ((View.var a27).resize 8) (by rfl)
  · dsimp only [b29]
    rw [good]
    exact h3""",
"66977bd2": """  rintro ⟨h0,h1,h2,h3,h4⟩
  have bits : a7 = b6 := lowProduct64 a3 2654435769#64
  have add : b9 = a10 := by
    dsimp only [b9,b8,b7]
    rw [←bits]
    exact BitVec.add_comm a9 x2
  have ready : b12 = 1#1 := predicate (MBA.Word.negativePower (MBA.ShiftBounds.count h0))
  have mask : b14 = a12 := complementLeft a1.toNat
  refine ⟨?_,h0,h1,h2,h3,h0,?_⟩
  · dsimp only [b17,b15]
    rw [add, mask]
    exact BitVec.add_comm a6 a13
  · dsimp only [b19,b18,b16,b13]
    rw [ready, andRight, idem, idem]
    exact h4""",
"76b3a13f": """  rintro ⟨k,h⟩
  have same : b6 = a2 := dropGuard a0
  refine ⟨rfl,k,?_⟩
  dsimp only [b7]
  rw [same]
  exact h""",
"066091ed": """  rintro ⟨p,q,u⟩
  have comm : a14 = b14 := BitVec.and_comm a1 a12
  refine ⟨BitVec.or_comm a3 a11,p,q,?_⟩
  change BitVec.ult (a14 ^^^ 1#1) 1#1 = true at u
  rw [comm] at u
  exact u""",
"d704b2d2": """  rintro ⟨p,u⟩
  have q : b1 = a1 := congrArg BitVec.ofBool (maskAbove x1)
  have r : a6 = 1#1 :=
    (by decide : ∀ t : BitVec 1, t ||| (t ^^^ 1#1) = 1#1) a1
  have k : a9 = b6 := by
    change a6 &&& a8 = b6
    rw [r, (by decide : ∀ v : BitVec 1, 1#1 &&& v = v) a8]
    dsimp only [b6]
    rw [q]
  refine ⟨?_,p,?_⟩
  · dsimp only [b5]
    rw [q]
  · change BitVec.ult (b6 ^^^ 1#1) 1#1 = true
    rw [← k]
    exact u""",
"35e51ce6": """  rintro ⟨p,q,_,h⟩
  have e0 : b0 = a0 := congrArg BitVec.ofBool (signedUpper x1)
  have e3 : b3 = a10 := congrArg BitVec.ofBool (signedLower x1)
  have e23 : b23 = a28 := congrArg BitVec.ofBool (signTest x0)
  have e5 : b5 = a12 := by
    dsimp only [b5,b1]
    rw [e0,e3]
  have e9 : b9 = a16 := by
    dsimp only [b9,b6,b4,b1]
    rw [e0,e3]
  have e10 : b10 = a17 := by
    dsimp only [b10,b6,b4,b1]
    rw [e0,e3]
  have e25 : b25 = a30 := by
    dsimp only [b25]
    rw [e10,e23]
  have e26 : b26 = a31 := by
    dsimp only [b26,b24]
    rw [e10,e23]
  have e44 : b44 = a47 := by
    dsimp only [b44,b43,b42,b41]
    rw [e0,e5,e9,e25,e26]
  have e22 : b22 = a27 := reuseGuard b11 b15
  have e32 : b32 = a33 := dropGuard x1
  have e40 : b40 = a43 := congrArg (fun x => x &&& b39) e32
  have good : a8 = 1#1 := by
    dsimp only [a8,a7,a6,a5,a4,a3,a2]
    cases x0.slt 0#64 <;> decide
  have eq : b2 = a9 := (splitSign x0).symm
  have valid : a55 = b52 := by
    dsimp only [b52,b50,b48,b46]
    rw [e0,e9,e22,e25,e32,e26,e40]
    have j := rejoin a0 a10 a14 a28 1#1 1#1 a27 a33 a33 a43 (fun _ => rfl)
    dsimp only [a55]
    rw [good]
    exact j
  refine ⟨?_,p,q,q,?_⟩
  · dsimp only [b51,b49,b47,b45]
    rw [e0,eq,e9,e25,e26]
    exact rejoin a0 a10 a14 a28 a9 0#64 a26 a35 b31 a38
      (fun nn => MBA.ShiftBounds.positive x0 a34.toNat (signedPositive x0 nn))
  · dsimp only [b54,b53]
    rw [e44,←valid]
    exact h""",
}


def stages():
    """A sequence of power-of-two choices. Each intermediate equality is checked."""
    proof = ["  intro h",
             "  have start : b0 = a1 := congrArg BitVec.ofBool (upperHalf x0)",
             "  have e1 : b1 = a3 := by",
             "    dsimp only [b1]", "    rw [start]",
             "    exact (by decide : ∀ z : BitVec 1, (if z = 1#1 then 32#32 else 0#32) =",
             "      z.zeroExtend 32 * 32#32) a1"]
    # Source value, predicate, shift and accumulated sum. Target value,
    # truth, range, shift, sum and disjointness. Every column is a let index.
    steps = [
        (3, 1, 7, 8, 1, 3, 4, 6, 1, None),
        (12, 10, 16, 18, 10, 12, 14, 16, 19, 21),
        (22, 20, 26, 28, 25, 27, 29, 31, 34, 36),
        (33, 31, 37, 39, 41, 43, 45, 47, 50, 52),
        (44, 42, 48, 50, 57, 59, 61, 63, 66, 68),
        (54, 53, 58, 60, 73, 75, 82, None, 77, 79),
    ]
    guards = []
    for i, (a, pred, src, accum, b, pos, ok, dst, total, clear) in enumerate(steps):
        k = 5-i
        if i == 5:
            proof += [
                "  have e73 : b73 = a54 := by",
                "    dsimp only [b73,b72,b71]",
                "    rw [word63]",
                "    exact flagBit a48",
            ]
        elif i:
            proof += [
                f"  have e{b} : b{b} = a{a} := by",
                f"    have eq : b{b-2} = a{pred-1} :=",
                f"      congrArg (fun x => x &&& {['',4294901760,65280,240,12][i]}#64) word{prev}",
                f"    have c : b{b-1} = BitVec.ofBool (a{pred-1} == 0#64) :=",
                f"      congrArg (fun x => BitVec.ofBool (x == 0#64)) eq",
                f"    dsimp only [b{b}]",
                "    rw [c]",
                f"    exact selectScaled (a{pred-1} == 0#64) {1<<k}#32",
            ]
        plain = f"(View.var a{pred}).resize 32"
        raw = f"U.crop (U.top a{pred}) 32"
        if k:
            proof += [f"  let v{i} : View a{a} := (({plain}).shl {k}).rebind (scale a{pred} {k}).symm",
                      f"  have u{i} : U a{a} {1<<k} := U.mul ({raw}) (U.num 32 {1<<k})"]
        else:
            proof += [f"  let v{i} : View a{a} := {plain}", f"  have u{i} : U a{a} 1 := {raw}"]
        proof += [
            f"  have vpos{pos} : b{pos} = 1#1 := by",
            f"    dsimp only [b{pos}]",
            f"    rw [e{b}]",
            f"    exact msbFree (U.nneg u{i} (by decide))",
            f"  have vcount{ok} : b{ok} = 1#1 := by",
            f"    dsimp only [b{ok},b{b+1}]",
            f"    rw [e{b}]",
            f"    exact onSmall _ u{i} (by decide)",
            f"  have sel{ok+1} : b{ok+1} = a{src-1} :=",
            f"    pick _ _ (congrArg (BitVec.zeroExtend 64) e{b})",
        ]
        guards += [f"vpos{pos}", f"vcount{ok}"]
        if dst:
            proof += [f"  have word{dst} : b{dst} = a{src} := by",
                      f"    dsimp only [b{dst}]",
                      f"    rw [sel{ok+1}"+(f",word{prev}" if i else "")+"]"]
        if i == 0:
            proof += ["  have sum1 : b1 = a8 := by",
                      "    dsimp only [a8]", "    rw [e1,BitVec.zero_add]",
                      "  let sv0 : View b1 := v0.rebind e1.symm"]
        else:
            proof += [
                f"  have free{i} : b{total0} &&& b{b} = 0#32 :=",
                f"    View.equal (sv{i-1}.land (v{i}.rebind e{b}.symm)) (View.num 32 0) (by rfl)",
                f"  have sep{clear} : b{clear} = 1#1 :=",
                f"    predicate ({'BitVec.and_comm b10 b1 |>.trans free1' if i==1 else 'free'+str(i)})",
                f"  have sum{total} : b{total} = a{accum} := by",
                f"    dsimp only [b{total}]",
                *(["    rw [BitVec.or_comm]"] if i == 1 else []),
                f"    rw [←BitVec.add_eq_or_of_and_eq_zero _ _ free{i},sum{total0},e{b}]",
            ]
            if i < 5:
                ctor = "(v1.rebind e10.symm).lor sv0" if i == 1 else f"sv{i-1}.lor (v{i}.rebind e{b}.symm)"
                proof.append(f"  let sv{i} : View b{total} := {ctor}")
            guards += [f"sep{clear}"]
        total0 = total
        prev = dst
    proof += [
        "  have lim : b83.toNat < 63 := by",
        "    dsimp only [b83]",
        "    rw [vcount82, if_pos rfl]",
        "    have z : b73 = a54 := e73",
        "    dsimp only [b74]",
        "    rw [z]",
        "    exact Nat.lt_of_le_of_lt (U.crop u5 64).valid (by decide)",
        "  have left : b86 = 1#1 := predicate (shiftOne (Nat.lt_trans lim (by decide)))",
        "  have right : b88 = 1#1 := predicate (shiftOneSigned lim)",
        "  have last : b94 = a63 := by",
        "    dsimp only [b94,b92,b84]",
        "    rw [BitVec.and_comm]",
        "    change BitVec.ofBool ((b63 &&& (1#64 <<< b83.toNat)) != 0#64) = a63",
        "    rw [bitTest b63 b83.toNat (Nat.lt_trans lim (by decide)), word63,sel83]",
        "    rfl",
        "  have value : b96 = a70 := by",
        "    dsimp only [b96,b95]",
        "    rw [sum77,last]",
        "  have small : U a60 63 := by",
        "    have a : U a8 32 := U.add (U.num 32 0) u0",
        "    exact U.add (U.add (U.add (U.add (U.add a u1) u2) u3) u4) u5",
        "  have base : U b77 63 := by rw [sum77]; exact small",
        "  have lower : U b95 1 := U.crop (U.top b94) 32",
        "  have upper : b97 = 1#1 ∧ b101 = 1#1 := carryOK base lower (by decide)",
        "  have good : b104 = 1#1 := by",
        "    dsimp only [b104,b103,b102,b93,b91,b90,b89,b81,b80,b76,b70,b69,b65,b64,b60,",
        "      b54,b53,b49,b48,b44,b38,b37,b33,b32,b28,b22,b18,b17,b13,b7]",
        "    rw ["+",".join(guards)+",left,right,upper.1,upper.2]",
        "    rfl",
        "  rcases h with ⟨k0,k1,k2,k3,k4,k5,_,_⟩",
        "  refine ⟨value.symm,?_,?_,?_,?_,?_,?_,?_,?_,validFlag b104 good⟩",
    ]
    for i, sel in enumerate([5,15,30,46,62,83,83,83]):
        proof += [f"  · rw [sel{sel}]; exact k{min(i,5)}"]
    return "\n".join(proof)

HINTS["f4b8f1aa"] = stages()


def jobs(args):
    out = args.output.resolve()
    for src in args.inputs:
        terms = index(src/"terms.jsonl")
        meta = index(src/"inputs.jsonl")
        check(terms.keys() == meta.keys(), "case identifiers")
        for uid, t in terms.items():
            hint = HINTS.get(uid[:8]) or LATER.get(uid[:8]) or LOCKED.get(uid[:8])
            check(hint, "missing proof for "+uid)
            original = full_statement(t)
            check(original == (src/"typed"/("Check"+uid+".lean")).read_text("utf8"), "statement")
            names = [p+str(j) for p, side in (("a", "lhs"), ("b", "rhs"))
                     for j in range(len(t[side]["ops"]))]
            pre = original.split("  bv_decide (config")[0]
            pre = pre.replace("import Std.Tactic.BVDecide", "import PathBounds\nopen MBA.Paths MBA.Columns")
            if uid[:8] in LATER:
                pre = "import Rotation\n"+pre.replace("open MBA.Paths", "open MBA.Rotation MBA.Paths")
            if uid[:8] in LOCKED:
                pre = "import Product\n"+pre.replace("open MBA.Paths", "open MBA.Product MBA.Paths")
            body = pre+"  intro "+" ".join(names)+"\n"+hint+"\n"+original[original.index("#print axioms "):]
            yield out, 180, meta[uid]["wave"], uid, original, body, 0, 0, meta[uid]["pair"]


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("output", type=Path)
    ap.add_argument("inputs", type=Path, nargs="+")
    ap.add_argument("--jobs", type=int, default=3)
    opts = ap.parse_args()
    out = opts.output.resolve()
    out.mkdir(exist_ok=False, parents=True)
    os.environ["LEAN_PATH"] = str(out)
    for stem in ("Word", "Columns", "ShiftBounds", "PathBounds", "Rotation", "Product"):
        (out/(stem+".lean")).write_bytes((ROOT/"formal"/(stem+".lean")).read_bytes())
        subprocess.run(["lean", "-o", stem+".olean", stem+".lean"], cwd=out, check=True)
    with ThreadPoolExecutor(opts.jobs) as pool:
        report = list(pool.map(verify, list(jobs(opts))))
    with (out/"proofs.csv").open("x", encoding="ascii", newline="") as fp:
        table = csv.DictWriter(fp, fieldnames=list(report[0]), lineterminator="\n")
        table.writeheader()
        table.writerows(report)
    print(Counter((r["group"], r["kernel"]) for r in report))
    check(all(r["kernel"] for r in report), "unproved")


if __name__ == "__main__":
    main()
