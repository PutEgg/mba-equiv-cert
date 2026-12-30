"""Post-hoc ordinary Lean proofs of the exact scalar statements from incremental.py.

The producer emits proof terms from the typed query. It is never trusted
on a claimed bound. Check the entire previous header and audit each Lean
constant. A digest selects any case-specific hint, never a new proposition.
"""
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import csv
import os
import subprocess

from .lift_replay import jobs, load, options
from .run import ROOT
from .typed import check
from .word_replay import patched, verify


def ref(x, n):
    if x.startswith("%"):
        return ("x" if x[1] == "a" else "s")+x[2:]
    return f"{x}#{n}"


def bound(p, x, n):
    """Produce a term for U x bound and an estimate of that bound."""
    if not x.startswith("%"):
        return f"(U.num {n} {x})", int(x)
    top = f"(U.top {ref(x,n)})", (1 << n)-1
    if x.startswith("%a"):
        return top
    op, m, args, _, _ = p["ops"][int(x[2:])]
    a, *rest = args
    if op in ("zext", "trunc"):
        c, v = bound(p, a, m)
        return f"(U.crop {c} {n})", min(v, top[1])
    if op in ("shl", "lshr") and not rest[0].startswith("%"):
        c, v = bound(p, a, m)
        k = int(rest[0])
        return ((f"(U.shr {c} {k})", v >> k) if op == "lshr" else
                (f"(U.shl {c} {k})", v << k))
    if op in ("and", "or", "select", "add"):
        c, v = bound(p, args[-2], m)
        d, u = bound(p, args[-1], m)
        if op == "and":
            return f"(U.land {c} {d})", min(v, u)
        if op == "select":
            return f"(choose ({ref(a,1)} = 1#1) {c} {d})", max(v, u)
        if op == "add":
            return f"(U.add {c} {d})", v+u
        k = max(v, u).bit_length()
        return f"(bor {k} {c} {d} (by decide) (by decide))", (1 << k)-1
    return top


def alignment(p, x, n, k):
    op, m, args, _, _ = p["ops"][int(x[2:])]
    if op in ("zext", "trunc"):
        return f"(alignCrop {k} {n} (by decide) {alignment(p,args[0],m,k)})"
    if op == "and":
        return f"(alignMask {ref(args[1],m)} {k} {alignment(p,args[0],m,k)})"
    check(op == "shl" and args[1] == str(k), "unknown alignment")
    return f"(alignLeft {ref(args[0],n)} {k} (by decide))"


# These short proofs use the existing guards. The text before := by is
# copied from the previous run, including its original operand widths.
HINTS = {
"10e12e98": """  have lo : s8.msb = false := by simp [s8, BitVec.msb_ushiftRight]
  have mid : s10.msb = false := maxNonneg lo
  have top : s11.msb = false := maxNonneg mid
  exact positive s11 s4.toNat top""",
"4231773b": """  exact smallIndex s15 s17 x0 (cropLow h0 (by decide)) (cropLow h1 (by decide)) rfl""",
"01c40cf7": """  have a := cropLow h0 (by decide)
  apply low x0 s2.toNat 53
  simp only [s2, BitVec.zeroExtend, BitVec.toNat_setWidth]
  simp only [s1, BitVec.toNat_sub, BitVec.toNat_ofNat] at a ⊢
  have hz : s0.toNat ≤ 255 := (U.crop (U.top x1) 32).valid
  omega""",
"3a4fb394": """  exact positive s18 s22.toNat (caseSmall s13)""",
"4c4fb943": """  exact positive x0 s2.toNat (legalSum h0 h2)""",
"85e76572": """  exact signCorrection x2""",
"a6dac8db": """  apply low x0 s10.toNat 27
  have ge : 9 ≤ s5.toNat := by
    rw [show s5 = s3 ||| 9#8 by rfl, BitVec.toNat_or]
    exact Nat.right_le_or (m := (9#8).toNat)
  have step : 9 ≤ s7.toNat := by
    simp only [s7, noWrap h5, s6, noWrap h3]
    omega
  exact clipped step h8""",
"ab2cdc2b": """  have p : s7.msb = false := U.nneg (U.crop (U.top x0) 32) (by decide)
  have q : s6.msb = false := by
    rw [show s6 = s5 ^^^ BitVec.allOnes 32 by rfl, BitVec.xor_allOnes,
      BitVec.msb_not, backSign h6]
    decide
  exact positive s8 s4.toNat (addNonneg p q h8)""",
"b4a1b6f3": """  have ok : s1.msb = false := backSign h4
  exact congrArg (BitVec.setWidth 64) (positive s1 s0.toNat ok)""",
"e4fbfae0": """  have p : s4.msb = false := U.nneg (U.crop (U.top x1) 32) (by decide)
  have q : s7.msb = false := by
    rw [show s7 = s6 ^^^ BitVec.allOnes 32 by rfl, BitVec.xor_allOnes,
      BitVec.msb_not, backSign h6]
    decide
  exact positive s8 s5.toNat (addNonneg q p h8)""",
"02035131": """  have lt := count h0
  have z : s1.toNat % 16 = 0 :=
    alignCrop 4 48 (by decide) (alignLeft x0 4 (by decide))
  have cases : s1.toNat = 0 ∨ s1.toNat = 16 ∨ s1.toNat = 32 := by omega
  dsimp only [s4, s2]
  rcases cases with h | h | h <;> rw [h] <;> decide""",
"03930ea8": """  have r : U x1 31 := ⟨Nat.le_of_lt_succ (count h0)⟩
  exact positive s1 x1.toNat (U.nneg (U.add (U.crop (U.top x0) 32) r) (by decide))""",
"0a70f90e": """  apply positive s3
  have d : s2.msb = false := backSign h7
  simp [s3, BitVec.msb_and, d]""",
"6eac380d": """  apply positive s2
  have d : s1.msb = false := backSign h5
  simp [s2, BitVec.msb_and, d]""",
"7803b1b0": """  apply low x1 s0.toNat 27
  simp only [s0, subBound h2, BitVec.toNat_ofNat]
  omega""",
"a8364756": """  have g := (MBA.Word.signedness s2 6 (by decide)).mp (h4.trans h5.symm)
  exact positive s2 s0.toNat (g.resolve_left (by decide))""",
"afb4ed9a": """  apply positive s4
  have d : s3.msb = false := backSign h8
  simp [s4, BitVec.msb_and, d]""",
}
HINTS["f22063a0"] = HINTS["03930ea8"]


def prove(t, row, p, code):
    site, w, n, h = t["site"], int(row["w"]), int(row["n"]), int(row["final"])
    a, b = p["ops"][site][2]
    x, c = ref(a,n), ref(b,n)
    names = " ".join("s"+str(j) for j in range(len(p["ops"])))
    ng = 1+code.split(" → (")[0].count(" ∧\n")
    # The final shift has the last count guard, before all flag guards.
    last = code.count("BitVec.ult "+c+f" {n}#{n} = true")
    check(last >= 2, "missing count guard")
    t0 = code.split(" → (")[0].rsplit("BitVec.ult "+c+f" {n}#{n} = true", 1)[0]
    g = "h"+str(t0.count(" ∧\n"))
    steps = ["  intro "+names+" pre", "  rcases pre with ⟨"+", ".join(f"h{i}" for i in range(ng))+"⟩"]
    special = HINTS.get(t["id"][:8])
    if special:
        steps.append(special)
    elif h == w-1:
        steps.append(f"  exact odd {x} {c} {g}")
    elif h > 0:
        m = w-h
        term, v = bound(p, b, n)
        if v+m <= n:
            ok = f"(includes {term} {m} (by decide))"
        else:
            k = m.bit_length()-1
            if not b.startswith("%t") or 1 << k != m:
                return None
            ok = f"(aligned {m} {m} {g} {alignment(p,b,n,k)} (by decide))"
        steps.append(f"  exact low {x} {c}.toNat {m} {ok}")
    elif a == str((1 << n)-1):
        steps.append(f"  have e := ones {n} {c}.toNat")
        if n == w:
            steps.append(f"  change 1#{n} + (BitVec.allOnes {n}).sshiftRight {c}.toNat = 0#{n}")
            steps.append("  rw [e]\n  decide")
        else:
            steps.append(f"  exact congrArg (BitVec.setWidth {w}) e")
    elif a == str(1 << (n-1)):
        steps.append(f"  exact least {c}.toNat (count {g})")
    else:
        term, v = bound(p,a,n)
        if v >= (1 << (n-1)):
            return None
        rhs = f"(positive {x} {c}.toNat (U.nneg {term} (by decide)))"
        steps.append("  exact "+(rhs if n == w else f"congrArg (BitVec.setWidth {w}) {rhs}"))
    return "\n".join(steps)


def prepare(args):
    for job in jobs(args):
        t, row, _, _, out = job
        uid = t["id"]
        q, _, code, _ = load(job)
        tactic = prove(t, row, q, code)
        check(tactic, "no proof for "+uid)
        new = "import ShiftBounds\n"+patched(code, tactic).replace("set_option maxHeartbeats",
               "open MBA.ShiftBounds MBA.Columns\nset_option maxHeartbeats")
        new = new.replace("import Std.Tactic.BVDecide\n", "")
        flags = sum(len(op[3]) for op in q["ops"])
        kind = "hint" if uid[:8] in HINTS else "generic"
        yield out, 90, kind, uid, code, new, flags, 0, row["payload"]


def main():
    args = options().parse_args()
    out = args.output.resolve()
    out.mkdir(exist_ok=False, parents=True)
    os.environ["LEAN_PATH"] = str(out)
    for stem in ("Word", "Columns", "ShiftBounds"):
        (out/(stem+".lean")).write_bytes((ROOT/"formal"/(stem+".lean")).read_bytes())
        subprocess.run(["lean", "-o", stem+".olean", stem+".lean"], cwd=out, check=True)
    with ThreadPoolExecutor(args.jobs) as pool:
        data = list(pool.map(verify, list(prepare(args))))
    with (out/"proofs.csv").open("x", encoding="ascii", newline="") as f:
        tab = csv.DictWriter(f, fieldnames=list(data[0]), lineterminator="\n")
        tab.writeheader()
        tab.writerows(data)
    print(Counter((t["group"], t["kernel"]) for t in data))
    check(all(t["kernel"] for t in data), "some proofs failed")


if __name__ == "__main__":
    main()
