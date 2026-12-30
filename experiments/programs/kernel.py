"""Post-hoc checks of unchanged typed statements with ordinary Lean proof terms."""
from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor, as_completed
import csv
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess

from .typed import algebraic, check, statement
from .kernel_hints import ALGEBRA, BOUNDS, COLUMNS, FINITE
from .run import ROOT


class Unsupported(Exception):
    pass


def equal(a, b):
    return f"View.equal {a} {b} (by rfl)"


def columns(data, prefix):
    def ref(x):
        tag, i, w = x
        if tag == "k":
            return f"(View.num {w} {i})"
        return prefix+str(i) if tag == "v" else f"(View.var x{i})"

    bindings, guards = [], []
    for i, (op, w, args, flags) in enumerate(data["ops"]):
        a, *rest = map(ref, args)
        b = rest[0] if rest else None
        dst = prefix+str(i)
        if op in ("and", "or", "xor"):
            expr = f"View.l{op} {a} {b}"
        elif op in ("shl", "lshr", "ashr"):
            expr = f"View.{op} {a} {args[1][1]}"
        elif op in ("zext", "trunc", "sext"):
            cast = "sext" if op == "sext" else "resize"
            expr = f"View.{cast} {a} {w}"
        elif op in ("bswap", "bitreverse"):
            step = 8 if op == "bswap" else 1
            expr = f"(View.portion {a} 0 {step})"
            for k in range(step, w, step):
                expr = f"(View.join {expr} (View.portion {a} {k} {step}))"
        elif op in ("fshl", "fshr"):
            s = args[2][1] % w
            expr = f"View.portion (View.join {a} {b}) {w-s if op == 'fshl' else s} {w}"
        else:
            raise Unsupported(op)
        bindings.append(f"  let {dst} := {expr}")
        for flag in flags:
            if flag in ("nuw", "nsw") and op == "shl":
                inv = "ashr" if flag == "nsw" else "lshr"
                guards.append(equal(f"(View.{inv} {dst} {args[1][1]})", a))
            elif flag == "exact":
                guards.append(equal(f"(View.shl {dst} {args[1][1]})", a))
            elif flag == "disjoint":
                guards.append(equal(f"(View.land {a} {b})", f"(View.num {w} 0)"))
            else:
                raise Unsupported(flag)
    return bindings, ref(data["result"]), guards


def column_proof(t):
    pre, a, ga = columns(t["lhs"], "sa")
    post, b, gb = columns(t["rhs"], "sb")
    fields = [equal(a, b), *ga, *gb]
    body = "⟨"+",\n    ".join(fields)+"⟩" if len(fields) > 1 else fields[0]
    return "\n".join([*pre, *post, "  exact "+body])



def arithmetic(t, final):
    names, lines, gs = [], [], []
    for side, prefix in (("lhs", "a"), ("rhs", "b")):
        data = t[side]

        def ref(x, how=""):
            typ, n, w = x
            if typ == "v":
                return f"{how}{prefix}{n}"
            if typ == "k":
                return {"u": f"(U.num {w} {n})", "v": f"(View.num {w} {n})", "": f"{n}#{w}"}[how]
            return {"u": f"(U.top x{n})", "v": f"(View.var x{n})", "": f"x{n}"}[how]

        def crop(x, n):
            if x[0] == "v":
                op, _, args, _ = data["ops"][x[1]]
                if op == "and" and args[1][0] == "k":
                    return f"(U.lowMask {ref(args[0])} {args[1][1]} {n})"
            return f"(U.crop {ref(x, 'u')} {n})"

        for i, (op, w, args, flags) in enumerate(data["ops"]):
            z = prefix+str(i)
            names.append(z)
            x = args[0]
            v, u = ref(x, "v"), ref(x, "u")
            vd, ud = f"View.var {z}", f"U.top {z}"
            if op in ("lshr", "shl", "ashr"):
                s = args[1][1]
                vd = f"View.{op} {v} {s}"
                if op != "ashr":
                    ud = f"U.{'shr' if op == 'lshr' else op} {u} {s}"
            if op in ("and", "xor", "or"):
                vd = f"View.l{op} {v} {ref(args[1], 'v')}"
                if op == "and":
                    ud = f"U.land {u} {ref(args[1], 'u')}"
            if op == "add" or op == "mul" and flags:
                ud = f"U.{op} {u} {ref(args[1], 'u')}"
            if op == "mul" and w == 32:
                for side_idx in range(2):
                    key, other = args[side_idx], args[1-side_idx]
                    if key[0] == "k" and key[1] in (257, 16842752):
                        word = ref(other, "v")
                        free = f"(View.equal (({word}.shl 8).land {word}) (View.num 32 0) (by rfl))"
                        vd = f"({word}.copyByte {free})"
                        if key[1] == 16842752:
                            vd = f"(({vd}.shl 16).rebind (scaleHigh _))"
                        if side_idx == 0:
                            vd = f"{vd}.rebind (BitVec.mul_comm _ _)"
            if op in ("trunc", "zext"):
                vd, ud = f"View.resize {v} {w}", f"U.crop {u} {w}"
                if op == "trunc" and x[0] == "v":
                    prior, _, ab, _ = data["ops"][x[1]]
                    if prior == "add":
                        ud = (f"U.lowAdd (i := {w}) (x := {ref(ab[0])}) (y := {ref(ab[1])}) "
                              f"(by decide) {crop(ab[0], w)} {crop(ab[1], w)}")
            if op == "sext":
                vd = f"View.sext {v} {w}"
            lines.append(f"  let v{z} : View {z} := {vd}")
            for flag in flags:
                g = "g"+str(len(gs))
                if flag == "disjoint":
                    lemma = equal(f"(View.land {v} {ref(args[1], 'v')})", f"(View.num {w} 0)")
                    ud = f"U.join {u} {ref(args[1], 'u')} {g}"
                elif flag in ("nsw", "nuw") and op == "shl":
                    inv = "ashr" if flag == "nsw" else "lshr"
                    lemma = equal(f"(View.{inv} v{z} {args[1][1]})", v)
                elif flag in ("nsw", "nuw") and op in ("add", "mul"):
                    lemma = f"U.{flag[1]}{op} {u} {ref(args[1], 'u')} (of_decide_eq_true rfl)"
                elif flag == "exact" and op == "lshr" and x[0] == "v":
                    prev, _, ab, _ = data["ops"][x[1]]
                    if prev != "mul":
                        raise Unsupported("exact of a different operation")
                    s = args[1][1]
                    v2 = ref(ab[1], "v")
                    lo = equal(f"(({v2}.lshr {s}).shl {s})", v2)
                    mid = f"((View.var q).shl {s})"
                    law = equal(f"(({mid}.lshr {s}).shl {s})", mid)
                    lemma = (f"productLow (s := {s}) {ref(ab[0])} {ref(ab[1])} "
                             f"({lo}) (fun q => {law})")
                elif flag == "nneg":
                    lemma = f"U.nneg {u} (of_decide_eq_true rfl)"
                else:
                    raise Unsupported(flag)
                gs.append(g)
                lines.append(f"  have {g} := {lemma}")
            lines.append(f"  have u{z} := {ud}")
    if gs:
        lines.append("  refine ⟨?_, "+", ".join(gs)+"⟩")
    return "\n".join(["  intro "+" ".join(names), *lines, final.replace("@unfold", "simp only ["+", ".join(names)+"]")])


def finite(t, size=128):
    width, = t["lhs"]["inputs"]
    check(1 <= width <= 16 and size > 0 and (size & (size-1)) == 0, "bad finite domain")
    source = statement(t)
    imports, statement_tail = source.split("theorem whole_", 1)
    header = "theorem whole_"+statement_tail.split("  bv_decide", 1)[0]
    body = header.split(" :\n", 1)[1].rsplit(" := by", 1)[0]
    i = body.index("\n    (")
    text = ["import Finite", imports, "open MBA.Finite", "set_option Elab.async false",
            "def atWord (x0 : BitVec "+str(width)+") : Bool :=", body[:i], "    decide ("+body[i+5:]+")",
            f"def atIndex (n : Nat) : Bool := atWord (BitVec.ofNat {width} n)"]
    total = 1 << width
    size = min(total, size)
    check(total % size == 0, "block partition")
    for n in range(0, total, size):
        text.append(f"theorem part{n} : Covers atIndex {n} {size} := block atIndex {n} {size} (by decide +kernel)")

    def tree(start, count):
        if count == size:
            return f"part{start}"
        half = count//2
        return f"(join atIndex {start} {half} {tree(start,half)} {tree(start+half,half)})"

    text.append(f"theorem coverage : Covers atIndex 0 {total} := "+tree(0, total))
    text.extend([header.rstrip(), "  have h := coverage x0.toNat x0.isLt",
                 "  simp only [Nat.zero_add, atIndex, BitVec.ofNat_toNat] at h",
                 "  unfold atWord at h", "  exact of_decide_eq_true h", source[source.index("#print axioms "):]])
    return "\n".join(text)


def candidate(t, original_strategy):
    """Use a hint to propose a proof. The original statement is mandatory."""
    key = t["id"][:4]
    original = statement(t)
    header = original.split("  bv_decide (config", 1)[0]
    footer = original[original.index("#print axioms "):]
    if key in FINITE:
        return "finite", finite(t)
    if key in COLUMNS:
        method, body = "columns", column_proof(t)
    elif key in ALGEBRA:
        method, body = "algebra", ALGEBRA[key]
    elif key in BOUNDS:
        method, body = "bounds", arithmetic(t, BOUNDS[key])
    elif original_strategy in ("direct", "algebraic"):
        # In these cases normalization closed the original goal without SAT.
        src = original if original_strategy == "direct" else algebraic(t)
        return "normalize", src.replace("bv_decide (config", "bv_normalize (config")
    else:
        raise Unsupported(key)
    code = "import Columns\n"+header.replace("theorem ", "open MBA.Columns\ntheorem ", 1)
    return method, code+body+"\n"+footer


def audit(name, log):
    if "sorry" in log or "error:" in log:
        return None
    if f"'{name}' does not depend on any axioms" in log:
        return []
    matches = re.findall(r"'"+re.escape(name)+r"' depends on axioms: \[([^]]*)\]", log)
    if len(matches) != 1:
        return None
    axioms = sorted(a.strip() for a in matches[0].split(","))
    if not set(axioms) <= {"propext", "Classical.choice", "Quot.sound"}:
        return None
    return axioms


def digest(s):
    return sha256(s.encode("utf8")).hexdigest()


def worker(job):
    wave, obj, strategy, folder, seconds = job
    uid = obj["id"]
    original = statement(obj)
    name = "whole_"+uid
    signature = original[original.index("theorem "):original.index("  bv_decide (config")]
    method, code = candidate(obj, strategy)
    check(code.count(signature) == 1 and code.endswith("#print axioms "+name+"\n"), "statement")
    check(not any(k in code for k in ("native_decide", "bv_decide", "sorry", "admit", "axiom ")),
          "unexpected tactic")
    stem = "Check"+uid
    path = folder/(stem+".lean")
    path.write_bytes(code.encode())
    try:
        p = subprocess.run(["lean", "-j1", "-s", "8192" if method == "finite" else "65536", path.name],
                           cwd=folder, text=True, capture_output=True, timeout=seconds)
        log = p.stdout+p.stderr
        axioms = audit(name, log) if p.returncode == 0 else None
    except subprocess.TimeoutExpired:
        log, axioms = "timeout", None
    (folder/(stem+".log")).write_text(log, encoding="utf8")
    return dict(wave=wave, id=uid, flags=obj["flags"], method=method, kernel=int(axioms is not None),
                statement=digest(signature), proof=digest(code),
                axioms=" ".join(axioms) if axioms is not None else "",
                cases=(1 << obj["lhs"]["inputs"][0]) if method == "finite" else 0)


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("out", type=Path)
    ap.add_argument("direct", type=Path, nargs=4, help="A B C D first-pass typed directories in order")
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--seconds", type=int, default=3600, help="wall limit per Lean process")
    args = ap.parse_args()
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    os.environ["LEAN_PATH"] = str(out)
    for stem in ("Columns", "Finite", "Range"):
        (out/(stem+".lean")).write_bytes((ROOT/"formal"/(stem+".lean")).read_bytes())
        subprocess.run(["lean", "-o", stem+".olean", stem+".lean"], cwd=out, check=True)
    jobs = []
    for wave, folder in zip("ABCD", args.direct, strict=True):
        with (ROOT/"experiments/programs/results"/wave/"lean.csv").open(encoding="ascii") as fp:
            strategies = {r["id"]: r["strategy"] for r in csv.DictReader(fp) if r["ok"] == "1"}
        goals = list(map(json.loads, (folder/"terms.jsonl").read_text("utf8").splitlines()))
        check({t["id"] for t in goals} == set(strategies) and len(strategies) == len(goals),
              "complete body selection")
        for obj in goals:
            check(statement(obj) == (folder/("Check"+obj["id"]+".lean")).read_bytes().decode(),
                  "changed generated statement")
            jobs.append((wave, obj, strategies[obj["id"]], out, args.seconds))
    keys = [j[1]["id"][:4] for j in jobs]
    selected = [*COLUMNS, *FINITE, *BOUNDS, *ALGEBRA]
    check(len(keys) == len(set(keys)) == 115 and len(selected) == len(set(selected)) == 87 and
          set(selected) <= set(keys), "case key uniqueness")
    jobs.sort(key=lambda j: (j[1]["id"][:4] not in ("b9dc", "f528", "2481", "1548"), j[0], j[1]["id"]))
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        rows = []
        for fut in as_completed([pool.submit(worker, j) for j in jobs]):
            row = fut.result()
            rows.append(row)
            print(row["wave"], row["id"][:8], row["method"], row["kernel"], flush=True)
    with (out/"kernel.csv").open("x", encoding="ascii", newline="") as fp:
        table = csv.DictWriter(fp, fieldnames=list(rows[0]), lineterminator="\n")
        table.writeheader()
        table.writerows(sorted(rows, key=lambda r: (r["wave"], r["id"])))
    check(all(r["kernel"] for r in rows), "at least one failed kernel check")
    print(len(rows), "complete functions and", sum(r["flags"] for r in rows), "flags verified")


if __name__ == "__main__":
    main()
