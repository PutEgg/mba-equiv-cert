"""Secondary whole-body audit using LLVM's C API, natural widths and Lean.

This audit is independent of the regex reader and masked-word translation.
It reuses the fixed compilation commands and selected provenance coordinates.
"""
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
from contextlib import contextmanager
import ctypes as C
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

from .fetch import load
from .extract import CLANG, IN_PLACE, command, opt, lines


def check(ok, reason):
    if not ok:
        raise ValueError(reason)


class LLVM:
    """Bindings to llvm-c/Core.h and llvm-c/IRReader.h at 18.1.3."""
    def __init__(self):
        self.so = C.CDLL(os.getenv("MBA_LLVM", "libLLVM-18.so"))
        P, N, U, B = C.c_void_p, C.c_size_t, C.c_uint, C.c_char_p

        def register(name, output, *inputs):
            f = getattr(self.so, "LLVM"+name)
            f.restype, f.argtypes = output, inputs
            setattr(self, name, f)

        register("ContextCreate", P)
        register("ContextDispose", None, P)
        register("DisposeModule", None, P)
        register("DisposeMessage", None, P)
        register("CreateMemoryBufferWithMemoryRangeCopy", P, B, N, B)
        register("ParseIRInContext", C.c_int, P, P, C.POINTER(P), C.POINTER(P))
        register("GetNamedFunction", P, P, B)
        register("GetParam", P, P, U)
        register("GetOperand", P, P, U)
        register("ConstIntGetZExtValue", C.c_uint64, P)
        register("GetValueName2", B, P, C.POINTER(N))
        register("GetVersion", None, C.POINTER(U), C.POINTER(U), C.POINTER(U))
        for name in ("GetFirstBasicBlock", "GetFirstInstruction", "GetNextInstruction", "TypeOf",
                     "IsAConstantInt", "GetCalledValue"):
            register(name, P, P)
        for name in ("CountParams", "CountBasicBlocks", "GetInstructionOpcode", "GetNumOperands",
                     "GetIntTypeWidth", "GetTypeKind", "GetICmpPredicate", "GetNumArgOperands",
                     "GetNUW", "GetNSW", "GetExact", "GetIsDisjoint", "GetNNeg"):
            register(name, U, P)
        v = [U() for _ in range(3)]
        self.GetVersion(*[C.byref(p) for p in v])
        check(tuple(x.value for x in v) == (18, 1, 3), "need libLLVM 18.1.3")

    @contextmanager
    def read(self, ir):
        ctx = self.ContextCreate()
        mod, err = C.c_void_p(), C.c_void_p()
        buf = self.CreateMemoryBufferWithMemoryRangeCopy(ir, len(ir), b"validation.ll")
        try:
            # LLVMParseIRInContext consumes the memory buffer even on parse failure.
            if self.ParseIRInContext(ctx, buf, C.byref(mod), C.byref(err)):
                raise ValueError("LLVM rejected a recompiled module")
            yield mod
        finally:
            if mod.value:
                self.DisposeModule(mod)
            if err.value:
                self.DisposeMessage(err)
            self.ContextDispose(ctx)

    def width(self, v):
        ty = self.TypeOf(v)
        check(self.GetTypeKind(ty) == 8, "non-integer operand")
        w = self.GetIntTypeWidth(ty)
        check(1 <= w <= 64, "width out of scope")
        return w

    def function(self, mod, name, *, runtime=False):
        f = self.GetNamedFunction(mod, name.encode())
        check(f and self.CountBasicBlocks(f) == 1, "missing or non-straight-line definition")
        params = [self.GetParam(f, j) for j in range(self.CountParams(f))]
        inputs = [self.width(p) for p in params]
        env = {p: ("x", i, inputs[i]) for i, p in enumerate(params)}
        inst = self.GetFirstInstruction(self.GetFirstBasicBlock(f))
        ops = []
        code = {8: "add", 10: "sub", 12: "mul", 20: "shl", 21: "lshr", 22: "ashr", 23: "and",
                24: "or", 25: "xor", 30: "trunc", 31: "zext", 32: "sext", 42: "icmp",
                45: "call", 46: "select", 1: "ret"}

        def ref(v):
            if v in env:
                return env[v]
            check(self.IsAConstantInt(v), "unexpected nonconstant operand")
            return "k", self.ConstIntGetZExtValue(v), self.width(v)

        while inst:
            op = code[self.GetInstructionOpcode(inst)]
            n = self.GetNumArgOperands(inst) if op == "call" else self.GetNumOperands(inst)
            args = [ref(self.GetOperand(inst, i)) for i in range(n)]
            if op == "ret":
                check(len(args) == 1 and not self.GetNextInstruction(inst), "bad terminator")
                return dict(inputs=inputs, ops=ops, result=args[0])
            width = self.width(inst)
            flags = []
            if op in ("add", "sub", "mul", "shl"):
                if self.GetNUW(inst):
                    flags.append("nuw")
                if self.GetNSW(inst):
                    flags.append("nsw")
            if op in ("ashr", "lshr") and self.GetExact(inst):
                flags.append("exact")
            if op in ("shl", "lshr", "ashr"):
                check((args[1][0] == "k" and args[1][1] < width) or
                      (runtime and args[1][0] in ("v", "x")), "invalid shift")
            if op == "or" and self.GetIsDisjoint(inst):
                flags.append("disjoint")
            if op == "zext" and self.GetNNeg(inst):
                flags.append("nneg")
            if op == "icmp":
                pred = self.GetICmpPredicate(inst)
                check(32 <= pred <= 41, "unknown comparison")
                op = ("eq", "ne", "ugt", "uge", "ult", "ule", "sgt", "sge", "slt", "sle")[pred-32]
            if op == "call":
                size = C.c_size_t()
                callee = self.GetValueName2(self.GetCalledValue(inst), C.byref(size)).decode("ascii")
                m = re.fullmatch(r"llvm\.(bitreverse|bswap|fshr|fshl|[us]m(?:ax|in))\.i([0-9]+)", callee)
                check(m and int(m[2]) == width, "unsupported intrinsic")
                op = m[1]
            env[inst] = ("v", len(ops), width)
            ops.append((op, width, args, flags))
            inst = self.GetNextInstruction(inst)
        raise ValueError("missing return")


def compile_selected(args, folder):
    data = {row["id"]: row for row in load(args.manifest)}
    groups = defaultdict(list)
    for line in args.ledger.read_text().splitlines():
        row = json.loads(line)
        if row["decision"] == "keep" and row["kind"] == "whole":
            groups[row["project"], row["unit"]].append(row)
    lib = LLVM()
    output = []
    for (project, unit), selected in sorted(groups.items()):
        path = (args.sources/project).resolve()
        flags = ["--sysroot="+os.environ["SYSROOT"]] if os.getenv("SYSROOT") else []
        config = list(data[project]["args"])
        if args.recovery and project == "png":
            config.append("-I../zlib")
        clang = [s for s in CLANG if not (args.recovery and project in ("minimp3", "deflate")
                                        and s == "-femit-all-decls")]
        original = command(["clang-18", *flags, *clang, *config, unit, "-o", "-"], None, path)
        before = opt(original, path, "mem2reg")
        after = opt(before, path, IN_PLACE)
        with lib.read(before) as a, lib.read(after) as b:
            for row in selected:
                lhs = lib.function(a, row["function"])
                rhs = lib.function(b, row["function"])
                check(lhs["inputs"] == rhs["inputs"] and lhs["result"][2] == rhs["result"][2],
                      "signature changed")
                check([len(p["ops"]) for p in (lhs, rhs)] == [row["left_ops"], row["right_ops"]],
                      "instruction count differs from first reader")
                flags = sum(len(op[3]) for side in [lhs, rhs] for op in side["ops"])
                check(flags == row["flags"], "flag count differs from first reader")
                shifts = [sum(op[0] == "lshr" for op in side["ops"]) for side in (lhs, rhs)]
                check(shifts == [row["left_lshr"], row["right_lshr"]], "shift count mismatch")
                output.append({"id": row["id"], "lhs": lhs, "rhs": rhs, "flags": flags})
    lines(folder/"terms.jsonl", output)
    return output

def lean_body(data, prefix, *, counts=None):
    def var(ref):
        tag, idx, width = ref
        if tag == "k":
            return f"{idx}#{width}"
        return (prefix if tag == "v" else "x")+str(idx)

    bindings = []
    conditions = []
    infix = {"add": "+", "mul": "*", "sub": "-", "or": "|||", "and": "&&&", "xor": "^^^"}
    for j, (op, w, refs, flags) in enumerate(data["ops"]):
        args = list(map(var, refs))
        x = args[0]
        y = args[1] if len(args) >= 2 else ""
        z = prefix+str(j)
        if op in infix:
            term = f"{x} {infix[op]} {y}"
        elif op in ("lshr", "ashr", "shl"):
            if refs[1][0] == "k":
                step = str(refs[1][1])
                check(int(step) < w, "out-of-range count")
            else:
                check(counts is not None, "literal shift expected")
                step = f"(BitVec.toNat {y})"
                counts.append(f"BitVec.ult {y} {w}#{w} = true")
            method = {"lshr": "ushiftRight", "ashr": "sshiftRight", "shl": "shiftLeft"}[op]
            term = f"BitVec.{method} {x} {step}"
        elif op in ("trunc", "sext", "zext"):
            cast = {"trunc": "setWidth", "sext": "signExtend", "zext": "zeroExtend"}[op]
            term = f"BitVec.{cast} {w} {x}"
        elif op == "select":
            term = f"if {x} = 1#1 then {y} else {args[2]}"
        elif op == "bswap" or op == "bitreverse":
            chunk = 8 if op == "bswap" else 1
            check(w % chunk == 0, "invalid reversal width")
            term = " ++ ".join(f"(BitVec.extractLsb' {i} {chunk} {x})" for i in range(0, w, chunk))
        elif op in ("fshr", "fshl"):
            if refs[2][0] == "k":
                k = refs[2][1] % w
                shift = w-k if op == "fshl" else k
                term = f"BitVec.extractLsb' {shift} {w} ({x} ++ {y})"
            else:
                check(counts is not None, "variable funnel")
                top, move = (w, "<<<") if op == "fshl" else (0, ">>>")
                term = f"BitVec.extractLsb' {top} {w} (({x} ++ {y}) {move} ({args[2]} % {w}#{w}))"
        elif op in ("eq", "ne"):
            term = f"BitVec.ofBool ({x} {'==' if op == 'eq' else '!='} {y})"
        elif op in ("slt", "ult", "ule", "sle", "sge", "uge", "sgt", "ugt"):
            a, b = (y, x) if op[1] == "g" else (x, y)
            term = f"BitVec.ofBool (BitVec.{op[0]}l{op[2]} {a} {b})"
        elif op in ("umin", "umax", "smin", "smax"):
            a, b = (x, y) if op[1:] == "min" else (y, x)
            term = f"if BitVec.{op[0]}lt {a} {b} then {a} else {b}"
        else:
            raise ValueError("unsupported operation")
        bindings.append(f"    let {z} : BitVec {w} := {term}")
        for flag in flags:
            if flag == "disjoint":
                goal = f"({x} &&& {y}) = 0#{w}"
            elif flag == "nneg":
                goal = f"BitVec.msb {x} = false"
            elif flag == "exact":
                goal = f"BitVec.shiftLeft {z} {step} = {x}"
            elif flag in ("nsw", "nuw") and op == "shl":
                method = "sshiftRight" if flag == "nsw" else "ushiftRight"
                goal = f"BitVec.{method} {z} {step} = {x}"
            elif flag in ("nsw", "nuw") and op in ("add", "sub", "mul"):
                method = ("s" if flag == "nsw" else "u")+op+"Overflow"
                goal = f"BitVec.{method} {x} {y} = false"
            else:
                raise ValueError("unsupported flag")
            conditions.append(goal)
    return bindings, var(data["result"]), conditions


def statement(task):
    name = "whole_"+task["id"]
    params = " ".join(f"(x{i} : BitVec {w})" for i, w in enumerate(task["lhs"]["inputs"]))
    pre, a, ga = lean_body(task["lhs"], "a")
    post, b, gb = lean_body(task["rhs"], "b")
    checks = [f"{a} = {b}", *ga, *gb]
    check(len(checks) == task["flags"]+1, "missing flag")
    return "\n".join(["import Std", "import Std.Tactic.BVDecide",
                      "set_option maxHeartbeats 8000000", "set_option maxRecDepth 8192",
                      f"theorem {name} {params} :", *pre, *post,
                      "    "+" ∧\n    ".join(f"({g})" for g in checks)+" := by",
                      "  bv_decide (config := { timeout := 15, acNf := true })",
                      f"#print axioms {name}", ""])


def algebraic(task):
    # Change only the proof and imports. Congruence is solved first.
    source = statement(task)
    pre = source.split("  bv_decide (config", 1)[0]
    theory = ("  dsimp only\n"
              "  try simp only [BitVec.mul_comm, BitVec.add_assoc, MBA.Range.signBytes,\n"
              "     MBA.Range.highHalves, eq_self, true_and, and_true]\n"
              "  all_goals try ac_rfl\n")
    products = set()
    for key in ("lhs", "rhs"):
        for op, _, refs, _ in task[key]["ops"]:
            if op == "mul" and all(t == "x" for t, _, _ in refs):
                products.add(tuple(i for _, i, _ in refs))
    for j, (a, b) in enumerate(sorted(products)):
        theory += f"  all_goals try generalize x{a} * x{b} = p{j}\n"
    theory += "  all_goals bv_decide (config := { timeout := 15, acNf := true })\n"
    return ("import Range\n"+pre+theory+source[source.rindex("#print axioms "):])


def audit(job):
    task, folder, advanced = job
    name = "Check"+task["id"]
    body = algebraic(task) if advanced else statement(task)
    (folder/(name+".lean")).write_text(body, encoding="utf8")
    result = dict(id=task["id"], flags=task["flags"], sha256=hashlib.sha256(body.encode()).hexdigest())
    try:
        p = subprocess.run(["lean", "-j1", name+".lean"], cwd=folder, text=True, capture_output=True,
                           timeout=60)
        diagnostic = p.stdout+p.stderr
        success = (not p.returncode and task["id"] in diagnostic and "sorryAx" not in diagnostic
                   and "declaration uses 'sorry'" not in diagnostic)
        result.update(ok=int(success), native=int("._native." in diagnostic))
    except subprocess.TimeoutExpired:
        diagnostic = "60-second timeout"
        result.update(ok=0, native=0)
    (folder/(name+".log")).write_text(diagnostic, encoding="utf8")
    return result


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("manifest", type=Path)
    ap.add_argument("sources", type=Path)
    ap.add_argument("ledger", type=Path)
    ap.add_argument("directory", type=Path)
    ap.add_argument("--recovery", action="store_true")
    ap.add_argument("--retry", type=Path,
                    help="Second proof pass. Supply the first output directory")
    ap.add_argument("--jobs", type=int, default=3)
    opts = ap.parse_args()
    folder = opts.directory.resolve()
    folder.mkdir(parents=True, exist_ok=False)
    if opts.retry:
        prev = opts.retry
        missed = {v["id"] for v in map(json.loads, (prev/"lean.jsonl").read_text().splitlines())
                  if not v["ok"]}
        tasks = [v for v in map(json.loads, (prev/"terms.jsonl").read_text().splitlines())
                 if v["id"] in missed]
        check(len(tasks) == len(missed), "inconsistent retry input")
        for task in tasks:
            old = (prev/("Check"+task["id"]+".lean")).read_text("utf8")
            check(old == statement(task), "the first proof goal has changed")
        bounds = Path(__file__).resolve().parents[2]/"formal/Range.lean"
        (folder/"Range.lean").write_bytes(bounds.read_bytes())
        subprocess.run(["lean", "-o", "Range.olean", "Range.lean"], cwd=folder, check=True)
        os.environ["LEAN_PATH"] = str(folder)
    else:
        tasks = compile_selected(opts, folder)
    with ThreadPoolExecutor(opts.jobs) as pool:
        rows = list(pool.map(audit, ((r, folder, bool(opts.retry)) for r in tasks)))
    lines(folder/"lean.jsonl", rows)
    print("Whole functions", len(rows), "flags", sum(r["flags"] for r in rows),
          "success and native evaluation", Counter((r["ok"], r["native"]) for r in rows))


if __name__ == "__main__":
    main()
