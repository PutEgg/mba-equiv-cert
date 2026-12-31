"""Read a small, acyclic integer fragment in named, verified LLVM 18 IR.

Reject unknown operations and all memory accesses. Check every branch, phi,
return, and ordinary instruction against a second reading by LLVM's C API.
"""
from collections import defaultdict
import ctypes as C
from dataclasses import dataclass
import re

from .field import verify_context
from .ir import (ASSIGN, BITS, Body, ID, LABEL, RETURN, VAL, lit, need, parse_op, width)
from .typed import check

JUMP = re.compile(rf"br label ({ID})")
BRANCH = re.compile(rf"br i1 ({VAL}), label ({ID}), label ({ID})")
PHI = re.compile(rf"phi i{BITS} (.*)")
INCOMING = re.compile(rf"\[ ({VAL}), ({ID}) \]")


@dataclass
class Block:
    name: str
    phi: list
    ops: list
    term: tuple


@dataclass
class Flow:
    inputs: list
    width: int
    blocks: list
    order: list

    def key(self):
        """Ignore local names, retain block layout, widths, phis and flags."""
        names = {p: ("x", i) for i, (p, _) in enumerate(self.inputs)}
        blocks = {b.name: i for i, b in enumerate(self.blocks)}
        for i, b in enumerate(self.blocks):
            for j, (v, *_) in enumerate(b.phi):
                names[v] = ("phi", i, j)
            for j, (v, _) in enumerate(b.ops):
                names[v] = ("op", i, j)

        def ref(v, n):
            return names[v] if v.startswith("%") else ("k", lit(v, n))

        result = []
        for b in self.blocks:
            phis = [[n, sorted((blocks[p], ref(v, n)) for v, p in values)] for _, n, values in b.phi]
            ops = [[z.op, z.w, [ref(x, w) for x, w in zip(z.args, z.widths(), strict=True)],
                    sorted(z.flags), z.dest] for _, z in b.ops]
            k, *args = b.term
            if k == "ret":
                term = [k, ref(args[0], self.width)]
            elif k == "br":
                term = [k, ref(args.pop(0), 1), *[blocks[p] for p in args]]
            else:
                term = [k, blocks[args[0]]]
            result.append([phis, ops, term])
        return [[n for _, n in self.inputs], self.width, result]

    def dynamic(self):
        return sum(z.op == "lshr" and z.args[1].startswith("%") for b in self.blocks for _, z in b.ops)


def parse(f, *, block_limit=32, line_limit=220):
    _, header, lines = f
    sig = re.search(rf" i{BITS} @[-A-Za-z_.$0-9]+\(([^()]*)\)", header)
    need(sig, "signature")
    n = width(sig[1])
    params = []
    for t in sig[2].split(", ") if sig[2] else []:
        arg = re.fullmatch(rf"i{BITS} (?:(?:noundef|zeroext|signext|inreg) )*({ID})", t)
        need(arg, "signature")
        params.append((arg[2], width(arg[1])))
    need(1 <= len(params) <= 12, "arity")
    need(0 < len(lines) <= line_limit, "size")
    blocks = []
    for line in lines:
        if LABEL.fullmatch(line):
            need(not blocks or blocks[-1].term, "missing_terminator")
            blocks.append(Block("%"+line[:-1], [], [], ()))
            continue
        need(blocks and not blocks[-1].term, "unnamed_block")
        b = blocks[-1]
        if m := RETURN.fullmatch(line):
            need(width(m[1]) == n, "return_width")
            b.term = "ret", m[2]
        elif m := BRANCH.fullmatch(line):
            need(m[2] != m[3], "parallel_edges")
            b.term = ("br", *m.groups())
        elif m := JUMP.fullmatch(line):
            b.term = "jump", m[1]
        else:
            m = ASSIGN.fullmatch(line)
            need(m, "effect_or_metadata")
            dst, rhs = m.groups()
            if ph := PHI.fullmatch(rhs):
                parts = ph[2].split(" ], [ ")
                values = INCOMING.findall(ph[2])
                need(not b.ops and len(parts) == len(values) and
                     ph[2] == ", ".join(f"[ {a}, {p} ]" for a, p in values), "bad_phi")
                b.phi.append((dst, width(ph[1]), values))
            else:
                b.ops.append((dst, parse_op(rhs, runtime=True)))
    need(1 <= len(blocks) <= block_limit and blocks[-1].term, "blocks")
    labels = {b.name for b in blocks}
    need(len(labels) == len(blocks), "duplicate_block")
    pred = defaultdict(set)
    for b in blocks:
        for target in edges(b):
            need(target in labels, "unknown_target")
            pred[target].add(b.name)
    for i, b in enumerate(blocks):
        need(bool(pred[b.name]) == bool(i), "unreachable_or_entry")
        for _, _, values in b.phi:
            need(len(values) == len(pred[b.name]) and {p for _, p in values} == pred[b.name], "phi_origin")
    used, order = set(), []
    while len(order) < len(blocks):
        eligible = [b for b in blocks if b.name not in used and pred[b.name] <= used]
        need(eligible, "cycle")
        for b in eligible:
            used.add(b.name)
            order.append(b)
    return Flow(params, n, blocks, order)


def edges(b):
    return b.term[2:] if b.term[0] == "br" else b.term[1:] if b.term[0] == "jump" else ()


def crosscheck(lib, module, name, flow):
    """Require matching input names, block order, operands and edges."""
    p, u = C.c_void_p, C.c_uint

    def bind(key, result, *args):
        method = getattr(lib.so, "LLVM"+key)
        method.restype, method.argtypes = result, list(args)
        return method

    next_block = bind("GetNextBasicBlock", p, p)
    block_name = bind("GetBasicBlockName", C.c_char_p, p)
    succ = bind("GetSuccessor", p, p, u)
    num_succ = bind("GetNumSuccessors", u, p)
    cond = bind("GetCondition", p, p)
    num_inputs = bind("CountIncoming", u, p)
    incoming = bind("GetIncomingValue", p, p, u)
    predecessor = bind("GetIncomingBlock", p, p, u)
    fn = lib.GetNamedFunction(module, name.encode())
    check(fn and lib.CountParams(fn) == len(flow.inputs), "parameter count")

    def operand(v, t, w):
        check(v and lib.width(v) == w, "value type")
        if t.startswith("%"):
            size = C.c_size_t()
            text = lib.GetValueName2(v, C.byref(size))
            check(text and "%"+text.decode("ascii") == t, "value label")
        else:
            check(lib.IsAConstantInt(v) and lib.ConstIntGetZExtValue(v) == lit(t, w), "constant")

    def block(bb):
        return "%"+block_name(bb).decode("ascii")

    for i, (s, w) in enumerate(flow.inputs):
        operand(lib.GetParam(fn, i), s, w)
    bb = lib.GetFirstBasicBlock(fn)
    for b in flow.blocks:
        check(bb and block(bb) == b.name, "block order")
        inst = lib.GetFirstInstruction(bb)
        for v, n, phi in b.phi:
            check(inst and lib.GetInstructionOpcode(inst) == 44 and num_inputs(inst) == len(phi),
                  "phi node")
            operand(inst, v, n)
            for j, (x, pred) in enumerate(phi):
                operand(incoming(inst, j), x, n)
                check(block(predecessor(inst, j)) == pred, "incoming edge")
            inst = lib.GetNextInstruction(inst)
        for v, z in b.ops:
            operand(inst, v, z.result)
            inst = lib.GetNextInstruction(inst)
        check(inst and not lib.GetNextInstruction(inst), "terminator")
        if b.term[0] == "ret":
            check(lib.GetInstructionOpcode(inst) == 1 and lib.GetNumOperands(inst) == 1, "return")
            operand(lib.GetOperand(inst, 0), b.term[1], flow.width)
        else:
            check(lib.GetInstructionOpcode(inst) == 2 and num_succ(inst) == len(edges(b)), "branch")
            if b.term[0] == "br":
                operand(cond(inst), b.term[1], 1)
            for j, label in enumerate(edges(b)):
                check(block(succ(inst, j)) == label, "successor order")
        bb = next_block(bb)
    check(not bb, "unmatched blocks")
    ops = [entry for b in flow.blocks for entry in b.ops]
    verify_context(lib, module, name, Body(flow.inputs, ops, (flow.width, "0")))
