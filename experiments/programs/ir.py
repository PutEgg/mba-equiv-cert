"""Read a conservative subset of verified, clang/opt-18 printed LLVM IR.

Unknown instructions are never interpreted as arithmetic. A slice may name
their results as free inputs. A whole-function match rejects them outright.
"""
from dataclasses import dataclass
from pathlib import PurePosixPath
import re


class Skip(ValueError):
    pass


BINARY = {"add": "+", "sub": "-", "mul": "*", "and": "&", "or": "|",
          "xor": "^", "shl": "<<", "lshr": ">>", "ashr": "ashr"}
ALLOWED = {"add": {"nsw", "nuw"}, "sub": {"nsw", "nuw"}, "mul": {"nsw", "nuw"},
           "or": {"disjoint"}, "shl": {"nuw", "nsw"}, "lshr": {"exact"}, "ashr": {"exact"}}
ID = r"%[-A-Za-z$._0-9]+"
VAL = rf"(?:{ID}|-?[0-9]+|true|false)"
BITS = r"([1-9][0-9]?)"
BIN = re.compile(rf"({'|'.join(BINARY)}) ((?:(?:nuw|nsw|exact|disjoint) )*)i{BITS} ({VAL}), ({VAL})")
CAST = re.compile(rf"(trunc|sext|zext) (nneg )?i{BITS} ({VAL}) to i{BITS}")
ICMP = re.compile(rf"icmp (eq|ne|[us][gl][et]) i{BITS} ({VAL}), ({VAL})")
SELECT = re.compile(rf"select i1 ({VAL}), i{BITS} ({VAL}), i\2 ({VAL})")
CALL = re.compile(rf"(?:tail )?call i{BITS} @llvm\.(bswap|bitreverse|fsh[lr]|[su]m(?:in|ax))\.i\1\((.*)\)")
ASSIGN = re.compile(rf"({ID}) = (.*)")
LABEL = re.compile(r"[-A-Za-z$._0-9]+:")
RETURN = re.compile(rf"ret i{BITS} ({VAL})")


def need(condition, why):
    if not condition:
        raise Skip(why)


def lit(v, w):
    need(not v.startswith("%"), "nonliteral")
    return int({"true": "1", "false": "0"}.get(v, v)) % (1 << w)


def width(x):
    n = int(x)
    need(1 <= n <= 64, "width")
    return n


@dataclass(frozen=True)
class Inst:
    op: str
    w: int
    args: tuple
    flags: tuple = ()
    dest: int = 0

    @property
    def result(self):
        return self.dest or self.w

    def widths(self):
        return (1, self.w, self.w) if self.op == "select" else (self.w,)*len(self.args)


def parse_op(text, simple=False, *, runtime=False):
    match = BIN.fullmatch(text)
    if match:
        op, flags, size, x, y = match.groups()
        w = width(size)
        flags = tuple(flags.split())
        need(set(flags) <= ALLOWED.get(op, set()), "unknown_flags")
        if op in ("shl", "lshr", "ashr"):
            if y.startswith("%"):
                need(runtime, "variable_shift")
            else:
                need(lit(y, w) < w, "overshift")
        return Inst(op, w, (x, y), flags)
    need(not simple, "outside")
    if (match := CAST.fullmatch(text)):
        op, flag, n, x, m = match.groups()
        need(not flag or op == "zext", "unknown_flags")
        return Inst(op, width(n), (x,), ("nneg",) if flag else (), width(m))
    if (match := ICMP.fullmatch(text)):
        op, n, x, y = match.groups()
        return Inst("cmp_"+op, width(n), (x, y), (), 1)
    if (match := SELECT.fullmatch(text)):
        c, n, x, y = match.groups()
        return Inst("select", width(n), (c, x, y))
    if (match := CALL.fullmatch(text)):
        n, op, operands = match.groups()
        args = []
        for arg in operands.split(", "):
            m = re.fullmatch(rf"i{n} ({VAL})", arg)
            need(m, "intrinsic_argument")
            args.append(m[1])
        need(len(args) == (3 if op.startswith("fsh") else
                           1 if op in ("bswap", "bitreverse") else 2), "intrinsic_arity")
        if op.startswith("fsh"):
            need(runtime or not args[-1].startswith("%"), "variable_funnel")
        return Inst(op, width(n), tuple(args))
    raise Skip("unsupported_op")


def functions(text):
    """Names of defined functions and their original source positions."""
    files = dict(re.findall(r'^!(\d+) = !DIFile\(filename: "([^"]+)"', text, re.M))
    defs = {i: (files.get(f, ""), int(line)) for i, f, line in
            re.findall(r"^!(\d+) = (?:distinct )?!DISubprogram\(.*?file: !(\d+), line: (\d+)", text, re.M)}
    out = {}
    for match in re.finditer(r"^(define [^\n]+?) \{\n(.*?)^\}", text, re.M | re.S):
        info, body = match.groups()
        dbg = re.search(r"!dbg !([0-9]+)", info)
        origin = defs.get(dbg[1], ("", 0)) if dbg else ("", 0)
        name = re.search(r"@([-A-Za-z_$0-9.]+)\(", info)
        key = name[1] if name else "#" + str(len(out))
        need(key not in out, "duplicate_function")
        instrs = []
        for line in body.splitlines():
            line = line.split(";", 1)[0].strip()
            if line:
                instrs.append(re.sub(r", !dbg ![0-9]+$", "", line))
        out[key] = (origin, info, instrs)
    need(len(out) == len(re.findall("^define ", text, re.M)), "function_split")
    return out


def project_source(name, origin, pilot=False):
    p = PurePosixPath(origin[0])
    return (bool(origin[0]) and not p.is_absolute() and ".." not in p.parts
            and not name.startswith("#") and (pilot or "stb" not in (str(p)+"/"+name).lower()))


@dataclass
class Body:
    params: list
    ops: list
    ret: tuple

    def signature(self):
        return tuple(n for _, n in self.params), self.ret[0]

    def maxwidth(self):
        return max([8, self.ret[0]] + [n for _, n in self.params]
                   + [max(op.w, op.result) for _, op in self.ops])

    def canonical(self, commute=False):
        """SSA-shape fingerprint ignoring names, flags, and dead definitions."""
        import hashlib
        vals = {p: "x"+str(i) for i, (p, _) in enumerate(self.params)}

        def value(x, n):
            return vals[x] if x.startswith("%") else str(lit(x, n))

        for name, z in self.ops:
            xs = [value(x, k) for x, k in zip(z.args, z.widths(), strict=True)]
            if commute and z.op in ("add", "mul", "or", "xor", "and", "cmp_eq", "cmp_ne"):
                xs.sort()
            vals[name] = hashlib.sha256(repr((z.op, z.w, z.result, xs)).encode()).hexdigest()
        return repr((self.signature(), value(self.ret[1], self.ret[0])))


def complete(f, *, runtime=False):
    _, header, instructions = f
    sig = re.search(rf" i{BITS} @[-A-Za-z_.$0-9]+\(([^()]*)\)", header)
    need(sig, "signature")
    ret, raw = sig.groups()
    params = []
    for part in raw.split(", ") if raw else []:
        p = re.fullmatch(rf"i{BITS} (?:(?:noundef|zeroext|signext|inreg) )*({ID})", part)
        need(p, "signature")
        params.append((p[2], width(p[1])))
    need(1 <= len(params) <= 12, "arity")
    need(instructions, "empty")
    body = instructions[1:] if LABEL.fullmatch(instructions[0]) else instructions
    need(not any(LABEL.fullmatch(s) for s in body), "control")
    end = RETURN.fullmatch(body[-1])
    need(end and end[1] == ret, "return")
    ops = []
    for line in body[:-1]:
        match = ASSIGN.fullmatch(line)
        need(match, "effect_or_control")
        name, rhs = match.groups()
        ops.append((name, parse_op(rhs, runtime=runtime)))
    need(len(ops) <= 80, "size")
    return Body(params, ops, (width(ret), end[2]))


def segments(insts):
    block = []
    for line in insts:
        if LABEL.fullmatch(line):
            if block:
                yield block
            block = []
        else:
            block.append(line)
    if block:
        yield block


def slices(insts, counts):
    """Maximal same-block, same-width pure operator cones. Preserve all failures."""
    for idx, block in enumerate(segments(insts)):
        pool = {}
        for line in block:
            match = ASSIGN.fullmatch(line)
            if match and match[2].partition(" ")[0] in BINARY:
                counts["binary_instructions"] += 1
                try:
                    z = parse_op(match[2], True)
                    need(z.w in (8, 16, 32, 64), "width")
                    pool[match[1]] = z
                except Skip as e:
                    counts["boundary_"+str(e)] += 1
        used = {x for z in pool.values() for x in z.args if x in pool}
        for root, op in pool.items():
            if root in used:
                continue
            counts["roots"] += 1
            deps, args, todo = set(), {}, [root]
            while todo and len(deps) <= 40:
                v = todo.pop()
                if v in deps or not v.startswith("%"):
                    continue
                if v in pool:
                    deps.add(v)
                    todo.extend(reversed(pool[v].args))
                else:
                    args[v] = op.w
            if not 2 <= len(deps) <= 40:
                counts["root_single" if len(deps) == 1 else "root_large"] += 1
                continue
            if not 1 <= len(args) <= 8:
                counts["root_arity"] += 1
                continue
            # The cloned slice contains total arithmetic, with no flag assumptions.
            seq = [(name, Inst(z.op, z.w, z.args)) for name, z in pool.items() if name in deps]
            yield idx, root, Body(list(args.items()), seq, (op.w, root)), sum(
                len(pool[v].flags) for v in deps)


def clone(b, name):
    """One fresh external LLVM function, with inputs named by first occurrence."""
    values = {p: "%a"+str(i) for i, (p, n) in enumerate(b.params)}
    ret = b.ret[0]
    params = ", ".join(f"i{n} {values[p]}" for p, n in b.params)
    lines = [f"define i{ret} @{name}({params}) {{", "entry:"]
    for i, (t, z) in enumerate(b.ops):
        need(z.op in BINARY and z.w == ret and not z.flags, "clone")
        args = ", ".join(values[a] if a.startswith("%") else a for a in z.args)
        values[t] = f"%t{i}"
        lines.append(f"  %t{i} = {z.op} i{ret} {args}")
    lines.extend([f"  ret i{ret} {values[b.ret[1]]}", "}"])
    return "\n".join(lines)+"\n"
