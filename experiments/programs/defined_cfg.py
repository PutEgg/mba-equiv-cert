"""Lower a checked acyclic Flow to a total result plus an explicit validity bit.

Signals are Boolean i1 words. Only a reached, defined branch condition can
activate a successor. All data shifts are totalized before the final domain
marker. LLVM guards become formulae. No poison, undef or freeze constants
are accepted as inputs.
"""
from .ir import lit, need
from .typed import check


class Builder:
    def __init__(self):
        self.ops = []
        self.memo = {}

    def emit(self, code, n, *terms, dest=0):
        key = code, n, terms, dest
        if key not in self.memo:
            self.memo[key] = "%t"+str(len(self.ops))
            self.ops.append([code, n, list(terms), [], dest])
        return self.memo[key]

    def eq(self, w, a, b):
        return "1" if a == b else self.emit("cmp_eq", w, a, b, dest=1)

    def both(self, *bits):
        out = "1"
        for t in dict.fromkeys(bits):
            if t == "0":
                return "0"
            if t != "1":
                out = t if out == "1" else self.emit("and", 1, out, t)
        return out

    def opposite(self, bit):
        return str(1-int(bit)) if bit in ("0", "1") else self.emit("xor", 1, bit, "1")

    def either(self, *items):
        result = "0"
        for t in dict.fromkeys(items):
            if t == "1":
                return t
            if t != "0":
                result = t if result == "0" else self.emit("or", 1, result, t)
        return result

    def mux(self, n, test, a, b):
        if test == "1" or a == b:
            return a
        if test == "0":
            return b
        if n == 1 and (a, b) == ("1", "0"):
            return test
        return self.emit("select", n, test, a, b)

    def flag(self, op, w, args, v, mark):
        get = self.emit
        x = args[0]
        if mark == "nneg":
            return get("cmp_sge", w, x, "0", dest=1)
        y = args[1]
        if mark == "disjoint":
            return self.eq(w, get("and", w, x, y), "0")
        if mark == "exact":
            return self.eq(w, get("shl", w, v, y), x)
        check(mark in ("nsw", "nuw"), "unsupported wrap flag")
        signed = mark == "nsw"
        if op == "shl":
            return self.eq(w, get("ashr" if signed else "lshr", w, v, y), x)
        if op in ("add", "sub"):
            if not signed:
                a, b = (v, x) if op == "add" else (x, y)
                return get("cmp_uge", w, a, b, dest=1)
            # Overflow on signed sum iff result differs in sign from both
            # operands. On difference iff x differs in sign from y and v.
            other = v if op == "add" else x
            crossed = get("and", w, get("xor", w, x, v), get("xor", w, y, other))
            return get("cmp_sge", w, crossed, "0", dest=1)
        need(op == "mul" and w <= 32, "flag_width")

        def extend(t):
            return get("sext" if signed else "zext", w, t, dest=2*w)

        return self.eq(2*w, extend(v), get("mul", 2*w, extend(x), extend(y)))

    def op(self, z, operands):
        values = [x for x, _ in operands]
        ok = [d for _, d in operands]
        if z.op == "select":
            return self.mux(z.w, *values), self.both(ok[0], self.mux(1, values[0], ok[1], ok[2]))
        if z.op in ("shl", "ashr", "lshr") and values[1].startswith("%"):
            valid = self.emit("cmp_ult", z.w, values[1], str(z.w), dest=1)
            ok.append(valid)
            values[1] = self.mux(z.w, valid, values[1], "0")
        elif z.op in ("shl", "ashr", "lshr"):
            # A preceding constant select can expose an overshift.
            if int(values[1]) >= z.w:
                values[1] = "0"
                ok.append("0")
        out = self.emit(z.op, z.w, *values, dest=z.dest)
        ok.extend(self.flag(z.op, z.w, values, out, mark) for mark in z.flags)
        return out, self.both(*ok)


def lower(flow, *, builder=Builder, observe=None, op_limit=256):
    x = builder()
    wires = {s: ("%a"+str(j), "1") for j, (s, _) in enumerate(flow.inputs)}
    arrivals, returns = {}, []

    def operand(s, w):
        return wires[s] if s.startswith("%") else (str(lit(s, w)), "1")

    def join(n, alternatives):
        # Acyclic single-entry execution makes the active edges exclusive.
        # The fallback value is immaterial when this block is unreachable.
        _, (v, ok) = alternatives[-1]
        for path, (u, available) in reversed(alternatives[:-1]):
            v = x.mux(n, path, u, v)
            ok = x.mux(1, path, available, ok)
        return v, ok

    for i, b in enumerate(flow.order):
        edges = arrivals.get(b.name, {})
        here = x.either(*edges.values()) if i else "1"
        if observe is not None:
            observe(here, 1, "1", "1")
        for s, n, choices in b.phi:
            wires[s] = join(n, [(edges[p], operand(v, n)) for v, p in choices])
            if observe is not None:
                observe(here, n, *wires[s])
        for s, z in b.ops:
            wires[s] = x.op(z, [operand(v, n) for v, n in zip(z.args, z.widths(), strict=True)])
            if observe is not None:
                observe(here, z.result, *wires[s])
        k, *args = b.term
        if k == "ret":
            value, valid = operand(args[0], flow.width)
            returns.append((x.both(here, valid), value))
        elif k == "jump":
            arrivals.setdefault(args[0], {})[b.name] = here
        else:
            v, d = operand(args[0], 1)
            for name, test in zip(args[1:], (v, x.opposite(v)), strict=True):
                arrivals.setdefault(name, {})[b.name] = x.both(here, d, test)

    check(returns, "no return")
    value = returns[-1][1]
    for ok, option in reversed(returns[:-1]):
        value = x.mux(flow.width, ok, option, value)
    defined = x.either(*(ok for ok, _ in returns))
    # A terminal one-bit shift by !defined represents the path domain.
    # This marker is part of the query only and never changes the return.
    marker = x.opposite(defined)
    if marker in ("0", "1"):
        marker = x.emit("xor", 1, defined, "1")
    x.emit("lshr", 1, "0", marker)
    need(len(x.ops) <= op_limit, "query_size")
    return dict(widths=[w for _, w in flow.inputs], ops=x.ops, ret=[flow.width, value])
