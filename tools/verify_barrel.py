#!/usr/bin/env python3
"""Independent typed replay of a full-domain shift equality or a valid witness."""
from functools import lru_cache
import json
import re
import sys


class Limit(Exception):
    pass


def require(x):
    if not x:
        raise ValueError("invalid barrel request")


def bits(n):
    require(type(n) is int and 1 <= n <= 64)
    return n


def numeral(s, n):
    require(type(s) is str and len(s) <= 20 and re.fullmatch(r"(?:0|[1-9][0-9]*)", s))
    v = int(s)
    require(v < 1 << n)
    return v


def constant(n, x):
    return tuple((x >> i) & 1 for i in range(n))


class Diagram:
    """LSB-to-MSB words. ROBDD labels are positions in a proposed variable order."""
    def __init__(self, order):
        self.order = order
        self.nodes = [(len(order), 0, 0), (len(order), 1, 1)]
        self.unique = {}
        self.ite = lru_cache(maxsize=400000)(self._ite)

    def intern(self, v, l, h):
        if l == h:
            return l
        key = v, l, h
        if key not in self.unique:
            if len(self.nodes) >= 220000:
                raise Limit
            self.unique[key] = len(self.nodes)
            self.nodes.append(key)
        return self.unique[key]

    def _ite(self, x, y, z):
        if not x or y == z:
            return z
        if x == 1:
            return y
        if y == 1 and not z:
            return x
        top = min(self.nodes[t][0] for t in (x, y, z))

        def descend(b):
            return self.ite(*(self.nodes[t][b] if self.nodes[t][0] == top else t
                              for t in (x, y, z)))
        return self.intern(top, descend(1), descend(2))

    def witness(self, node, widths):
        out = [0]*len(widths)
        while node > 1:
            u, left, right = self.nodes[node]
            i, j = self.order[u]
            if left:
                node = left
            else:
                out[i] |= 1 << j
                node = right
        require(node == 1)
        return list(map(str, out))

    def inv(self, x):
        return self.ite(x, 0, 1)

    def xor(self, x, y):
        return self.ite(x, self.inv(y), y)

    def both(self, x, y):
        return self.ite(x, y, 0)

    def every(self, seq):
        result = 1
        for x in seq:
            result = self.both(result, x)
        return result

    def choose(self, c, x, y):
        return tuple(self.ite(c, i, j) for i, j in zip(x, y, strict=True))

    def equal(self, x, y):
        return self.every(self.inv(self.xor(i, j)) for i, j in zip(x, y, strict=True))

    def lt(self, x, y, signed=False):
        r = 0
        for i, j in zip(x, y, strict=True):
            r = self.ite(self.xor(i, j), j, r)
        return self.xor(r, self.xor(x[-1], y[-1])) if signed else r

    def add(self, x, y, minus=False):
        r, carry = [], int(minus)
        for a, b in zip(x, y, strict=True):
            if minus:
                b = self.inv(b)
            diff = self.xor(a, b)
            r.append(self.xor(diff, carry))
            carry = self.ite(diff, carry, a)
        return tuple(r)

    def arithmetic(self, op, x, y):
        if op != "mul":
            return self.add(x, y, op == "sub")
        n = len(x)
        acc = (0,)*n
        if sum(i == 0 for i in x) > sum(i == 0 for i in y):
            x, y = y, x
        for k, bit in enumerate(y):
            if bit:
                acc = self.add(acc, (0,)*k+tuple(self.both(bit, v) for v in x[:n-k]))
        return acc

    def shift(self, op, x, count):
        n = len(x)
        for i, bit in enumerate(count):
            if bit:
                d = min(n, 1 << i)
                if op == "shl":
                    step = (0,)*d+x[:n-d]
                else:
                    step = x[d:]+(x[-1] if op == "ashr" else 0,)*d
                x = self.choose(bit, step, x)
        return x

    def funnel(self, op, x, y, count):
        n = len(x)
        # Restoring reduction for widths that need not be powers of two.
        p = n.bit_length()+1
        rem, divisor = (0,)*p, constant(p, n)
        for b in reversed(count):
            trial = (b,)+rem[:-1]
            rem = self.choose(self.lt(trial, divisor), trial, self.add(trial, divisor, True))
        if op == "fshl":
            return self.shift("shl", y+x, rem)[n:]
        return self.shift("lshr", y+x, rem)[:n]


class Narrow(Diagram):
    """execute checks the *full* count independently of the result.
    Each shift used to check a flag acts on at least the source width.
    Also safe for funnel remainders, always smaller than the data width.
    """
    def shift(self,op,x,count):
        return super().shift(op,x,count[:(len(x)-1).bit_length()])


COMPARE = {"cmp_"+k for k in ("eq", "ne", "ult", "ugt", "ule", "uge", "slt", "sgt", "sle", "sge")}
ARITH = {"add", "sub", "mul"}
CAST = {"trunc", "sext", "zext"}
SHIFT = {"shl", "ashr", "lshr"}
OPTION = {**{k: {"nsw", "nuw"} for k in ARITH | {"shl"}}, "zext": {"nneg"},
          "lshr": {"exact"}, "ashr": {"exact"}, "or": {"disjoint"}}


def execute(d, program, inputs, history=None, *, max_ops=256, fold_back=False):
    """Interpret every instruction and collect unconditional flag checks."""
    require(type(program) is dict and set(program) == {"widths", "ops", "ret"})
    require(type(program["ops"]) is list and len(program["ops"]) <= max_ops)
    env = {"%a"+str(i): x for i, x in enumerate(inputs)}
    valid, flags = [], []

    def get(t, n):
        require(type(t) is str)
        if t in env:
            require(len(env[t]) == n)
            return env[t]
        return constant(n, numeral(t, n))

    def extend(x, w, s):
        return x[:w]+(x[-1] if s else 0,)*max(0, w-len(x))

    for k, item in enumerate(program["ops"]):
        require(type(item) is list and len(item) == 5)
        op, n, operands, fs, dest = item
        bits(n)
        require(type(op) is str and type(operands) is list and type(dest) is int)
        require(type(fs) is list and len(set(fs)) == len(fs) and set(fs) <= OPTION.get(op, set()))
        arity = (1 if op in CAST | {"bswap", "bitreverse"} else
                 3 if op in ("fshl", "fshr", "select") else 2)
        require(len(operands) == arity)
        xs = [get(t, 1 if op == "select" and j == 0 else n) for j, t in enumerate(operands)]
        x, y = xs[0], xs[1] if arity >= 2 else ()
        if op in CAST:
            bits(dest)
            require(n > dest if op == "trunc" else n < dest)
            out = extend(x, dest, op == "sext")
        elif op in COMPARE:
            require(dest == 1)
            pred = op[4:]
            if pred in ("eq", "ne"):
                v = d.equal(x, y)
                out = (d.inv(v) if pred == "ne" else v,)
            else:
                a, b = (x, y) if pred[1:] in ("lt", "ge") else (y, x)
                v = d.lt(a, b, pred[0] == "s")
                out = (d.inv(v) if pred[2] == "e" else v,)
        else:
            require(not dest)
            if op in ARITH:
                out = d.arithmetic(op, x, y)
            elif op in ("and", "xor", "or"):
                f = {"and": d.both, "xor": d.xor, "or": lambda a, b: d.ite(a, 1, b)}[op]
                out = tuple(map(f, x, y))
            elif op in SHIFT:
                valid.append(d.lt(y, constant(n, n)))
                prev=program["ops"][k-1] if k and fold_back else None
                if (prev and op=="shl" and operands[0]=="%t"+str(k-1) and
                        prev[0] in ("lshr","ashr") and prev[2][1]==operands[1]):
                    # For a legal shared count, the fill bits all disappear.
                    # Keep *both* original count and instruction flag checks.
                    raw=get(prev[2][0],n)
                    mask=d.shift("shl",(1,)*n,y)
                    out=tuple(d.both(m,b) for m,b in zip(mask,raw,strict=True))
                else:
                    out = d.shift(op, x, y)
            elif op in ("fshl", "fshr"):
                out = d.funnel(op, x, y, xs[2])
            elif op == "select":
                out = d.choose(x[0], y, xs[2])
            elif op in ("umin", "umax", "smin", "smax"):
                a, b = (x, y) if op[1:] == "min" else (y, x)
                out = d.choose(d.lt(x, y, op[0] == "s"), a, b)
            elif op in ("bswap", "bitreverse"):
                stride = 1 if op == "bitreverse" else 8
                require(n % stride == 0)
                out = tuple(bit for i in range(n-stride, -1, -stride) for bit in x[i:i+stride])
            else:
                raise ValueError("opcode")
        require(len(out) == (dest or n))
        for mark in fs:
            if mark == "nneg":
                c = d.inv(x[-1])
            elif mark == "exact":
                c = d.equal(d.shift("shl", out, y), x)
            elif mark == "disjoint":
                c = d.every(d.inv(d.both(i, j)) for i, j in zip(x, y, strict=True))
            elif op == "shl":
                rev = "ashr" if mark == "nsw" else "lshr"
                c = d.equal(d.shift(rev, out, y), x)
            else:
                s = mark == "nsw"
                a, b = extend(x, 2*n, s), extend(y, 2*n, s)
                c = d.equal(d.arithmetic(op, a, b), extend(out, 2*n, s))
            flags.append(c)
        env["%t"+str(k)] = out
        if history is not None:
            history.append(out)
    require(type(program["ret"]) is list and len(program["ret"]) == 2)
    n, t = program["ret"]
    return get(t, bits(n)), d.every(valid), d.every(flags)


def check_inputs(left, right):
    for p in left, right:
        ns = p["widths"]
        require(type(ns) is list and 1 <= len(ns) <= 12)
        for n in ns:
            bits(n)
    require(left["widths"] == right["widths"])
    return left["widths"]


def diagram(left, right, order, point=None, *, fixed=0, split=0, guarded=False, short=False):
    ns = check_inputs(left, right)
    if point is None:
        require(type(order) is list and len(order) == sum(ns))
        require(all(type(t) is list and len(t) == 2 and all(type(i) is int for i in t) for t in order))
        require(sorted(order) == [[i, j] for i, n in enumerate(ns) for j in range(n)])
        d = Narrow(order) if short else Diagram(order)
        require(type(split) is int and 0 <= split <= min(6, len(order)))
        require(0 <= fixed < (1 << split))
        v = {tuple(t): ((fixed >> i) & 1 if i < split else d.intern(i, 0, 1))
             for i, t in enumerate(order)}
        inputs = [tuple(v[i, j] for j in range(n)) for i, n in enumerate(ns)]
    else:
        require(type(point) is list and len(point) == len(ns))
        d = Diagram([])
        inputs = [constant(n, numeral(t, n)) for n, t in zip(ns, point, strict=True)]
    u, src, g = execute(d, left, inputs)
    v, dst, h = execute(d, right, inputs)
    require(len(u) == len(v))
    ok = d.every([dst, g, h])
    if guarded:
        # Force both returns to zero off the source domain before forming
        # equality. Keep the entire safety obligation on the original domain.
        u = d.choose(src, u, (0,)*len(u))
        v = d.choose(src, v, (0,)*len(v))
    difference = d.every([src, ok, d.inv(d.equal(u, v))])
    unsafe = d.both(src, d.inv(ok))
    return d, src, unsafe, difference


def verify(left, right, proof):
    try:
        if type(proof) is not dict:
            return False
        short = set(proof) == {"order", "split", "guarded", "short"} and proof["short"] is True
        guarded = (short or set(proof) == {"order", "split", "guarded"}) and proof["guarded"] is True
        if set(proof) == {"order", "split"} or guarded:
            n = proof["split"]
            require(type(n) is int and 0 <= n <= 6)
            live = False
            for fixed in range(1 << n):
                d, some, fail, unequal = diagram(left, right, proof["order"], fixed=fixed, split=n, guarded=guarded, short=short)
                d.ite.cache_clear()
                del d.ite
                if fail or unequal:
                    return False
                live |= bool(some)
            return live
        if set(proof) == {"point"}:
            _, _, _, result = diagram(left, right, [], proof["point"])
            return result == 1
    except (IndexError, KeyError, TypeError, ValueError, OverflowError, Limit, RecursionError):
        return False
    return False


if __name__ == "__main__":
    sys.setrecursionlimit(10000)
    for line in sys.stdin:
        try:
            v = json.loads(line)
            good = (type(v) is dict and set(v) == {"left", "right", "proof"}
                    and verify(v["left"], v["right"], v["proof"]))
        except Exception:
            good = False
        print("VERIFIED" if good else "REJECTED", flush=True)
