"""Translate the admitted scalar IR to total words and separate flag obligations."""
from dataclasses import replace
from .ir import BINARY, Body, Skip, lit, need


def mask(n):
    return (1 << n)-1


def expr(a, op, b):
    if len(a)+len(b) > 30000:
        raise Skip("expansion")
    return f"({a}{op}{b})"


def invert(x):
    return "(~"+x+")"


def reduce_or(terms):
    while len(terms) > 1:
        terms = [expr(terms[i], "|", terms[i+1]) if i+1 < len(terms) else terms[i]
                 for i in range(0, len(terms), 2)]
    return terms[0]


def combined_width(a, b):
    n = max(a.maxwidth(), b.maxwidth())
    for unit in (a, b):
        for _, z in unit.ops:
            if z.op == "mul" and z.flags:
                need(z.w <= 32, "wide_product_flag")
                n = max(n, 2*z.w)
    return n


def lower(b, w):
    def crop(s, n):
        return s if n == w else expr(s, "&", str(mask(n)))

    def top(s, n):
        return expr(expr(s, ">>", str(n-1)), "&", "1")

    def signed(s, n):
        sign = str(1 << (n-1))
        return expr(expr(s, "^", sign), "-", sign)

    def borrow(a, d, diff):
        return expr(expr(invert(a), "&", d), "|", expr(invert(expr(a, "^", d)), "&", diff))

    def compare(pred, a, d, n):
        if pred in ("eq", "ne"):
            delta = expr(a, "^", d)
            ne = top(expr(delta, "|", "(-"+delta+")"), n)
            return ne if pred == "ne" else expr(ne, "^", "1")
        if pred[0] == "s":
            sign = str(1 << (n-1))
            a, d = expr(a, "^", sign), expr(d, "^", sign)
        if pred[1:] in ("gt", "le"):
            a, d = d, a
        lt = top(borrow(a, d, expr(a, "-", d)), n)
        return expr(lt, "^", "1") if pred[2] == "e" else lt

    def choose(c, x, y):
        return expr(y, "^", expr("(-"+c+")", "&", expr(x, "^", y)))

    env = {p: (n, crop("x"+str(i), n)) for i, (p, n) in enumerate(b.params)}

    def get(v, n):
        if v.startswith("%"):
            need(v in env and env[v][0] == n, "unexpected_live_in")
            return env[v][1]
        return str(lit(v, n))

    conditions = []
    for name, z in b.ops:
        op, n = z.op, z.w
        xs = [get(v, k) for v, k in zip(z.args, z.widths(), strict=True)]
        a, d = xs[0], xs[1] if len(xs) > 1 else ""
        if op == "ashr":
            sign, k = 1 << (n-1), int(d)
            out = expr(expr(expr(a, "^", str(sign)), ">>", d), "-", str(sign >> k))
        elif op in BINARY:
            out = expr(a, BINARY[op], d)
        elif op in ("trunc", "zext"):
            out = a
        elif op == "sext":
            out = signed(a, n)
        elif op.startswith("cmp_"):
            out = compare(op[4:], a, d, n)
        elif op == "select":
            out = choose(*xs)
        elif op in ("umax", "umin", "smax", "smin"):
            cond = compare(op[0]+("gt" if op[1:] == "max" else "lt"), a, d, n)
            out = choose(cond, a, d)
        elif op in ("bitreverse", "bswap"):
            size = 1 if op == "bitreverse" else 8
            need(n % size == 0, "chunk")
            out = reduce_or([expr(expr(expr(a, ">>", str(i)), "&", str(mask(size))),
                                  "<<", str(n-size-i)) for i in range(0, n, size)])
        elif op in ("fshl", "fshr"):
            k = int(xs[2]) % n
            l = k if op == "fshl" else n-k
            out = a if l == 0 else d if l == n else expr(
                expr(a, "<<", str(l)), "|", expr(d, ">>", str(n-l)))
        else:
            raise Skip("lower_op")
        if z.result < w and op not in ("and", "or", "xor", "lshr", "zext", "bitreverse",
                                       "bswap", "select", "umax", "umin", "smax", "smin") \
                and not op.startswith("cmp_"):
            out = crop(out, z.result)
        need(name not in env, "redefinition")
        env[name] = (z.result, out)
        for flag in z.flags:
            if flag == "nneg":
                bad = top(a, n)
            elif flag == "disjoint":
                bad = expr(a, "&", d)
            elif flag == "exact":
                bad = expr(a, "&", str(mask(int(d))))
            elif op == "shl":
                k = int(d)
                upper = str(mask(n) ^ mask(n-k))
                diff = a if flag == "nuw" else expr(a, "^", expr(a, "<<", "1"))
                bad = expr(diff, "&", upper)
            elif op == "mul":
                need(w >= 2*n, "flag_width")
                if flag == "nuw":
                    bad = expr(expr(a, "*", d), ">>", str(n))
                else:
                    bad = expr(expr(signed(a, n), "*", signed(d, n)), "^", signed(out, n))
            elif op in ("add", "sub"):
                if flag == "nsw":
                    x = expr(a, "^", out)
                    y = expr(d, "^", a if op == "sub" else out)
                    bad = top(expr(x, "&", y), n)
                elif op == "add":
                    carry = expr(expr(a, "&", d), "|", expr(expr(a, "|", d), "&", invert(out)))
                    bad = top(carry, n)
                else:
                    bad = top(borrow(a, d, out), n)
            else:
                raise Skip("flag")
            conditions.append((op+"."+flag, bad))
    return get(b.ret[1], b.ret[0]), conditions


def mutate(b):
    for i, (name, z) in enumerate(b.ops):
        if z.op == "lshr" and z.w > 1:
            k = (lit(z.args[1], z.w)+1) % z.w
            new = replace(z, args=(z.args[0], str(k)))
            return Body(b.params, b.ops[:i]+[(name, new)]+b.ops[i+1:], b.ret)
    return None


def concrete(body, point):
    """Independent IR-level evaluator using Python signed integers for overflow and shifts."""
    env = {p: (point[i] % (2**n)) for i, (p, n) in enumerate(body.params)}

    def get(v, n):
        return env[v] if v.startswith("%") else lit(v, n)

    def sint(a, n):
        return a - (2**n if a >= 2**(n-1) else 0)

    violations = []
    for name, z in body.ops:
        n, op = z.w, z.op
        vals = [get(v, k) for v, k in zip(z.args, z.widths(), strict=True)]
        x = vals[0]
        y = vals[1] if len(vals) > 1 else 0
        s, t = sint(x, n), sint(y, n)
        total = 0
        if op in ("add", "sub", "mul", "shl"):
            def arithmetic(a, b):
                if op == "shl":
                    return a * (2**y)
                if op == "mul":
                    return a*b
                return a+b if op == "add" else a-b
            r, total = arithmetic(x, y), arithmetic(s, t)
        elif op == "lshr":
            r = x // (2**y)
        elif op == "ashr":
            r = s // (2**y)
        elif op in ("and", "or", "xor"):
            r = {"and": x & y, "or": x | y, "xor": x ^ y}[op]
        elif op in ("trunc", "sext", "zext"):
            r = s if op == "sext" else x
        elif op.startswith("cmp_"):
            pred = op[4:]
            a, b = (s, t) if pred.startswith("s") else (x, y)
            r = int({"eq": a == b, "ne": a != b, "lt": a < b, "gt": a > b, "ge": a >= b,
                     "le": a <= b}[pred[-2:]])
        elif op == "select":
            r = vals[1] if x else vals[2]
        elif op in ("umax", "umin", "smax", "smin"):
            r = (max if op[1:] == "max" else min)((s, t) if op[0] == "s" else (x, y))
        elif op == "bswap":
            r = int.from_bytes(x.to_bytes(n//8, "big"), "little")
        elif op == "bitreverse":
            r = int(format(x, f"0{n}b")[::-1], 2)
        elif op in ("fshl", "fshr"):
            joint, h = (x << n) + y, vals[2] % n
            r = (joint << h) >> n if op == "fshl" else joint >> h
        else:
            raise Skip("concrete_op")
        for flag in z.flags:
            violations.append({"nsw": not -(2**(n-1)) <= total < 2**(n-1),
                               "nuw": not 0 <= r < 2**n, "disjoint": bool(x & y),
                               "exact": (x % (2**y) != 0) if op in ("ashr", "lshr") else False,
                               "nneg": s < 0}[flag])
        env[name] = r % (2**z.result)
    return get(body.ret[1], body.ret[0]), violations
