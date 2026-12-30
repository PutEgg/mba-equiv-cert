"""Small front end for the searcher. The consumers have their own parsers."""
import ast
import re

BINARY = {ast.Add: "+", ast.Sub: "-", ast.Mult: "*", ast.BitAnd: "&",
          ast.BitOr: "|", ast.BitXor: "^", ast.LShift: "<<", ast.RShift: ">>",
          ast.Pow: "**"}
WORD = re.compile(r"[a-zA-Z_][a-zA-Z_0-9]*\Z", re.ASCII)
# No Python syntax outside the grammar (including underscores in literals).
LEX = re.compile(r"0[xX][0-9A-Fa-f]{1,64}|0(?![0-9])|[1-9][0-9]{0,77}|"
                 r"[A-Za-z_]\w{0,63}|[ \t\n\r]+|<<|>>|\*\*|[-+*()~&|^]", re.ASCII)


class Limit(Exception):
    """Unproved after hitting a construction bound."""


def parse(s, w):
    if type(w) is not int or not 1 <= w <= 64:
        raise ValueError("width must be in 1..64")
    if type(s) is not str or not 0 < len(s) <= 32768 or not s.isascii():
        raise ValueError("expected a short ASCII expression")
    fields = LEX.findall(s)
    if "".join(fields) != s or len(fields) > 16384:
        raise ValueError("tokenization failed")
    try:
        a = ast.parse(" ".join(t for t in fields if not t.isspace()), mode="eval")
    except (SyntaxError, RecursionError) as exc:
        raise ValueError("invalid expression") from exc
    count = 0

    def tree(t, depth=0):
        nonlocal count
        count += 1
        if depth > 96 or count > 8192:
            raise ValueError("too deep or large")
        if isinstance(t, ast.Constant) and type(t.value) is int and 0 <= t.value < 1 << 256:
            return ("n", t.value)
        if isinstance(t, ast.Name) and WORD.fullmatch(t.id):
            return ("v", t.id)
        if isinstance(t, ast.UnaryOp) and type(t.op) in (ast.Invert, ast.USub):
            return ("~" if isinstance(t.op, ast.Invert) else "neg", tree(t.operand, depth+1))
        if isinstance(t, ast.BinOp) and type(t.op) in BINARY:
            op = BINARY[type(t.op)]
            l, r = tree(t.left, depth+1), tree(t.right, depth+1)
            if op in ("<<", ">>", "**"):
                ceiling = 16 if op == "**" else (1 << w)-1
                if r[0] != "n" or r[1] > ceiling:
                    raise ValueError("out of range or nonliteral count")
            return (op, l, r)
        raise ValueError("unsupported syntax")
    return tree(a.body)


def subterms(t):
    result = set()

    def visit(z):
        if z not in result:
            result.add(z)
            if z[0] not in ("v", "n"):
                for child in z[1:]:
                    visit(child)
    visit(t)
    return result


def inputs(pair):
    return sorted({z[1] for t in pair for z in subterms(t) if z[0] == "v"})


def shared(pair):
    return {z for z in subterms(pair[0]) & subterms(pair[1]) if z[0] not in ("n", "v")}


def evaluate(t, env, w):
    mask = (1 << w)-1

    def rec(u):
        op = u[0]
        if op == "n":
            return u[1] & mask
        if op == "v":
            return env[u[1]] & mask
        x = rec(u[1])
        if op == "~":
            return mask ^ x
        if op == "neg":
            return -x & mask
        if op == "**":
            return pow(x, u[2][1], 1 << w)
        if op == "<<":
            return 0 if u[2][1] >= w else (x << u[2][1]) & mask
        if op == ">>":
            return 0 if u[2][1] >= w else x >> u[2][1]
        y = rec(u[2])
        if op == "+":
            return (x+y) & mask
        if op == "-":
            return (x-y) & mask
        if op == "*":
            return x*y & mask
        if op == "&":
            return x & y
        if op == "^":
            return x ^ y
        if op == "|":
            return x | y
        raise ValueError("bad term")
    return rec(t)


def probes(pair, w):
    names = inputs(pair)
    if len(names) > 64:
        raise ValueError("too many inputs")
    m = (1 << w)-1
    alt = m & 0x5555555555555555
    for x in (0, 1, 2, m, m-1, 1 << (w-1), alt, m ^ alt):
        yield dict.fromkeys(names, x & m)
    for a in names[:12]:
        for k in (0, w-1, w//2):
            yield {b: (1 << k if a == b else 0) for b in names}
    # Fixed, platform-independent and never used to accept equality.
    x = 0x91e10da5c79e7b1d
    for _ in range(12):
        point = {}
        for a in names:
            x = (x*6364136223846793005 + 1442695040888963407) & ((1 << 64)-1)
            point[a] = x >> (64-w)
        yield point
