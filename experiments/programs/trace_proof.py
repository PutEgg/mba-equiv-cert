"""A separate replay path for minimum sets of guarded, typed traces.

Run from the repository root with python -m experiments.programs.trace_proof.
The external input program determines the theorem. The certificate contains
only points. Both the congruences and Lean source are derived locally.
"""
from argparse import ArgumentParser
from hashlib import sha256
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from experiments.check_sets import decompose, invertible, separators
from tools.verify_diagram_set import generators, trace
from tools.verify_barrel import bits, constant, Diagram, numeral
from .run import dumps
from .typed import check, lean_body


def widths(program):
    # The comparison interpreter accepts 256 operations. Only the separate
    # minimum-set diagram checker needs the smaller 80-operation bound.
    ns = program["widths"]
    check(type(ns) is list and 1 <= len(ns) <= 12 and len(program["ops"]) <= 256, "body dimensions")
    for n in ns:
        bits(n)
    return ns, max([*ns, *(max(t[1], t[4]) for t in program["ops"])])


def at(program, point):
    ns, _ = widths(program)
    check(type(point) is list and len(point) == len(ns), "input arity")
    xs = [constant(w, numeral(x, w)) for x, w in zip(point, ns, strict=True)]
    d = Diagram([])
    try:
        valid, words = trace(d, program, xs)
        check(valid == 1, "illegal input")
        return [1]+[sum(t << i for i, t in enumerate(col)) for col in words]
    finally:
        d.ite.cache_clear()
        del d.ite


def transform(p, w):
    """Subtract affine predictions in earlier coordinates. Only invertibility
    matters. Incorrect predictions could slow proof search, not change it.
    """
    start = 1+len(p["widths"])
    d = start+len(p["ops"])
    m = [[int(i == j) for j in range(d)] for i in range(d)]
    pos = {"%a"+str(i): i+1 for i in range(start-1)}

    def inc(name, factor):
        if name.startswith("%"):
            m[pos[name]][col] += factor
        else:
            m[0][col] += int(name)*factor

    for index, (op, n, vals, _, _) in enumerate(p["ops"]):
        col = index+start
        x = vals[0]
        if op in ("add", "sub"):
            inc(x, -1)
            inc(vals[1], -1 if op == "add" else 1)
        elif op in ("sext", "zext", "trunc"):
            inc(x, -1)
        elif op == "shl" and not vals[1].startswith("%"):
            amount = int(vals[1])
            if 0 <= amount < n:
                inc(x, -(1 << amount))
        elif op in ("mul", "and", "or", "xor"):
            y = vals[1]
            if not x.startswith("%"):
                x, y = y, x
            if not y.startswith("%"):
                c = int(y)
                if op == "mul":
                    inc(x, -c)
                elif op == "xor":
                    inc(x, 1 if c & 1 else -1)
                    inc(y, -1)
                elif (op == "and" and c & 1) or (op == "or" and not (c & 1)):
                    inc(x, -1)
                elif op == "or":
                    inc(y, -1)
        pos["%t"+str(index)] = col
    m = [[v % (1 << w) for v in row] for row in m]
    check(invertible(m), "invalid preconditioner")
    return m


def fit(rows, target, e, reverse):
    """Solve the prefix congruence. No assumptions about rank or unit pivots."""
    modulus = 1 << e
    n = len(rows[0])
    a = [[v % modulus for v in row]+[b % modulus]
         for row, b in zip(rows, target, strict=True)]
    cols = list(range(n))
    if reverse:
        cols.reverse()
    pivots = []
    for r in range(len(a)):
        best = modulus
        for col in cols:
            for i in range(r, len(a)):
                low = a[i][col] & -a[i][col]
                if 0 < low < best:
                    best, j, k = low, col, i
            if best == 1:
                break
        if best == modulus:
            break
        a[k], a[r] = a[r], a[k]
        inv = pow(a[r][j]//best, -1, modulus)
        a[r] = [(v*inv) % modulus for v in a[r]]
        for i in range(r+1, len(a)):
            if a[i][j]:
                q = a[i][j]//best
                a[i] = [(x-q*y) % modulus for x, y in zip(a[i], a[r], strict=True)]
        pivots.append((r, j, best))
        cols.remove(j)
    out = [0]*n
    for r, j, power in reversed(pivots):
        diff = (a[r][-1]-sum(x*y for x, y in zip(out, a[r][:-1], strict=True))) % modulus
        check(diff % power == 0, "inconsistent triangular system")
        signed = diff if diff*2 <= modulus else diff-modulus
        out[j] = signed//power
    return out


def columns(basis, w, program):
    """One low-bit constraint for each prefix with nontrivial index."""
    t = transform(program, w)
    last, constraints = 0, []
    for j, prior in enumerate(zip(*t, strict=True)):
        size = generators([r[:j+1] for r in basis], w)[1]
        e = w-(size-last)
        check(0 <= e <= w, "invalid prefix order")
        last = size
        if not e:
            continue
        # Condition on the *full* preceding words. The leading factor
        # may be a nonunit. A relation such as 2*y=x cannot be replaced
        # by a prediction for y modulo 2^(w-1) from x modulo 2^(w-1).
        m = 1 << w
        scale = 1 << (w-e)
        col = [scale*c for c in prior[:j+1]]
        error = [(-sum(x*y for x, y in zip(r[:j+1], col, strict=True))) % m for r in basis]
        if any(error):
            candidates = []
            for rev in (False, True):
                for pred, rhs in ((col, error), ([0]*j+[scale], [-scale*v[j] for v in basis])):
                    u = fit([r[:j] for r in basis], rhs, w, rev)
                    candidates.append([(x+y) % m for x, y in zip(pred, u+[0], strict=True)])

            def cost(values):
                return sum(min(k, m-k).bit_length()+2 for k in values if k)
            col = min(candidates, key=cost)
        check(col[-1] == scale and all(sum(a*b for a, b in zip(r[:j+1], col, strict=True)) % m == 0
                                       for r in basis), "bad triangular certificate")
        div = min((x & -x) for x in col if x)
        s = w+1-div.bit_length()
        constraints.append((s, [(x % m)//div for x in col]+[0]*(len(t)-j-1)))
    check(last == w*len(t)-codimension(constraints), "unexpected index")
    return constraints


def codimension(checks):
    total = 0
    last = -1
    for s, coeff in checks:
        j = max(i for i, x in enumerate(coeff) if x)
        u = coeff[j]
        check(j > last and 0 < u < 1 << s, "bad triangular order")
        last = j
        total += s+1-(u & -u).bit_length()
    return total


def typed(p):
    """Normalized operands with native widths as expected by the Lean printer."""
    names = {"%a"+str(i): ("x", i, w) for i, w in enumerate(p["widths"])}
    ops = []

    def ref(x, w):
        if x in names:
            check(names[x][2] == w, "operand width")
            return names[x]
        return "k", int(x), w

    for j, (op, n, args, flags, dest) in enumerate(p["ops"]):
        refs = [ref(t, 1 if op == "select" and i == 0 else n) for i, t in enumerate(args)]
        ops.append((op.removeprefix("cmp_"), dest or n, refs, flags))
        names["%t"+str(j)] = "v", j, dest or n
    return dict(inputs=p["widths"], ops=ops, result=ref(p["ret"][1], p["ret"][0]))


def linear(s, vector, terms):
    sides = [[], []]
    for v, (name, width) in zip(vector, terms, strict=True):
        if not v:
            continue
        k = v if 2*v <= 1 << s else v-(1 << s)
        word = name if width == s else f"(BitVec.setWidth {s} {name})"
        if name == "":
            t = f"{abs(k)}#{s}"
        else:
            t = word if abs(k) == 1 else f"({word} * {abs(k)}#{s})"
        sides[int(k < 0)].append(t)
    check(any(sides), "zero constraint")
    return " = ".join("("+" + ".join(a)+")" if a else f"0#{s}" for a in sides)


def render(program, points):
    ns, w = widths(program)
    d = 1+len(ns)+len(program["ops"])
    check(type(points) is list and 1 <= len(points) <= d, "candidate size")
    b = [at(program, v) for v in points]
    checks = columns(b, w, program)
    pivots, _, _ = decompose(b, w)
    check(sum(w-e for e in pivots) == d*w-codimension(checks),
          "independently computed module size")
    h = separators(b, w)
    for i, row in enumerate(b):
        for j, col in enumerate(zip(*h, strict=True)):
            check(sum(x*y for x, y in zip(row, col, strict=True)) % (1 << w) ==
                  ((1 << (w-1)) if i == j else 0), "separation")
    data = typed(program)
    shifts = []
    exprs, _, flags = lean_body(data, "t", counts=shifts)
    terms = [("", w), *(("x"+str(i), n) for i, n in enumerate(ns)),
             *(("t"+str(i), z[1]) for i, z in enumerate(data["ops"]))]
    goals = [linear(s, col, terms) for s, col in checks]

    def join(t):
        return " ∧\n    ".join("("+x+")" for x in t) or "True"
    digest = sha256(dumps([program, points]).encode()).hexdigest()
    name = "span_"+digest
    params = " ".join(f"(x{i} : BitVec {n})" for i, n in enumerate(ns))
    script = "\n".join(["import Std", "import Std.Tactic.BVDecide",
                        "set_option maxHeartbeats 12000000", "set_option maxRecDepth 8192",
                        f"theorem {name} {params} :", *exprs,
                        "    ("+join(shifts+flags)+") →", "    "+join(goals)+" := by",
                        "  bv_decide (config := { timeout := 20, acNf := true })" if goals else
                        "  exact fun _ => True.intro", f"#print axioms {name}", ""])
    return script, name, len(checks)


def replay(program, points, directory):
    script, name, count = render(program, points)
    (directory/(name+".lean")).write_text(script, encoding="utf-8")
    try:
        proc = subprocess.run(["lean", "-j1", name+".lean"], cwd=directory,
                              text=True, capture_output=True, timeout=75)
        log = proc.stdout+proc.stderr
        success = (proc.returncode == 0 and name in log and "sorryAx" not in log
                   and "'sorry'" not in log)
        answer = "verified" if success else "unproved"
    except subprocess.TimeoutExpired:
        log, answer = "process timeout", "replaytime"
    (directory/(name+".log")).write_text(log, encoding="utf8")
    return dict(status=answer, native=int("._native." in log), equations=count,
                lean=sha256(script.encode()).hexdigest())


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("program", type=Path, help="externally supplied typed input program")
    parser.add_argument("points", type=Path, help="matrix of decimal-string inputs")
    args = parser.parse_args()
    with TemporaryDirectory() as d:
        print(dumps(replay(json.loads(args.program.read_text()), json.loads(args.points.read_text()),
                           Path(d))))
