"""Optional changes of annihilator generators and low-digit proof proposals."""
from tools.verify_bridge import check
from tools.verify_shift import prepare, counterexample
from tools.verify_precision import verify
from .precision import prove


def relations(words, w, diag, reduce=True):
    """Annihilator rows and an optional invertible change of generators."""
    exps, _, q = diag
    d = len(q)
    mask = (1 << w)-1
    a = [[(row[i] << (w-e)) & mask for row in q]
         for i, e in enumerate(exps+[w]*(d-len(exps))) if e]
    n = len(a)
    if not reduce or n < 2:
        return a, []
    rows = [v+[int(i == j) for j in range(n)] for i, v in enumerate(a)]
    pos = 0
    for k in sorted(range(d), key=lambda k: (len(words[k-1]) if k else 0, k), reverse=True):
        found = [(row[k] & -row[k], j) for j, row in enumerate(rows) if j >= pos and row[k]]
        if not found:
            continue
        h, j = min(found)
        rows[pos], rows[j] = rows[j], rows[pos]
        mult = pow(rows[pos][k]//h, -1, 1 << w)
        pivot = rows[pos] = [x*mult & mask for x in rows[pos]]
        for j, row in enumerate(rows):
            if j == pos or not row[k]:
                continue
            factor = (row[k] + h//2)//h
            rows[j] = [(x-factor*y) & mask for x, y in zip(row, pivot, strict=True)]
        pos += 1
        if pos == n:
            break
    return [row[:d] for row in rows], [row[d:] for row in rows]


def affine(words, column):
    return "+".join(f"{v}*({s})" for v, s in zip(column, ["1", *words], strict=True) if v)


def solver_point(lhs, w):
    """Optional search only. No solver answer can establish equality here."""
    from src.parser import parse_pair
    from src.smt import prove_bitwuzla
    a, b, _ = parse_pair(lhs, "0")
    result = prove_bitwuzla(a, b, w=w, timeout_ms=1500)
    if result.verdict == "REFUTED":
        values = {k: str(v) for k, v in result.counterexample.items()}
        if counterexample(lhs, "0", w, values):
            return dict(status="REFUTED", assignment=values)
    return dict(status="UNKNOWN")


class Proposal:
    def __init__(self, words, width, solver):
        self.words, self.w, self.solver = words, width, solver
        self.trees = [prepare(s, "0", width, False)[0][0] for s in words]
        self.cache = {}
        self.solver_calls = 0

    def column(self, coeffs):
        key = tuple(coeffs)
        if key not in self.cache:
            self.cache[key] = self.search(coeffs)
        return self.cache[key]

    def search(self, col):
        w, words = self.w, self.words
        for mode in (False, True):
            try:
                check(self.trees, col, w, mode)
            except (ValueError, RecursionError):
                continue
            c = dict(format="gate-elimination-1", parity=mode)
            return dict(status="PROVED", certificate=c)
        t = min((x & -x).bit_length()-1 for x in col if x)
        if t:
            text = affine(words, [x >> t for x in col])
            lhs = f"({text})&{(1 << (w-t))-1}"
            proof = dict(format="word-precision-1", left=lhs, right="0", width=w,
                         rule="projection", precision=w-t)
            if verify(lhs, "0", w, proof):
                c = dict(format="divisible-column-1", proof=proof)
                return dict(status="PROVED", certificate=c)
        lhs = affine(words, col)
        if len(lhs) > 32768:
            return dict(status="UNKNOWN")
        answer = prove(lhs, "0", w)
        if answer["status"] == "UNKNOWN" and self.solver:
            self.solver_calls += 1
            return solver_point(lhs, w)
        return answer
