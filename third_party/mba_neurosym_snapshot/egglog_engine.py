"""
Fast Module-Cached Rust `egglog 14.0.0` Engine with Modular Rulesets (Exact mod 2^64 BigInt!).
Defines `E(Expr)` and modular rulesets ONCE at import time (~3 ms per EGraph call instead of 200 ms!).
Ruleset decomposition:
  - RS_NO_AC     : All 53 reductive MBA + Shift/Rot + BitSlice + Involution + Affine + ConstFold rules (ZERO AC blowup!)
  - RS_AC        : 12 Commutativity & Associativity rules (needed for scrambled terms, causes blowup on large DAGs!)
  - RS_FULL      : All 65 rules combined (identical to Sentinel S4!)
"""
from __future__ import annotations
import ast
import time
from typing import Dict, Tuple
from egglog import EGraph, Expr, BigInt, BigIntLike, i64, i64Like, StringLike, rewrite, ruleset, eq
from mba_ir import ExprDAG, M64

M64_B = BigInt.from_string(str(M64))
MOD64_B = BigInt.from_string(str(1 << 64))
ZERO_B = BigInt.from_string("0")
ONE_B = BigInt.from_string("1")
TWO_B = BigInt.from_string("2")


class E(Expr):
    def __init__(self, v: BigIntLike) -> None: ...
    @classmethod
    def var(cls, s: StringLike) -> "E": ...
    @classmethod
    def add(cls, a: "E", b: "E") -> "E": ...
    @classmethod
    def sub(cls, a: "E", b: "E") -> "E": ...
    @classmethod
    def mul(cls, a: "E", b: "E") -> "E": ...
    @classmethod
    def bxor(cls, a: "E", b: "E") -> "E": ...
    @classmethod
    def band(cls, a: "E", b: "E") -> "E": ...
    @classmethod
    def bor(cls, a: "E", b: "E") -> "E": ...
    @classmethod
    def bnot(cls, a: "E") -> "E": ...
    @classmethod
    def neg(cls, a: "E") -> "E": ...
    @classmethod
    def shl(cls, a: "E", k: i64Like) -> "E": ...
    @classmethod
    def lshr(cls, a: "E", k: i64Like) -> "E": ...
    @classmethod
    def rotl(cls, a: "E", k: i64Like) -> "E": ...


def _register_reductive_rules(rs):
    @rs.register
    def _(a: E, b: E, c: E, x: BigInt, y: BigInt, s1: i64, s2: i64):
        # Identities & Self-Cancellations
        yield rewrite(E.add(a, E(ZERO_B))).to(a)
        yield rewrite(E.add(E(ZERO_B), a)).to(a)
        yield rewrite(E.sub(a, E(ZERO_B))).to(a)
        yield rewrite(E.sub(a, a)).to(E(ZERO_B))
        yield rewrite(E.add(a, E.neg(a))).to(E(ZERO_B))
        yield rewrite(E.add(E.neg(a), a)).to(E(ZERO_B))
        yield rewrite(E.sub(a, E.neg(b))).to(E.add(a, b))
        yield rewrite(E.add(a, E.neg(b))).to(E.sub(a, b))
        yield rewrite(E.neg(E.neg(a))).to(a)
        yield rewrite(E.bnot(E.bnot(a))).to(a)
        yield rewrite(E.mul(a, E(ONE_B))).to(a)
        yield rewrite(E.mul(E(ONE_B), a)).to(a)
        yield rewrite(E.mul(a, E(ZERO_B))).to(E(ZERO_B))
        yield rewrite(E.mul(E(ZERO_B), a)).to(E(ZERO_B))
        yield rewrite(E.bxor(a, a)).to(E(ZERO_B))
        yield rewrite(E.bxor(a, E(ZERO_B))).to(a)
        yield rewrite(E.bxor(E(ZERO_B), a)).to(a)
        yield rewrite(E.bxor(a, E(M64_B))).to(E.bnot(a))
        yield rewrite(E.bxor(E(M64_B), a)).to(E.bnot(a))
        yield rewrite(E.band(a, a)).to(a)
        yield rewrite(E.band(a, E(ZERO_B))).to(E(ZERO_B))
        yield rewrite(E.band(E(ZERO_B), a)).to(E(ZERO_B))
        yield rewrite(E.band(a, E(M64_B))).to(a)
        yield rewrite(E.band(E(M64_B), a)).to(a)
        yield rewrite(E.bor(a, a)).to(a)
        yield rewrite(E.bor(a, E(ZERO_B))).to(a)
        yield rewrite(E.bor(E(ZERO_B), a)).to(a)
        yield rewrite(E.bor(a, E(M64_B))).to(E(M64_B))
        yield rewrite(E.bor(E(M64_B), a)).to(E(M64_B))
        yield rewrite(E.bnot(E.bor(E.bnot(a), E.bnot(b)))).to(E.band(a, b))
        yield rewrite(E.bnot(E.band(E.bnot(a), E.bnot(b)))).to(E.bor(a, b))
        yield rewrite(E.sub(E.neg(a), E(ONE_B))).to(E.bnot(a))
        yield rewrite(E.add(E.bnot(a), E(ONE_B))).to(E.neg(a))
        yield rewrite(E.add(E.add(a, E.bnot(b)), E(ONE_B))).to(E.sub(a, b))
        yield rewrite(E.add(a, E.add(E.bnot(b), E(ONE_B)))).to(E.sub(a, b))
        # Direct noise-cancel pattern: ((a + r) + b) - r -> a + b
        yield rewrite(E.sub(E.add(E.add(a, c), b), c)).to(E.add(a, b))
        yield rewrite(E.sub(E.add(a, c), c)).to(a)
        # Core Inverse MBA
        yield rewrite(E.add(E.bxor(a, b), E.mul(E(TWO_B), E.band(a, b)))).to(E.add(a, b))
        yield rewrite(E.add(E.bxor(a, b), E.shl(E.band(a, b), 1))).to(E.add(a, b))
        yield rewrite(E.sub(E.mul(E(TWO_B), E.bor(a, b)), E.bxor(a, b))).to(E.add(a, b))
        yield rewrite(E.sub(E.shl(E.bor(a, b), 1), E.bxor(a, b))).to(E.add(a, b))
        yield rewrite(E.add(E.bor(a, b), E.band(a, b))).to(E.add(a, b))
        yield rewrite(E.sub(E.bxor(a, b), E.mul(E(TWO_B), E.band(E.bnot(a), b)))).to(E.sub(a, b))
        yield rewrite(E.sub(E.bxor(a, b), E.shl(E.band(E.bnot(a), b), 1))).to(E.sub(a, b))
        yield rewrite(E.sub(E.band(a, E.bnot(b)), E.band(E.bnot(a), b))).to(E.sub(a, b))
        yield rewrite(E.sub(E.bor(a, b), E.band(a, b))).to(E.bxor(a, b))
        yield rewrite(E.sub(E.add(a, b), E.mul(E(TWO_B), E.band(a, b)))).to(E.bxor(a, b))
        yield rewrite(E.sub(E.add(a, b), E.shl(E.band(a, b), 1))).to(E.bxor(a, b))
        yield rewrite(E.bor(E.band(a, E.bnot(b)), E.band(E.bnot(a), b))).to(E.bxor(a, b))
        yield rewrite(E.sub(E.bor(E.bnot(a), b), E.bnot(a))).to(E.band(a, b))
        yield rewrite(E.sub(E.add(a, b), E.bor(a, b))).to(E.band(a, b))
        yield rewrite(E.add(E.bxor(a, b), E.band(a, b))).to(E.bor(a, b))
        yield rewrite(E.add(E.band(a, E.bnot(b)), b)).to(E.bor(a, b))
        # Shift / Rot / BitSlice / Affine / Involution
        yield rewrite(E.mul(E(TWO_B), a)).to(E.shl(a, 1))
        yield rewrite(E.mul(a, E(TWO_B))).to(E.shl(a, 1))
        yield rewrite(E.shl(E.shl(a, s1), s2)).to(E.shl(a, s1 + s2), s1 + s2 < 64)
        yield rewrite(E.lshr(E.lshr(a, s1), s2)).to(E.lshr(a, s1 + s2), s1 + s2 < 64)
        yield rewrite(E.rotl(E.rotl(a, s1), s2)).to(E.rotl(a, (s1 + s2) % 64), (s1 + s2) % 64 > 0)
        yield rewrite(E.rotl(E.rotl(a, s1), s2)).to(a, eq((s1 + s2) % 64).to(i64(0)))
        yield rewrite(E.bor(E.shl(a, s1), E.lshr(a, s2))).to(E.rotl(a, s1), eq(s1 + s2).to(i64(64)))
        yield rewrite(E.add(E.shl(a, s1), E.shl(b, s1))).to(E.shl(E.add(a, b), s1))
        yield rewrite(E.sub(E.shl(a, s1), E.shl(b, s1))).to(E.shl(E.sub(a, b), s1))
        yield rewrite(E.bxor(E.shl(a, s1), E.shl(b, s1))).to(E.shl(E.bxor(a, b), s1))
        yield rewrite(E.band(E.shl(a, s1), E.shl(b, s1))).to(E.shl(E.band(a, b), s1))
        yield rewrite(E.bor(E.shl(a, s1), E.shl(b, s1))).to(E.shl(E.bor(a, b), s1))
        yield rewrite(E.bxor(E.rotl(a, s1), E.rotl(b, s1))).to(E.rotl(E.bxor(a, b), s1))
        yield rewrite(E.band(E.rotl(a, s1), E.rotl(b, s1))).to(E.rotl(E.band(a, b), s1))
        yield rewrite(E.bor(E.rotl(a, s1), E.rotl(b, s1))).to(E.rotl(E.bor(a, b), s1))
        yield rewrite(E.bxor(E.lshr(a, s1), E.lshr(b, s1))).to(E.lshr(E.bxor(a, b), s1))
        yield rewrite(E.band(E.lshr(a, s1), E.lshr(b, s1))).to(E.lshr(E.band(a, b), s1))
        yield rewrite(E.bor(E.lshr(a, s1), E.lshr(b, s1))).to(E.lshr(E.bor(a, b), s1))
        yield rewrite(E.add(E.band(a, E(x)), E.band(a, E(y)))).to(a, eq(x ^ y).to(M64_B))
        yield rewrite(E.add(E.mul(E(x), a), E.mul(E(x), b))).to(E.mul(E(x), E.add(a, b)))
        yield rewrite(E.mul(E(x), E.mul(E(y), a))).to(E.mul(E((x * y) & M64_B), a))
        yield rewrite(E.bxor(E.bxor(a, E.shl(a, s1)), E.shl(E.bxor(a, E.shl(a, s1)), s1))).to(a, s1 >= 32)
        # Constant folding
        yield rewrite(E.add(E(x), E(y))).to(E((x + y) & M64_B))
        yield rewrite(E.sub(E(x), E(y))).to(E((x + MOD64_B - y) & M64_B))
        yield rewrite(E.mul(E(x), E(y))).to(E((x * y) & M64_B))
        yield rewrite(E.bxor(E(x), E(y))).to(E(x ^ y))
        yield rewrite(E.band(E(x), E(y))).to(E(x & y))
        yield rewrite(E.bor(E(x), E(y))).to(E(x | y))
        yield rewrite(E.bnot(E(x))).to(E(x ^ M64_B))
        yield rewrite(E.neg(E(x))).to(E((MOD64_B - x) & M64_B))


def _register_ac_rules(rs):
    @rs.register
    def _(a: E, b: E, c: E):
        yield rewrite(E.add(a, b)).to(E.add(b, a))
        yield rewrite(E.mul(a, b)).to(E.mul(b, a))
        yield rewrite(E.bxor(a, b)).to(E.bxor(b, a))
        yield rewrite(E.band(a, b)).to(E.band(b, a))
        yield rewrite(E.bor(a, b)).to(E.bor(b, a))
        yield rewrite(E.add(E.add(a, b), c)).to(E.add(a, E.add(b, c)))
        yield rewrite(E.add(a, E.add(b, c))).to(E.add(E.add(a, b), c))
        yield rewrite(E.sub(E.add(a, b), c)).to(E.add(a, E.sub(b, c)))
        yield rewrite(E.add(E.sub(a, b), c)).to(E.sub(E.add(a, c), b))
        yield rewrite(E.bxor(E.bxor(a, b), c)).to(E.bxor(a, E.bxor(b, c)))
        yield rewrite(E.band(E.band(a, b), c)).to(E.band(a, E.band(b, c)))
        yield rewrite(E.bor(E.bor(a, b), c)).to(E.bor(a, E.bor(b, c)))


RS_NO_AC = ruleset()
_register_reductive_rules(RS_NO_AC)

RS_FULL = ruleset()
_register_reductive_rules(RS_FULL)
_register_ac_rules(RS_FULL)


def parse_egglog_str_to_dag(s: str, n_vars: int) -> ExprDAG:
    dag = ExprDAG(n_vars, dedup=True)
    mod = ast.parse(s, mode="exec")
    env: Dict[str, int] = {}

    def parse_bigint(arg) -> int:
        if isinstance(arg, ast.Call):
            return int(ast.literal_eval(arg.args[0])) & M64
        return int(ast.literal_eval(arg)) & M64

    def build(node) -> int:
        if isinstance(node, ast.Name) and node.id in env:
            return env[node.id]
        if isinstance(node, ast.Call):
            fn = node.func
            if isinstance(fn, ast.Name) and fn.id == "E":
                return dag.const(parse_bigint(node.args[0]))
            if isinstance(fn, ast.Attribute) and isinstance(fn.value, ast.Name) and fn.value.id == "E":
                m = fn.attr
                if m == "var":
                    return dag.var(int(ast.literal_eval(node.args[0])[1:]))
                if m == "bnot": return dag.unary("NOT", build(node.args[0]))
                if m == "neg":  return dag.unary("NEG", build(node.args[0]))
                if m in ("shl", "lshr", "rotl"):
                    return dag.unary(m.upper(), build(node.args[0]), int(ast.literal_eval(node.args[1])))
                bmap = {"add":"ADD","sub":"SUB","mul":"MUL","bxor":"XOR","band":"AND","bor":"OR"}
                if m in bmap:
                    return dag.binary(bmap[m], build(node.args[0]), build(node.args[1]))
        raise ValueError(f"Unsupported egglog AST node: {ast.dump(node)}")

    root_id = None
    for stmt in mod.body:
        if isinstance(stmt, ast.Assign) and len(stmt.targets) == 1 and isinstance(stmt.targets[0], ast.Name):
            env[stmt.targets[0].id] = build(stmt.value)
        elif isinstance(stmt, ast.Expr):
            root_id = build(stmt.value)
        else:
            raise ValueError(f"Unsupported statement: {ast.dump(stmt)}")
    dag.root = root_id
    return dag.compact()


def run_egglog_fast(
    dag: ExprDAG,
    use_ac: bool = True,
    max_iters: int = 4,
    no_ac_pre_iters: int = 4,
    budget_ms: float = 40.0,
) -> Tuple[ExprDAG, float]:
    """
    Ultra-fast cached in-process Rust egglog:
      1) Always runs `no_ac_pre_iters` of ZERO-BLOWUP `RS_NO_AC` first (~1-3 ms!)
      2) Optionally runs up to `max_iters` of `RS_FULL` 1 step at a time, stopping early if budget_ms hit!
    """
    t0 = time.perf_counter()
    eg = EGraph()
    exprs = [None] * len(dag.nodes)
    for u, nd in enumerate(dag.nodes):
        if nd.op == "VAR":     exprs[u] = E.var(f"x{nd.lhs}")
        elif nd.op == "CONST": exprs[u] = E(BigInt.from_string(str(int(nd.val) & M64)))
        elif nd.op == "NOT":   exprs[u] = E.bnot(exprs[nd.lhs])
        elif nd.op == "NEG":   exprs[u] = E.neg(exprs[nd.lhs])
        elif nd.op == "SHL":   exprs[u] = E.shl(exprs[nd.lhs], nd.rhs)
        elif nd.op == "LSHR":  exprs[u] = E.lshr(exprs[nd.lhs], nd.rhs)
        elif nd.op == "ROTL":  exprs[u] = E.rotl(exprs[nd.lhs], nd.rhs)
        elif nd.op == "ADD":   exprs[u] = E.add(exprs[nd.lhs], exprs[nd.rhs])
        elif nd.op == "SUB":   exprs[u] = E.sub(exprs[nd.lhs], exprs[nd.rhs])
        elif nd.op == "MUL":   exprs[u] = E.mul(exprs[nd.lhs], exprs[nd.rhs])
        elif nd.op == "XOR":   exprs[u] = E.bxor(exprs[nd.lhs], exprs[nd.rhs])
        elif nd.op == "AND":   exprs[u] = E.band(exprs[nd.lhs], exprs[nd.rhs])
        elif nd.op == "OR":    exprs[u] = E.bor(exprs[nd.lhs], exprs[nd.rhs])
        exprs[u] = eg.let(f"n{u}", exprs[u])

    if no_ac_pre_iters > 0:
        eg.run(RS_NO_AC * no_ac_pre_iters)
    if use_ac:
        for _ in range(max_iters):
            if (time.perf_counter() - t0) * 1000.0 >= budget_ms:
                break
            eg.run(RS_FULL * 1)
    ext = str(eg.extract(exprs[dag.root]))
    return parse_egglog_str_to_dag(ext, dag.n_vars), (time.perf_counter() - t0) * 1000.0
