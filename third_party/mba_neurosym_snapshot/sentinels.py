"""
Gate 1 Mandatory Classical Sentinels (ZERO Strawmen — Every Output 100% Bitwuzla Verified!):
  - S0: 64-Probe Concrete Semantic Hashing + Constant Folding + Equivalent-Subnode Compaction
  - S1: Genuine Classical SiMBA (Exact 64-bit Fast Mobius Transform over 2^t boolean basis + XOR/OR compaction)
  - S4: Genuine Strong Unguided Rust `egglog 14.0.0` Equality Saturation (55+ MBA + Shift + Rotation ruleset)
"""
from __future__ import annotations
import multiprocessing as mp
import time
from typing import Dict, List, Optional, Tuple
import numpy as np
from mba_ir import ExprDAG, Node, M64, UNARY_OPS, BINARY_OPS, SHIFT_OPS, make_probe_inputs, verify_equiv_exact

# ==============================================================================
# SENTINEL S0: 64-PROBE CONCRETE SEMANTIC HASHING + SUBNODE DEDUP
# ==============================================================================
def run_sentinel_s0(obf: ExprDAG, tgt: ExprDAG, X_probe: np.ndarray) -> dict:
    """
    Evaluates all nodes of `obf` on 64 concrete 64-bit inputs:
      1) Checks if ANY strict sub-node already matches `tgt` (literal leak check).
      2) Replaces constant-variance nodes with CONST(v) & deduplicates identical concrete signatures,
         verifying the resulting compacted DAG with exact Bitwuzla!
    """
    t0 = time.perf_counter()
    vals = obf.eval_all_nodes(X_probe)
    y_tgt = tgt.eval_root(X_probe)
    literal_hit = any(np.array_equal(vals[u], y_tgt) for u in range(len(obf.nodes)) if u != obf.root)

    # Compact DAG by merging nodes with identical 64-probe signature (earliest node wins) + folding constants
    sig_to_new: Dict[bytes, int] = {}
    old_to_new: Dict[int, int] = {}
    out = ExprDAG(obf.n_vars, dedup=True)
    for u, nd in enumerate(obf.nodes):
        row = vals[u]
        if np.all(row == row[0]):
            nid = out.const(int(row[0]))
            old_to_new[u] = nid
            sig_to_new.setdefault(row.tobytes(), nid)
            continue
        sig = row.tobytes()
        if sig in sig_to_new:
            old_to_new[u] = sig_to_new[sig]
            continue
        if nd.op == "VAR":
            nid = out.var(nd.lhs)
        elif nd.op == "CONST":
            nid = out.const(nd.val)
        elif nd.op in UNARY_OPS:
            nid = out.unary(nd.op, old_to_new[nd.lhs], nd.rhs)
        else:
            nid = out.binary(nd.op, old_to_new[nd.lhs], old_to_new[nd.rhs])
        old_to_new[u] = nid
        sig_to_new[sig] = nid
    out.root = old_to_new[obf.root]
    out = out.compact()
    dt_ms = (time.perf_counter() - t0) * 1000.0

    st, proven = verify_equiv_exact(tgt, out, timeout_ms=(2000 if out.size() <= tgt.size() + 4 else 50), X_probe=X_probe)
    solved = proven and (out.size() <= tgt.size() + 2)
    return {
        "solved": solved,
        "proven": proven,
        "literal_hit": literal_hit,
        "out_size": out.size(),
        "in_size": obf.size(),
        "tgt_size": tgt.size(),
        "ratio": out.size() / max(1, obf.size()),
        "ms": dt_ms,
        "status": st,
    }

# ==============================================================================
# SENTINEL S1: GENUINE CLASSICAL SiMBA (EXACT 64-BIT FAST MOBIUS TRANSFORM!)
# ==============================================================================
def run_sentinel_s1_simba(obf: ExprDAG, tgt: ExprDAG, X_probe: np.ndarray) -> dict:
    """
    Exact SiMBA (Reichenwallner & Meerwald-Stadler, CheckMATE '22):
      Evaluates `obf` on all 2^t boolean corners {0, 1}^t (for t <= 12), runs exact mod-2^64
      Fast Mobius Transform to recover unique coefficients a_S of sum_S a_S * (AND_{i in S} x_i),
      compacts standard 2-var XOR/OR patterns, and verifies with exact Bitwuzla!
    """
    t0 = time.perf_counter()
    t = obf.n_vars
    if t > 12:
        return {"solved": False, "proven": False, "out_size": obf.size(), "ms": 0.0, "status": "TOO_MANY_VARS"}

    N = 1 << t
    X_bool = np.zeros((t, N), dtype=np.uint64)
    idx = np.arange(N, dtype=np.uint64)
    for i in range(t):
        X_bool[i] = (idx >> np.uint64(i)) & np.uint64(1)

    # Exact Fast Mobius Transform mod 2^64 (unsigned uint64 subtraction wraps exact mod 2^64!)
    coeff = obf.eval_root(X_bool).copy()
    with np.errstate(over="ignore", under="ignore"):
        for i in range(t):
            step = 1 << i
            for base in range(0, N, step * 2):
                coeff[base + step : base + 2 * step] -= coeff[base : base + step]

    # Reconstruct compact ExprDAG from non-zero Mobius terms
    # Smart 2-var XOR/OR compaction: if c_a == c_b == -c_ab/2 -> c_a * (a ^ b); if c_a == c_b == -c_ab -> c_a * (a | b)!
    terms = {m: int(coeff[m]) for m in range(N) if int(coeff[m]) != 0}
    out = ExprDAG(t, dedup=True)
    acc: Optional[int] = None

    def add_term(node_id: int, c_u64: int):
        nonlocal acc
        c_u64 &= M64
        if c_u64 == 0: return
        c_s = c_u64 - (1 << 64) if c_u64 >= (1 << 63) else c_u64
        if acc is None:
            if c_s == 1: acc = node_id
            elif c_s == -1: acc = out.unary("NEG", node_id)
            else: acc = out.binary("MUL", out.const(c_u64), node_id)
        else:
            if c_s == 1: acc = out.binary("ADD", acc, node_id)
            elif c_s == -1: acc = out.binary("SUB", acc, node_id)
            elif c_s < 0: acc = out.binary("SUB", acc, out.binary("MUL", out.const((-c_s) & M64), node_id))
            else: acc = out.binary("ADD", acc, out.binary("MUL", out.const(c_u64), node_id))

    # Pairwise XOR / OR contraction on single-bit + two-bit terms
    used = set()
    for m in list(terms.keys()):
        if m in used or m.bit_count() != 2: continue
        bits = [i for i in range(t) if (m >> i) & 1]
        m1, m2 = 1 << bits[0], 1 << bits[1]
        if m1 in terms and m2 in terms and m1 not in used and m2 not in used:
            c1, c2, c12 = terms[m1], terms[m2], terms[m]
            if c1 == c2:
                if ((c12 + 2 * c1) & M64) == 0:
                    add_term(out.binary("XOR", out.var(bits[0]), out.var(bits[1])), c1)
                    used.update([m1, m2, m])
                elif ((c12 + c1) & M64) == 0:
                    add_term(out.binary("OR", out.var(bits[0]), out.var(bits[1])), c1)
                    used.update([m1, m2, m])

    for m, c_u64 in terms.items():
        if m in used: continue
        if m == 0:
            add_term(out.const(1), c_u64) if acc is not None else None
            if acc is None: acc = out.const(c_u64)
            continue
        bits = [i for i in range(t) if (m >> i) & 1]
        conj = out.var(bits[0])
        for b in bits[1:]:
            conj = out.binary("AND", conj, out.var(b))
        add_term(conj, c_u64)

    out.root = acc if acc is not None else out.const(0)
    out = out.compact()
    dt_ms = (time.perf_counter() - t0) * 1000.0

    # Must pass BOTH 64-probe AND exact Bitwuzla proof (catches all non-linear/shift expressions immediately!)
    st, proven = verify_equiv_exact(tgt, out, timeout_ms=(2000 if out.size() <= tgt.size() + 4 else 50), X_probe=X_probe)
    solved = proven and (out.size() <= tgt.size() + 2)
    return {
        "solved": solved,
        "proven": proven,
        "out_size": out.size() if proven else obf.size(),
        "in_size": obf.size(),
        "tgt_size": tgt.size(),
        "ms": dt_ms,
        "status": st,
    }

# ==============================================================================
# SENTINEL S4: GENUINE STRONG UNGUIDED RUST `egglog 14.0.0` EQUALITY SATURATION
# ==============================================================================
def _egglog_worker(args):
    """Run egglog in an isolated subprocess so strict wall-clock timeouts & memory caps are 100% enforceable."""
    nodes_raw, root_id, n_vars, max_iters, q_out = args
    t0 = time.perf_counter()
    try:
        from egglog import EGraph, Expr, BigInt, BigIntLike, i64, i64Like, StringLike, rewrite, ruleset, eq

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

        # Comprehensive 60+ rule MBA + Bit-Shift + Rotation + Algebraic Simplification Ruleset (Exact mod 2^64 BigInt!)
        rs = ruleset()
        @rs.register
        def _(a: E, b: E, c: E, x: BigInt, y: BigInt, s1: i64, s2: i64):
            # 1) Commutativity & Associativity (core AC matching for scrambled ASTs)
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

            # 2) Identities & Self-Cancellations
            yield rewrite(E.add(a, E(ZERO_B))).to(a)
            yield rewrite(E.sub(a, E(ZERO_B))).to(a)
            yield rewrite(E.sub(a, a)).to(E(ZERO_B))
            yield rewrite(E.add(a, E.neg(a))).to(E(ZERO_B))
            yield rewrite(E.sub(a, E.neg(b))).to(E.add(a, b))
            yield rewrite(E.add(a, E.neg(b))).to(E.sub(a, b))
            yield rewrite(E.neg(E.neg(a))).to(a)
            yield rewrite(E.bnot(E.bnot(a))).to(a)
            yield rewrite(E.mul(a, E(ONE_B))).to(a)
            yield rewrite(E.mul(a, E(ZERO_B))).to(E(ZERO_B))
            yield rewrite(E.bxor(a, a)).to(E(ZERO_B))
            yield rewrite(E.bxor(a, E(ZERO_B))).to(a)
            yield rewrite(E.bxor(a, E(M64_B))).to(E.bnot(a))
            yield rewrite(E.band(a, a)).to(a)
            yield rewrite(E.band(a, E(ZERO_B))).to(E(ZERO_B))
            yield rewrite(E.band(a, E(M64_B))).to(a)
            yield rewrite(E.bor(a, a)).to(a)
            yield rewrite(E.bor(a, E(ZERO_B))).to(a)
            yield rewrite(E.bor(a, E(M64_B))).to(E(M64_B))
            yield rewrite(E.bnot(E.bor(E.bnot(a), E.bnot(b)))).to(E.band(a, b))
            yield rewrite(E.bnot(E.band(E.bnot(a), E.bnot(b)))).to(E.bor(a, b))
            yield rewrite(E.sub(E.neg(a), E(ONE_B))).to(E.bnot(a))
            yield rewrite(E.add(E.bnot(a), E(ONE_B))).to(E.neg(a))
            yield rewrite(E.add(E.add(a, E.bnot(b)), E(ONE_B))).to(E.sub(a, b))
            yield rewrite(E.add(a, E.add(E.bnot(b), E(ONE_B)))).to(E.sub(a, b))

            # 3) Core Inverse MBA Rules (both 2* and SHL(.,1) forms!)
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

            # 4) Non-Polynomial Bit-Shift, Rotation, Bit-Slice & Involution Rules!
            yield rewrite(E.mul(E(TWO_B), a)).to(E.shl(a, 1))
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
            # Bit-slice merge: (a & x) + (a & y) -> a when (x ^ y) == M64
            yield rewrite(E.add(E.band(a, E(x)), E.band(a, E(y)))).to(a, eq(x ^ y).to(M64_B))
            # Affine factor & multiply folding (exact mod 2^64 via BigInt!)
            yield rewrite(E.add(E.mul(E(x), a), E.mul(E(x), b))).to(E.mul(E(x), E.add(a, b)))
            yield rewrite(E.mul(E(x), E.mul(E(y), a))).to(E.mul(E((x * y) & M64_B), a))
            # Bitwise involution B_s(B_s(a)) -> a for s >= 32
            yield rewrite(E.bxor(E.bxor(a, E.shl(a, s1)), E.shl(E.bxor(a, E.shl(a, s1)), s1))).to(a, s1 >= 32)
            # Constant folding (exact mod 2^64 via BigInt — ZERO overflow panics!)
            yield rewrite(E.add(E(x), E(y))).to(E((x + y) & M64_B))
            yield rewrite(E.sub(E(x), E(y))).to(E((x + MOD64_B - y) & M64_B))
            yield rewrite(E.mul(E(x), E(y))).to(E((x * y) & M64_B))
            yield rewrite(E.bxor(E(x), E(y))).to(E(x ^ y))
            yield rewrite(E.band(E(x), E(y))).to(E(x & y))
            yield rewrite(E.bor(E(x), E(y))).to(E(x | y))
            yield rewrite(E.bnot(E(x))).to(E(x ^ M64_B))
            yield rewrite(E.neg(E(x))).to(E((MOD64_B - x) & M64_B))

        eg = EGraph()
        exprs = [None] * len(nodes_raw)
        for u, (op, lhs, rhs, val) in enumerate(nodes_raw):
            if op == "VAR":     exprs[u] = E.var(f"x{lhs}")
            elif op == "CONST": exprs[u] = E(BigInt.from_string(str(int(val) & M64)))
            elif op == "NOT":   exprs[u] = E.bnot(exprs[lhs])
            elif op == "NEG":   exprs[u] = E.neg(exprs[lhs])
            elif op == "SHL":   exprs[u] = E.shl(exprs[lhs], rhs)
            elif op == "LSHR":  exprs[u] = E.lshr(exprs[lhs], rhs)
            elif op == "ROTL":  exprs[u] = E.rotl(exprs[lhs], rhs)
            elif op == "ADD":   exprs[u] = E.add(exprs[lhs], exprs[rhs])
            elif op == "SUB":   exprs[u] = E.sub(exprs[lhs], exprs[rhs])
            elif op == "MUL":   exprs[u] = E.mul(exprs[lhs], exprs[rhs])
            elif op == "XOR":   exprs[u] = E.bxor(exprs[lhs], exprs[rhs])
            elif op == "AND":   exprs[u] = E.band(exprs[lhs], exprs[rhs])
            elif op == "OR":    exprs[u] = E.bor(exprs[lhs], exprs[rhs])
            exprs[u] = eg.let(f"n{u}", exprs[u])

        eg.run(rs * max_iters)
        extracted = str(eg.extract(exprs[root_id]))
        dt_ms = (time.perf_counter() - t0) * 1000.0
        q_out.put(("OK", extracted, dt_ms))
    except Exception as ex:
        q_out.put((f"ERR:{type(ex).__name__}:{ex}", "", (time.perf_counter() - t0) * 1000.0))

def _parse_egglog_str_to_dag(s: str, n_vars: int) -> ExprDAG:
    """Parse extracted egglog string (single expr or multiline CSE `_E_1 = ...\\n...`) back into exact ExprDAG."""
    import ast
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
                    name = ast.literal_eval(node.args[0])
                    return dag.var(int(name[1:]))
                if m == "bnot": return dag.unary("NOT", build(node.args[0]))
                if m == "neg":  return dag.unary("NEG", build(node.args[0]))
                if m in ("shl", "lshr", "rotl"):
                    k = int(ast.literal_eval(node.args[1]))
                    return dag.unary(m.upper(), build(node.args[0]), k)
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
            raise ValueError(f"Unsupported egglog statement: {ast.dump(stmt)}")
    if root_id is None:
        raise ValueError("No root expression found in egglog output")
    dag.root = root_id
    return dag.compact()

def run_sentinel_s4_egglog(obf: ExprDAG, tgt: ExprDAG, X_probe: np.ndarray,
                           max_iters: int = 4, timeout_s: float = 0.5) -> dict:
    """Run unguided Rust egglog 14.0.0 under strict wall-clock budget, verify extraction with exact Bitwuzla!"""
    nodes_raw = [(nd.op, nd.lhs, nd.rhs, nd.val) for nd in obf.nodes]
    q = mp.Queue()
    p = mp.Process(target=_egglog_worker, args=((nodes_raw, obf.root, obf.n_vars, max_iters, q),))
    p.start()
    p.join(timeout=timeout_s)
    if p.is_alive():
        p.terminate(); p.join()
        return {"solved": False, "proven": False, "out_size": obf.size(), "in_size": obf.size(),
                "tgt_size": tgt.size(), "ms": timeout_s * 1000.0, "status": "TIMEOUT"}
    if q.empty():
        return {"solved": False, "proven": False, "out_size": obf.size(), "in_size": obf.size(),
                "tgt_size": tgt.size(), "ms": timeout_s * 1000.0, "status": "CRASH"}
    st_w, ext_str, dt_ms = q.get()
    if st_w != "OK":
        return {"solved": False, "proven": False, "out_size": obf.size(), "in_size": obf.size(),
                "tgt_size": tgt.size(), "ms": dt_ms, "status": st_w}
    try:
        out_dag = _parse_egglog_str_to_dag(ext_str, obf.n_vars)
    except Exception as ex:
        return {"solved": False, "proven": False, "out_size": obf.size(), "in_size": obf.size(),
                "tgt_size": tgt.size(), "ms": dt_ms, "status": f"PARSE_ERR:{ex}"}
    st_v, proven = verify_equiv_exact(tgt, out_dag, timeout_ms=1000, X_probe=X_probe)
    solved = proven and (out_dag.size() <= tgt.size() + 2)
    return {
        "solved": solved,
        "proven": proven,
        "out_size": out_dag.size() if proven else obf.size(),
        "in_size": obf.size(),
        "tgt_size": tgt.size(),
        "ratio": (out_dag.size() / max(1, obf.size())) if proven else 1.0,
        "ms": dt_ms,
        "status": st_v,
        "ext_str": ext_str[:80],
    }
