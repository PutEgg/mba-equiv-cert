"""In-process Python API SMT translators and verifiers for Bitwuzla (A0), Z3 (A1), and cvc5 (A2)."""

from __future__ import annotations

import threading
import time
from dataclasses import dataclass
from typing import Dict, List, Optional

import bitwuzla
import cvc5
import z3

from src.eval_ref import eval_dag_scalar
from src.ir import ExprDAG, align_var_names


@dataclass
class SMTResult:
    verdict: str  # "PROVED_EQUAL", "REFUTED", "UNKNOWN"
    reason: Optional[str]  # None, "timeout", "solver_unknown", "error:..."
    counterexample: Optional[Dict[str, int]]
    elapsed_ms: float
    solver: str
    config: str


def prove_bitwuzla(
    d1: ExprDAG,
    d2: ExprDAG,
    w: int = 64,
    timeout_ms: int = 10_000,
    config: str = "default",
) -> SMTResult:
    """A0: Bitwuzla 0.11.0 in-process Python API.

    Note: In Bitwuzla 0.11.0, ABSTRACTION=True and ABSTRACTION_BV_MUL=True are already ON by default.
    Supported configs: 'default', 'no_abstraction' (ABSTRACTION=False),
    'abstraction_eager' (also ABSTRACTION_BV_ADD + INITIAL_LEMMAS + EAGER_REFINE).
    """
    t0 = time.perf_counter()
    d1, d2, names = align_var_names(d1, d2)
    mask = (1 << w) - 1
    try:
        opts = bitwuzla.Options()
        opts.set(bitwuzla.Option.PRODUCE_MODELS, True)
        opts.set(bitwuzla.Option.TIME_LIMIT_PER, int(timeout_ms))
        if config == "no_abstraction":
            opts.set(bitwuzla.Option.ABSTRACTION, False)
        elif config in ("abstraction", "abstraction_eager"):
            opts.set(bitwuzla.Option.ABSTRACTION, True)
            opts.set(bitwuzla.Option.ABSTRACTION_BV_MUL, True)
            opts.set(bitwuzla.Option.ABSTRACTION_BV_ADD, True)
            opts.set(bitwuzla.Option.ABSTRACTION_INITIAL_LEMMAS, True)
            opts.set(bitwuzla.Option.ABSTRACTION_EAGER_REFINE, True)
        elif config != "default":
            raise ValueError(f"Unknown bitwuzla config: {config}")

        tm = bitwuzla.TermManager()
        bv_sort = tm.mk_bv_sort(w)
        bvars = [tm.mk_const(bv_sort, nm) for nm in names]

        def build(dag: ExprDAG):
            vals: Dict[int, bitwuzla.Term] = {}
            for u in dag.reachable_nodes():
                nd = dag.nodes[u]
                op = nd.op
                if op == "VAR":
                    vals[u] = bvars[nd.lhs]
                elif op == "CONST":
                    vals[u] = tm.mk_bv_value(bv_sort, nd.val & mask)
                elif op == "NEG":
                    vals[u] = tm.mk_term(bitwuzla.Kind.BV_NEG, [vals[nd.lhs]])
                elif op == "NOT":
                    vals[u] = tm.mk_term(bitwuzla.Kind.BV_NOT, [vals[nd.lhs]])
                elif op == "ADD":
                    vals[u] = tm.mk_term(bitwuzla.Kind.BV_ADD, [vals[nd.lhs], vals[nd.rhs]])
                elif op == "SUB":
                    vals[u] = tm.mk_term(bitwuzla.Kind.BV_SUB, [vals[nd.lhs], vals[nd.rhs]])
                elif op == "MUL":
                    vals[u] = tm.mk_term(bitwuzla.Kind.BV_MUL, [vals[nd.lhs], vals[nd.rhs]])
                elif op == "AND":
                    vals[u] = tm.mk_term(bitwuzla.Kind.BV_AND, [vals[nd.lhs], vals[nd.rhs]])
                elif op == "OR":
                    vals[u] = tm.mk_term(bitwuzla.Kind.BV_OR, [vals[nd.lhs], vals[nd.rhs]])
                elif op == "XOR":
                    vals[u] = tm.mk_term(bitwuzla.Kind.BV_XOR, [vals[nd.lhs], vals[nd.rhs]])
                elif op == "SHL":
                    vals[u] = tm.mk_term(bitwuzla.Kind.BV_SHL, [vals[nd.lhs], vals[nd.rhs]])
                elif op == "LSHR":
                    vals[u] = tm.mk_term(bitwuzla.Kind.BV_SHR, [vals[nd.lhs], vals[nd.rhs]])
                elif op == "ROTL":
                    vals[u] = tm.mk_term(bitwuzla.Kind.BV_ROL, [vals[nd.lhs], vals[nd.rhs]])
                elif op == "ROTR":
                    vals[u] = tm.mk_term(bitwuzla.Kind.BV_ROR, [vals[nd.lhs], vals[nd.rhs]])
                elif op == "UDIV":
                    vals[u] = tm.mk_term(bitwuzla.Kind.BV_UDIV, [vals[nd.lhs], vals[nd.rhs]])
                elif op == "UREM":
                    vals[u] = tm.mk_term(bitwuzla.Kind.BV_UREM, [vals[nd.lhs], vals[nd.rhs]])
                else:
                    raise ValueError(f"Unsupported op {op}")
            return vals[dag.root]

        solver = bitwuzla.Bitwuzla(tm, opts)
        e1 = build(d1)
        e2 = build(d2)
        solver.assert_formula(tm.mk_term(bitwuzla.Kind.DISTINCT, [e1, e2]))
        res = solver.check_sat()
        ms = (time.perf_counter() - t0) * 1000.0
        if res == bitwuzla.Result.UNSAT:
            return SMTResult("PROVED_EQUAL", None, None, ms, "bitwuzla", config)
        if res == bitwuzla.Result.SAT:
            cex = {nm: int(solver.get_value(v).value(10)) for nm, v in zip(names, bvars)}
            env = [cex[nm] for nm in names]
            assert eval_dag_scalar(d1, env, w) != eval_dag_scalar(d2, env, w), "Bitwuzla SAT cex mismatch"
            return SMTResult("REFUTED", None, cex, ms, "bitwuzla", config)
        reason = "timeout" if ms >= timeout_ms * 0.9 else "solver_unknown"
        return SMTResult("UNKNOWN", reason, None, ms, "bitwuzla", config)
    except Exception as exc:
        ms = (time.perf_counter() - t0) * 1000.0
        return SMTResult("UNKNOWN", f"error:{type(exc).__name__}:{str(exc)[:80]}", None, ms, "bitwuzla", config)


def prove_z3(
    d1: ExprDAG,
    d2: ExprDAG,
    w: int = 64,
    timeout_ms: int = 10_000,
    config: str = "default",
) -> SMTResult:
    """A1: Z3 5.4.1.0 in-process Python API (config='default' or 'intblast').

    Note: In Z3 5.4.1.0, smt.bv.solver=1 (PolySAT) reports 'polysat solver is not integrated'.
    smt.bv.solver=2 (intblast) requires both sat.smt=True and bypassing default qfbv bit-blasting
    via z3.Tactic('sat', ctx=ctx).solver().
    """
    t0 = time.perf_counter()
    d1, d2, names = align_var_names(d1, d2)
    mask = (1 << w) - 1
    if config == "polysat":
        z3.set_param("sat.smt", True)
        z3.set_param("smt.bv.solver", 1)
    elif config == "intblast":
        z3.set_param("sat.smt", True)
        z3.set_param("smt.bv.solver", 2)
    elif config == "default":
        z3.set_param("sat.smt", False)
        z3.set_param("smt.bv.solver", 0)
    else:
        raise ValueError(f"Unknown z3 config: {config}")

    ctx = z3.Context()
    timer = threading.Timer(max(0.05, timeout_ms / 1000.0), ctx.interrupt)
    timer.daemon = True
    timer.start()
    try:
        zvars = [z3.BitVec(nm, w, ctx=ctx) for nm in names]

        def build(dag: ExprDAG):
            vals: Dict[int, z3.BitVecRef] = {}
            for u in dag.reachable_nodes():
                nd = dag.nodes[u]
                op = nd.op
                if op == "VAR":
                    vals[u] = zvars[nd.lhs]
                elif op == "CONST":
                    vals[u] = z3.BitVecVal(nd.val & mask, w, ctx=ctx)
                elif op == "NEG":
                    vals[u] = -vals[nd.lhs]
                elif op == "NOT":
                    vals[u] = ~vals[nd.lhs]
                elif op == "ADD":
                    vals[u] = vals[nd.lhs] + vals[nd.rhs]
                elif op == "SUB":
                    vals[u] = vals[nd.lhs] - vals[nd.rhs]
                elif op == "MUL":
                    vals[u] = vals[nd.lhs] * vals[nd.rhs]
                elif op == "AND":
                    vals[u] = vals[nd.lhs] & vals[nd.rhs]
                elif op == "OR":
                    vals[u] = vals[nd.lhs] | vals[nd.rhs]
                elif op == "XOR":
                    vals[u] = vals[nd.lhs] ^ vals[nd.rhs]
                elif op == "SHL":
                    vals[u] = vals[nd.lhs] << vals[nd.rhs]
                elif op == "LSHR":
                    vals[u] = z3.LShR(vals[nd.lhs], vals[nd.rhs])
                elif op == "ROTL":
                    vals[u] = z3.RotateLeft(vals[nd.lhs], vals[nd.rhs])
                elif op == "ROTR":
                    vals[u] = z3.RotateRight(vals[nd.lhs], vals[nd.rhs])
                elif op == "UDIV":
                    vals[u] = z3.UDiv(vals[nd.lhs], vals[nd.rhs])
                elif op == "UREM":
                    vals[u] = z3.URem(vals[nd.lhs], vals[nd.rhs])
                else:
                    raise ValueError(f"Unsupported op {op}")
            return vals[dag.root]

        if config in ("intblast", "polysat"):
            s = z3.Tactic("sat", ctx=ctx).solver()
        else:
            s = z3.Solver(ctx=ctx)
        s.set("timeout", int(timeout_ms))

        s.add(build(d1) != build(d2))
        res = s.check()
        ms = (time.perf_counter() - t0) * 1000.0
        if res == z3.unsat:
            return SMTResult("PROVED_EQUAL", None, None, ms, "z3", config)
        if res == z3.sat:
            m = s.model()
            cex = {}
            for nm, v in zip(names, zvars):
                mv = m.eval(v, model_completion=True)
                cex[nm] = mv.as_long() & mask
            env = [cex[nm] for nm in names]
            assert eval_dag_scalar(d1, env, w) != eval_dag_scalar(d2, env, w), "Z3 SAT cex mismatch"
            return SMTResult("REFUTED", None, cex, ms, "z3", config)
        ru = s.reason_unknown().lower()
        reason = "timeout" if (ms >= timeout_ms * 0.9 or "canceled" in ru or "interrupted" in ru) else "solver_unknown"
        return SMTResult("UNKNOWN", reason, None, ms, "z3", config)
    except Exception as exc:
        ms = (time.perf_counter() - t0) * 1000.0
        return SMTResult("UNKNOWN", f"error:{type(exc).__name__}:{str(exc)[:80]}", None, ms, "z3", config)
    finally:
        timer.cancel()
        if config != "default":
            z3.set_param("sat.smt", False)
            z3.set_param("smt.bv.solver", 0)


def prove_cvc5(
    d1: ExprDAG,
    d2: ExprDAG,
    w: int = 64,
    timeout_ms: int = 10_000,
    config: str = "default",
) -> SMTResult:
    """A2: cvc5 1.4.2 in-process Python API (config='default', 'intblast'/'intblast_iand', 'intblast_bv')."""
    t0 = time.perf_counter()
    d1, d2, names = align_var_names(d1, d2)
    mask = (1 << w) - 1
    try:
        tm = cvc5.TermManager()
        s = cvc5.Solver(tm)
        s.setOption("produce-models", "true")
        s.setOption("tlimit", str(int(timeout_ms)))
        s.setOption("tlimit-per", str(int(timeout_ms)))
        if config in ("intblast", "intblast_iand"):
            s.setOption("solve-bv-as-int", "iand")
            s.setLogic("ALL")
        elif config == "intblast_bv":
            s.setOption("solve-bv-as-int", "bv")
            s.setLogic("ALL")
        elif config == "default":
            s.setLogic("QF_BV")
        else:
            raise ValueError(f"Unknown cvc5 config: {config}")

        bv_sort = tm.mkBitVectorSort(w)
        cvars = [tm.mkConst(bv_sort, nm) for nm in names]
        K = cvc5.Kind

        def build(dag: ExprDAG):
            vals: Dict[int, cvc5.Term] = {}
            for u in dag.reachable_nodes():
                nd = dag.nodes[u]
                op = nd.op
                if op == "VAR":
                    vals[u] = cvars[nd.lhs]
                elif op == "CONST":
                    vals[u] = tm.mkBitVector(w, nd.val & mask)
                elif op == "NEG":
                    vals[u] = tm.mkTerm(K.BITVECTOR_NEG, vals[nd.lhs])
                elif op == "NOT":
                    vals[u] = tm.mkTerm(K.BITVECTOR_NOT, vals[nd.lhs])
                elif op == "ADD":
                    vals[u] = tm.mkTerm(K.BITVECTOR_ADD, vals[nd.lhs], vals[nd.rhs])
                elif op == "SUB":
                    vals[u] = tm.mkTerm(K.BITVECTOR_SUB, vals[nd.lhs], vals[nd.rhs])
                elif op == "MUL":
                    vals[u] = tm.mkTerm(K.BITVECTOR_MULT, vals[nd.lhs], vals[nd.rhs])
                elif op == "AND":
                    vals[u] = tm.mkTerm(K.BITVECTOR_AND, vals[nd.lhs], vals[nd.rhs])
                elif op == "OR":
                    vals[u] = tm.mkTerm(K.BITVECTOR_OR, vals[nd.lhs], vals[nd.rhs])
                elif op == "XOR":
                    vals[u] = tm.mkTerm(K.BITVECTOR_XOR, vals[nd.lhs], vals[nd.rhs])
                elif op == "SHL":
                    vals[u] = tm.mkTerm(K.BITVECTOR_SHL, vals[nd.lhs], vals[nd.rhs])
                elif op == "LSHR":
                    vals[u] = tm.mkTerm(K.BITVECTOR_LSHR, vals[nd.lhs], vals[nd.rhs])
                elif op == "UDIV":
                    vals[u] = tm.mkTerm(K.BITVECTOR_UDIV, vals[nd.lhs], vals[nd.rhs])
                elif op == "UREM":
                    vals[u] = tm.mkTerm(K.BITVECTOR_UREM, vals[nd.lhs], vals[nd.rhs])
                elif op in ("ROTL", "ROTR"):
                    # Express variable rotate using mod-w shifts
                    a = vals[nd.lhs]
                    b = vals[nd.rhs]
                    bw = tm.mkBitVector(w, w)
                    sh = tm.mkTerm(K.BITVECTOR_UREM, b, bw)
                    inv = tm.mkTerm(K.BITVECTOR_SUB, bw, sh)
                    if op == "ROTL":
                        vals[u] = tm.mkTerm(
                            K.BITVECTOR_OR,
                            tm.mkTerm(K.BITVECTOR_SHL, a, sh),
                            tm.mkTerm(K.BITVECTOR_LSHR, a, inv),
                        )
                    else:
                        vals[u] = tm.mkTerm(
                            K.BITVECTOR_OR,
                            tm.mkTerm(K.BITVECTOR_LSHR, a, sh),
                            tm.mkTerm(K.BITVECTOR_SHL, a, inv),
                        )
                else:
                    raise ValueError(f"Unsupported op {op}")
            return vals[dag.root]

        s.assertFormula(tm.mkTerm(K.DISTINCT, build(d1), build(d2)))
        res = s.checkSat()
        ms = (time.perf_counter() - t0) * 1000.0
        if res.isUnsat():
            return SMTResult("PROVED_EQUAL", None, None, ms, "cvc5", config)
        if res.isSat():
            cex = {nm: int(s.getValue(v).getBitVectorValue(10)) & mask for nm, v in zip(names, cvars)}
            env = [cex[nm] for nm in names]
            assert eval_dag_scalar(d1, env, w) != eval_dag_scalar(d2, env, w), "cvc5 SAT cex mismatch"
            return SMTResult("REFUTED", None, cex, ms, "cvc5", config)
        reason = "timeout" if ms >= timeout_ms * 0.9 else "solver_unknown"
        return SMTResult("UNKNOWN", reason, None, ms, "cvc5", config)
    except Exception as exc:
        ms = (time.perf_counter() - t0) * 1000.0
        return SMTResult("UNKNOWN", f"error:{type(exc).__name__}:{str(exc)[:80]}", None, ms, "cvc5", config)
