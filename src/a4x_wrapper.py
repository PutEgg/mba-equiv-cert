"""Reference arm A4x wrapping the read-only snapshot of mba_neurosym_lab@7fcd258 proof_cert.py.

Per DIRECTIVE_01 Revision D:
  - Runs strictly from third_party/mba_neurosym_snapshot/ inside carry_automata_lab/.venv
  - Enables ONLY certificate types that do NOT invoke any SMT solver (Bitwuzla/Z3/cvc5).
  - Hard-disables SMT helper functions inside the loaded snapshot so zero SMT calls can occur.
"""

from __future__ import annotations

import importlib
import sys
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Dict, Optional

import numpy as np

from src.ir import ExprDAG, align_var_names

_SNAP_DIR = Path(__file__).resolve().parent.parent / "third_party" / "mba_neurosym_snapshot"
_LOADED = False
_MODS: Dict[str, object] = {}


@dataclass
class A4xResult:
    verdict: str  # "PROVED_EQUAL", "REFUTED", "UNKNOWN"
    reason: Optional[str]
    cert_rule: Optional[str]
    elapsed_ms: float


def _load_snapshot() -> None:
    global _LOADED
    if _LOADED:
        return
    if not _SNAP_DIR.exists():
        raise RuntimeError(f"Snapshot directory missing: {_SNAP_DIR}")
    snap_str = str(_SNAP_DIR)
    if snap_str not in sys.path:
        sys.path.insert(0, snap_str)

    mba_ir = importlib.import_module("mba_ir")
    sym_v3 = importlib.import_module("symbolic_v3_engine")
    proof_chain = importlib.import_module("proof_chain")
    proof_cert = importlib.import_module("proof_cert")

    def _forbid_smt(*args, **kwargs):
        raise RuntimeError("SMT solver invocation is forbidden in A4x")

    # Physically lock out SMT calls inside the snapshot modules
    mba_ir.verify_equiv_exact = _forbid_smt
    sym_v3.verify_equiv_exact = _forbid_smt
    proof_chain.verify_equiv_exact = _forbid_smt
    proof_cert.verify_equiv_exact = _forbid_smt
    proof_cert._z3_prove_dag_equiv_direct = _forbid_smt
    proof_cert._z3_check_smtlib2_unsat = _forbid_smt

    _MODS["mba_ir"] = mba_ir
    _MODS["sym_v3"] = sym_v3
    _MODS["proof_chain"] = proof_chain
    _MODS["proof_cert"] = proof_cert
    _LOADED = True


def _to_snap_dag(dag: ExprDAG, n_vars: int):
    """Translate our ExprDAG into snapshot's mba_ir.ExprDAG (64-bit). Returns None if op unsupported."""
    mba_ir = _MODS["mba_ir"]
    M64 = mba_ir.M64
    out = mba_ir.ExprDAG(max(n_vars, 1), dedup=True)
    o2n: Dict[int, int] = {}
    const_vals: Dict[int, Optional[int]] = {}
    for u in dag.reachable_nodes():
        nd = dag.nodes[u]
        op = nd.op
        if op == "VAR":
            o2n[u] = out.var(nd.lhs)
            const_vals[u] = None
        elif op == "CONST":
            v = nd.val & M64
            o2n[u] = out.const(v)
            const_vals[u] = v
        elif op in ("NEG", "NOT"):
            o2n[u] = out.unary(op, o2n[nd.lhs])
            cv = const_vals[nd.lhs]
            const_vals[u] = None if cv is None else ((-cv if op == "NEG" else ~cv) & M64)
        elif op in ("ADD", "SUB", "MUL", "AND", "OR", "XOR"):
            o2n[u] = out.binary(op, o2n[nd.lhs], o2n[nd.rhs])
            cl, cr = const_vals[nd.lhs], const_vals[nd.rhs]
            if cl is not None and cr is not None:
                if op == "ADD":
                    const_vals[u] = (cl + cr) & M64
                elif op == "SUB":
                    const_vals[u] = (cl - cr) & M64
                elif op == "MUL":
                    const_vals[u] = (cl * cr) & M64
                elif op == "AND":
                    const_vals[u] = cl & cr
                elif op == "OR":
                    const_vals[u] = cl | cr
                else:
                    const_vals[u] = cl ^ cr
            else:
                const_vals[u] = None
        elif op in ("SHL", "LSHR", "ROTL"):
            cr = const_vals[nd.rhs]
            if cr is None or cr >= 64:
                return None
            o2n[u] = out.unary(op, o2n[nd.lhs], int(cr))
            const_vals[u] = None
        else:
            # UDIV, UREM, ROTR not supported in mba_neurosym_lab mba_ir.ExprDAG
            return None
    out.root = o2n[dag.root]
    return out.compact()


_X_PROBE_CACHE: Dict[int, np.ndarray] = {}


def _get_probe(n_vars: int) -> np.ndarray:
    nv = max(n_vars, 1)
    arr = _X_PROBE_CACHE.get(nv)
    if arr is None:
        arr = np.random.default_rng(20261201).integers(0, 1 << 64, size=(nv, 64), dtype=np.uint64)
        _X_PROBE_CACHE[nv] = arr
    return arr


def prove_a4x(d1: ExprDAG, d2: ExprDAG, timeout_s: float = 10.0, skip_entry_probes: bool = False) -> A4xResult:
    """Run strictly non-SMT certificate rules from mba_neurosym_lab@7fcd258 proof_cert.py."""
    t0 = time.perf_counter()
    _load_snapshot()
    sym_v3 = _MODS["sym_v3"]
    proof_cert = _MODS["proof_cert"]
    proof_chain = _MODS["proof_chain"]

    d1, d2, names = align_var_names(d1, d2)
    nv = max(len(names), 1)
    try:
        sd1 = _to_snap_dag(d1, nv)
        sd2 = _to_snap_dag(d2, nv)
    except Exception:
        return A4xResult("UNKNOWN", "abstract_conflict", None, (time.perf_counter() - t0) * 1000.0)

    if sd1 is None or sd2 is None:
        return A4xResult("UNKNOWN", "abstract_conflict", None, (time.perf_counter() - t0) * 1000.0)

    # 1. Exact Structural Identity
    if sym_v3.dags_structurally_equal(sd1, sd2):
        return A4xResult("PROVED_EQUAL", None, "STRUCTURAL_IDENTITY", (time.perf_counter() - t0) * 1000.0)

    # Fast probe refutation (counterexample verified by snapshot evaluator!)
    X_probe = _get_probe(nv)
    if not skip_entry_probes:
        v1 = sd1.eval_root(X_probe)
        v2 = sd2.eval_root(X_probe)
        if not np.array_equal(v1, v2):
            return A4xResult("REFUTED", None, "PROBE_COUNTEREXAMPLE", (time.perf_counter() - t0) * 1000.0)

    # 2. Strict 2-Layer Zhou Linear-MBA Theorem (max_vars=10 in snapshot)
    if sym_v3.verify_linear_mba_exact_theorem(sd1, sd2):
        return A4xResult("PROVED_EQUAL", None, "STRICT_2LAYER_LINEAR_MBA", (time.perf_counter() - t0) * 1000.0)

    # 3. Shared Nonlinear Subterm Abstraction -> Strict 2-Layer Linear-MBA Theorem
    ab = proof_cert._build_abstracted_pair(sd1, sd2)
    if ab is not None:
        a1, a2, _ = ab
        if sym_v3.verify_linear_mba_exact_theorem(a1, a2):
            return A4xResult("PROVED_EQUAL", None, "CONGRUENCE_ABSTRACTION+LINEAR_THM", (time.perf_counter() - t0) * 1000.0)

    # 4. Non-SMT Ring & Disjoint-Bitmask Reassembly (canon_dags=[] guarantees zero SMT calls)
    if (time.perf_counter() - t0) < timeout_s:
        try:
            r1, _, _, n_p1 = proof_chain._step3_ring_and_disjoint_mask_reassemble(sd1, X_probe, canon_dags=[])
            r2, _, _, n_p2 = proof_chain._step3_ring_and_disjoint_mask_reassemble(sd2, X_probe, canon_dags=[])
            if n_p1 == 0 and n_p2 == 0:
                if sym_v3.dags_structurally_equal(r1, r2):
                    return A4xResult("PROVED_EQUAL", None, "RING_AND_DISJOINT_MASK+STRUCTURAL_ID", (time.perf_counter() - t0) * 1000.0)
                if sym_v3.verify_linear_mba_exact_theorem(r1, r2):
                    return A4xResult("PROVED_EQUAL", None, "RING_AND_DISJOINT_MASK+LINEAR_THM", (time.perf_counter() - t0) * 1000.0)
                ab2 = proof_cert._build_abstracted_pair(r1, r2)
                if ab2 is not None and sym_v3.verify_linear_mba_exact_theorem(ab2[0], ab2[1]):
                    return A4xResult("PROVED_EQUAL", None, "RING_AND_DISJOINT_MASK+CONGRUENCE_ABSTR", (time.perf_counter() - t0) * 1000.0)
        except Exception:
            pass

    # 5. Non-SMT Universal Algebraic E-Graph pass (RS_V3_NO_AC) on moderate DAGs -> structural/linear/abstraction
    if (time.perf_counter() - t0) < timeout_s and max(sd1.size(), sd2.size()) <= 400:
        try:
            u1 = proof_chain._global_universal_reductive_pass(sd1, budget_ms=min(80.0, timeout_s * 500.0))
            u2 = proof_chain._global_universal_reductive_pass(sd2, budget_ms=min(80.0, timeout_s * 500.0))
            if sym_v3.dags_structurally_equal(u1, u2):
                return A4xResult("PROVED_EQUAL", None, "UNIV_ALGEBRAIC_RULES+STRUCTURAL_ID", (time.perf_counter() - t0) * 1000.0)
            if sym_v3.verify_linear_mba_exact_theorem(u1, u2):
                return A4xResult("PROVED_EQUAL", None, "UNIV_ALGEBRAIC_RULES+LINEAR_THM", (time.perf_counter() - t0) * 1000.0)
            ab3 = proof_cert._build_abstracted_pair(u1, u2)
            if ab3 is not None and sym_v3.verify_linear_mba_exact_theorem(ab3[0], ab3[1]):
                return A4xResult("PROVED_EQUAL", None, "UNIV_ALGEBRAIC_RULES+CONGRUENCE_ABSTR", (time.perf_counter() - t0) * 1000.0)
        except Exception:
            pass

    elapsed_ms = (time.perf_counter() - t0) * 1000.0
    reason = "timeout" if elapsed_ms >= timeout_s * 1000.0 else "abstract_conflict"
    return A4xResult("UNKNOWN", reason, None, elapsed_ms)
