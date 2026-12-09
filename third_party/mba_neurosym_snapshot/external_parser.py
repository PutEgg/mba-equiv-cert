"""
Robust Expression Parser for Public External MBA Datasets (GAMBA, QSynth/Tigress, Syntia, LOKI, PLDI MBA-Solver).
Parses standard C/Python bitwise-arithmetic syntax (+, -, *, &, |, ^, ~, <<, >>, **, unary +/-) into exact
64-bit `ExprDAG` with canonical variable mapping `var_names -> VAR(0..t-1)`!
"""
from __future__ import annotations
import ast
from typing import Dict, List, Optional, Tuple
from mba_ir import ExprDAG, M64


def parse_expr_to_dag(expr_str: str, var_map: Optional[Dict[str, int]] = None) -> Tuple[ExprDAG, Dict[str, int]]:
    """Parse a single C/Python MBA expression string into a 64-bit `ExprDAG`."""
    tree = ast.parse(expr_str.strip(), mode="eval").body
    vmap: Dict[str, int] = dict(var_map) if var_map is not None else {}

    # Pre-scan variable names in deterministic sorted order if var_map not supplied
    _FUNC_NAMES = {"rotl64", "rotr64", "ROTL", "ROTR"}
    if var_map is None:
        names = sorted({n.id for n in ast.walk(tree) if isinstance(n, ast.Name) and n.id not in _FUNC_NAMES})
        vmap = {nm: i for i, nm in enumerate(names)}

    dag = ExprDAG(n_vars=max(1, len(vmap)), dedup=True)

    def build(node) -> int:
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id in _FUNC_NAMES:
            if len(node.args) != 2:
                raise ValueError(f"Rotate call requires 2 args: {ast.dump(node)}")
            arg0 = build(node.args[0])
            k = int(ast.literal_eval(node.args[1])) % 64
            if node.func.id in ("rotr64", "ROTR"):
                k = (64 - k) % 64
            return arg0 if k == 0 else dag.unary("ROTL", arg0, k)
        if isinstance(node, ast.Constant) and isinstance(node.value, int):
            return dag.const(int(node.value) & M64)
        if isinstance(node, ast.Name):
            if node.id not in vmap:
                vmap[node.id] = len(vmap)
                dag.n_vars = max(dag.n_vars, len(vmap))
            return dag.var(vmap[node.id])
        if isinstance(node, ast.UnaryOp):
            ch = build(node.operand)
            if isinstance(node.op, ast.UAdd): return ch
            if isinstance(node.op, ast.USub):
                # Fold negative literal constants directly
                if isinstance(node.operand, ast.Constant) and isinstance(node.operand.value, int):
                    return dag.const((-int(node.operand.value)) & M64)
                return dag.unary("NEG", ch)
            if isinstance(node.op, ast.Invert):
                if isinstance(node.operand, ast.Constant) and isinstance(node.operand.value, int):
                    return dag.const((~int(node.operand.value)) & M64)
                return dag.unary("NOT", ch)
            raise ValueError(f"Unsupported unary op: {ast.dump(node.op)}")
        if isinstance(node, ast.BinOp):
            if isinstance(node.op, ast.Pow):
                # Integer constant exponentiation: x**2 -> x*x, x**3 -> (x*x)*x
                base = build(node.left)
                exp = ast.literal_eval(node.right)
                if not isinstance(exp, int) or exp < 0 or exp > 16:
                    raise ValueError(f"Unsupported Pow exponent: {exp}")
                if exp == 0: return dag.const(1)
                cur = base
                for _ in range(exp - 1):
                    cur = dag.binary("MUL", cur, base)
                return cur
            if isinstance(node.op, (ast.LShift, ast.RShift)):
                a = build(node.left)
                k = int(ast.literal_eval(node.right))
                if k == 0: return a
                if k >= 64: return dag.const(0)
                return dag.unary("SHL" if isinstance(node.op, ast.LShift) else "LSHR", a, k)
            a, b = build(node.left), build(node.right)
            op_map = {
                ast.Add: "ADD", ast.Sub: "SUB", ast.Mult: "MUL",
                ast.BitXor: "XOR", ast.BitAnd: "AND", ast.BitOr: "OR",
            }
            for cls, name in op_map.items():
                if isinstance(node.op, cls):
                    return dag.binary(name, a, b)
            raise ValueError(f"Unsupported binop: {ast.dump(node.op)}")
        raise ValueError(f"Unsupported AST node: {ast.dump(node)}")

    dag.root = build(tree)
    return dag.compact(), vmap


def load_external_dataset(path: str, max_items: int = 200, max_vars: int = 12) -> List[Tuple[ExprDAG, ExprDAG, str, str]]:
    """
    Load `(obf_dag, tgt_dag, raw_obf_str, raw_tgt_str)` pairs from GAMBA / QSynth / Syntia / LOKI / PLDI `.txt` files.
    Skips comments (`#`), blank lines, unsupported ops (e.g. division), or expressions exceeding `max_vars`.
    """
    items: List[Tuple[ExprDAG, ExprDAG, str, str]] = []
    with open(path, "r", encoding="utf-8", errors="ignore") as f:
        for line in f:
            s = line.strip()
            if not s or s.startswith("#"):
                continue
            parts = s.split(",")
            if len(parts) < 2:
                continue
            obf_s, tgt_s = parts[0].strip(), parts[1].strip()
            try:
                # Build unified variable mapping across BOTH obf and tgt so var indices match 100%!
                t1 = ast.parse(obf_s, mode="eval").body
                t2 = ast.parse(tgt_s, mode="eval").body
                names = sorted(
                    {n.id for n in ast.walk(t1) if isinstance(n, ast.Name)}
                    | {n.id for n in ast.walk(t2) if isinstance(n, ast.Name)}
                )
                if len(names) == 0 or len(names) > max_vars:
                    continue
                vmap = {nm: i for i, nm in enumerate(names)}
                obf_dag, _ = parse_expr_to_dag(obf_s, vmap)
                tgt_dag, _ = parse_expr_to_dag(tgt_s, vmap)
                items.append((obf_dag, tgt_dag, obf_s, tgt_s))
                if len(items) >= max_items:
                    break
            except Exception:
                continue
    return items


if __name__ == "__main__":
    import os, numpy as np
    from mba_ir import make_probe_inputs
    bdir = os.environ.get("MBA_BENCHMARKS_DIR", "benchmarks")
    files = [
        ("QSynth-TigressEA", f"{bdir}/gamba/qsynth_ea.txt"),
        ("Syntia-USENIX",    f"{bdir}/gamba/syntia.txt"),
        ("LOKI-Tiny",        f"{bdir}/gamba/loki_tiny.txt"),
        ("GAMBA-Nonlinear",  f"{bdir}/gamba/mba_obf_nonlinear.txt"),
        ("PLDI-NonPoly",     f"{bdir}/pldi/pldi_dataset_nonpoly_MBA.txt"),
        ("PLDI-Poly",        f"{bdir}/pldi/pldi_dataset_poly_MBA.txt"),
    ]
    for label, fp in files:
        if not os.path.exists(fp): continue
        ds = load_external_dataset(fp, max_items=100, max_vars=12)
        if not ds:
            print(f"  {label:18s}: 0 parsed")
            continue
        ok_p = 0
        for o, t, _, _ in ds:
            Xp = make_probe_inputs(max(o.n_vars, t.n_vars), 32, seed=2026)
            if np.array_equal(o.eval_root(Xp), t.eval_root(Xp)):
                ok_p += 1
        mv = sum(o.size() for o, _, _, _ in ds) / len(ds)
        mt = sum(t.size() for _, t, _, _ in ds) / len(ds)
        md = sum(o.depth() for o, _, _, _ in ds) / len(ds)
        mvar = sum(o.n_vars for o, _, _, _ in ds) / len(ds)
        print(f"  {label:18s}: parsed={len(ds):3d} | probe_equiv={ok_p:3d}/{len(ds):3d} | mean_V={mv:5.1f} (tgt={mt:4.1f}) | depth={md:4.1f} | vars={mvar:.1f}")
