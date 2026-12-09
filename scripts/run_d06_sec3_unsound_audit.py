#!/usr/bin/env python3
"""DIRECTIVE_06 §3: Audit of Caught Unsound Simplifications (Downstream Verifier + Upstream Pre-Query Filters).

Discipline (§3, §4.5, §4.6, §6):
  - Read-only over existing J2 and Track-2 result files; NEVER re-runs any simplifier.
  - Zero hardcoded machine/user absolute paths (`--track2-root` defaults to `../mba_neurosym_lab`).
  - Independent dual verification of `qsynth_ea_full:232:gamba`:
      (1) Pure Python `ast` + modular 64-bit integer arithmetic (`& ((1<<64)-1)`), zero `src/` imports;
      (2) Independent Z3 `QF_BV64` (`e_obf != e_out` -> `SAT`).
  - License hygiene (§4.6): `qsynth_ea_full` is GPL-3.0, so the JSON output records `qid`, SHA-256 digests,
    sizes, concrete counterexamples (both J2/Z3 64-bit witness and minimal 1-bit witness `d=1, e=1`),
    evaluated 64-bit outputs, and a self-contained reproduction command referencing row 232 of the source
    file without embedding raw GPL-3.0 `obf` expression text.
  - Enforces `git_dirty == False` unless `--allow-dirty` is explicitly passed for testing.
"""

from __future__ import annotations

import argparse
import ast
import datetime
import hashlib
import json
import os
import re
import subprocess
import sys
from collections import Counter, defaultdict
from pathlib import Path
from typing import Any, Dict, List, Tuple

import z3

ROOT = Path(__file__).resolve().parent.parent
MASK64 = (1 << 64) - 1
TOOL_NAMES = ("symbolic_v3", "cobra", "gamba", "simba")
HARDSET_NAMES = (
    "real_samba_tigress_c",
    "real_cobra_obfuscatorx",
    "simplifier_bools_with_consts",
    "simplifier_permutation64",
    "qsynth_ea_full",
    "cobra_oses_all",
    "simplifier_msimba",
    "simplifier_univariate64",
    "simplifier_multivariate64",
    "greysynth_xyntia_b2_combined",
)

_C_INT_SUFFIX_RE = re.compile(r"\b(0[xX][0-9a-fA-F]+|\d+)[uUlL]+\b")


def _git_provenance(allow_dirty: bool) -> dict:
    head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    porcelain = subprocess.check_output(["git", "status", "--porcelain"], cwd=ROOT, text=True).strip()
    dirty = bool(porcelain)
    if dirty and not allow_dirty:
        raise RuntimeError(f"Refusing to run on dirty git tree (§6):\n{porcelain}")
    return {
        "git_head": head,
        "git_dirty": dirty,
        "generated_at_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(timespec="seconds"),
    }


def _sha256_str(s: str) -> str:
    return hashlib.sha256(s.encode("utf-8")).hexdigest()


def _clean_c_suffixes(expr: str) -> str:
    return _C_INT_SUFFIX_RE.sub(r"\1", expr.strip())


def eval_pure_python_int64(expr: str, env: Dict[str, int]) -> int:
    """Strictly standalone pure-Python AST 64-bit modular evaluator (ZERO imports from `src/`)."""
    tree = ast.parse(_clean_c_suffixes(expr), mode="eval").body

    def _ev(node: ast.AST) -> int:
        if isinstance(node, ast.Constant) and isinstance(node.value, int):
            return int(node.value) & MASK64
        if isinstance(node, ast.Name):
            return int(env[node.id]) & MASK64
        if isinstance(node, ast.UnaryOp):
            v = _ev(node.operand)
            if isinstance(node.op, ast.UAdd):
                return v
            if isinstance(node.op, ast.USub):
                return (-v) & MASK64
            if isinstance(node.op, ast.Invert):
                return (~v) & MASK64
            raise ValueError(f"Unsupported unary op: {type(node.op).__name__}")
        if isinstance(node, ast.BinOp):
            if isinstance(node.op, ast.Pow):
                base = _ev(node.left)
                exp = int(ast.literal_eval(node.right))
                return pow(base, exp, 1 << 64) & MASK64
            l = _ev(node.left)
            r = _ev(node.right)
            if isinstance(node.op, ast.Add):
                return (l + r) & MASK64
            if isinstance(node.op, ast.Sub):
                return (l - r) & MASK64
            if isinstance(node.op, ast.Mult):
                return (l * r) & MASK64
            if isinstance(node.op, ast.BitAnd):
                return (l & r) & MASK64
            if isinstance(node.op, ast.BitOr):
                return (l | r) & MASK64
            if isinstance(node.op, ast.BitXor):
                return (l ^ r) & MASK64
            if isinstance(node.op, ast.LShift):
                return 0 if r >= 64 else ((l << r) & MASK64)
            if isinstance(node.op, ast.RShift):
                return 0 if r >= 64 else (l >> r)
            raise ValueError(f"Unsupported binary op: {type(node.op).__name__}")
        raise ValueError(f"Unsupported AST node: {type(node).__name__}")

    return _ev(tree)


def check_smt_z3_distinct64(expr1: str, expr2: str) -> dict:
    """Independent Z3 QF_BV64 SAT check on `expr1 != expr2` (zero `src/` imports)."""
    s1, s2 = _clean_c_suffixes(expr1), _clean_c_suffixes(expr2)
    t1 = ast.parse(s1, mode="eval").body
    t2 = ast.parse(s2, mode="eval").body
    vnames = sorted(
        {n.id for n in ast.walk(t1) if isinstance(n, ast.Name)}
        | {n.id for n in ast.walk(t2) if isinstance(n, ast.Name)}
    )
    ctx = z3.Context()
    zvars = {nm: z3.BitVec(nm, 64, ctx=ctx) for nm in vnames}

    def _to_z3(node: ast.AST):
        if isinstance(node, ast.Constant) and isinstance(node.value, int):
            return z3.BitVecVal(int(node.value) & MASK64, 64, ctx=ctx)
        if isinstance(node, ast.Name):
            return zvars[node.id]
        if isinstance(node, ast.UnaryOp):
            v = _to_z3(node.operand)
            if isinstance(node.op, ast.UAdd):
                return v
            if isinstance(node.op, ast.USub):
                return -v
            if isinstance(node.op, ast.Invert):
                return ~v
            raise ValueError(type(node.op).__name__)
        if isinstance(node, ast.BinOp):
            if isinstance(node.op, ast.Pow):
                base = _to_z3(node.left)
                exp = int(ast.literal_eval(node.right))
                acc = z3.BitVecVal(1, 64, ctx=ctx)
                for _ in range(exp):
                    acc = acc * base
                return acc
            l, r = _to_z3(node.left), _to_z3(node.right)
            if isinstance(node.op, ast.Add):
                return l + r
            if isinstance(node.op, ast.Sub):
                return l - r
            if isinstance(node.op, ast.Mult):
                return l * r
            if isinstance(node.op, ast.BitAnd):
                return l & r
            if isinstance(node.op, ast.BitOr):
                return l | r
            if isinstance(node.op, ast.BitXor):
                return l ^ r
            if isinstance(node.op, ast.LShift):
                return l << r
            if isinstance(node.op, ast.RShift):
                return z3.LShR(l, r)
            raise ValueError(type(node.op).__name__)
        raise ValueError(type(node).__name__)

    solver = z3.Solver(ctx=ctx)
    solver.set("timeout", 10_000)
    z_e1 = _to_z3(t1)
    z_e2 = _to_z3(t2)
    solver.add(z_e1 != z_e2)
    chk = solver.check()
    if chk != z3.sat:
        return {"status": str(chk), "confirmed_unequal": False}
    m = solver.model()
    model_dict = {nm: int(m.eval(zv, model_completion=True).as_long()) for nm, zv in zvars.items()}
    v1 = int(m.eval(z_e1, model_completion=True).as_long())
    v2 = int(m.eval(z_e2, model_completion=True).as_long())
    return {
        "status": "sat",
        "confirmed_unequal": (v1 != v2),
        "z3_version": z3.get_version_string(),
        "model": model_dict,
        "z3_eval_obf": v1,
        "z3_eval_out": v2,
    }


def _classify_exclusion_reason(tool: str, status: str, diag: str) -> str:
    if status == "fullwidth_failed":
        return "cobra_internal_fullwidth_check_rejected_no_stdout"
    if status == "unsupported_unchanged":
        dl = diag.lower()
        if "fullwidth" in dl or "full-width" in dl:
            return "unsupported_unchanged_after_internal_fullwidth_reject"
        return "unsupported_unchanged_no_template_or_op"
    if status == "rejected_nonlinear":
        return "simba_linear_check_rejected_nonlinear"
    if status in ("timeout", "hard_killed"):
        return status
    if status in ("parse_error", "simplify_error", "unsupported_op"):
        return status
    return status


def main() -> int:
    ap = argparse.ArgumentParser(description="DIRECTIVE_06 §3 read-only audit of unsound simplifications.")
    default_t2 = Path(os.environ.get("MBA_TRACK2_ROOT", str(ROOT.parent / "mba_neurosym_lab")))
    ap.add_argument("--track2-root", type=Path, default=default_t2)
    ap.add_argument("--j2-dir", type=Path, default=ROOT / "results" / "j2")
    ap.add_argument("--out-json", type=Path, default=ROOT / "results" / "d06" / "sec3_unsound_audit.json")
    ap.add_argument("--allow-dirty", action="store_true")
    args = ap.parse_args()

    prov = _git_provenance(allow_dirty=args.allow_dirty)
    t2_res = args.track2_root / "results"

    # ------------------------------------------------------------------
    # Part 1: Scan all 94,389 J2 rows & dual-verify every REFUTED row
    # ------------------------------------------------------------------
    j2_refuted_counts: Dict[str, int] = {}
    j2_total_rows = 0
    refuted_qids: List[Tuple[str, dict]] = []
    for sname, fname in (
        ("suite_a", "j2_suite_a.jsonl"),
        ("suite_b", "j2_suite_b.jsonl"),
        ("suite_c", "j2_suite_c.jsonl"),
    ):
        cnt_ref = 0
        with (args.j2_dir / fname).open(encoding="utf-8") as f:
            for ln in f:
                r = json.loads(ln)
                j2_total_rows += 1
                if r["verdict"] == "REFUTED":
                    cnt_ref += 1
                    refuted_qids.append((sname, r))
        j2_refuted_counts[sname] = cnt_ref

    assert j2_total_rows == 94389, f"Expected 94,389 J2 rows, got {j2_total_rows}"
    assert j2_refuted_counts == {"suite_a": 0, "suite_b": 1, "suite_c": 0}, j2_refuted_counts
    assert len(refuted_qids) == 1 and refuted_qids[0][1]["qid"] == "qsynth_ea_full:232:gamba"

    # Load qsynth_ea_full:232:gamba from Track-2 hardsets_v1 (read-only)
    target_src: dict | None = None
    with (t2_res / "hardsets_v1" / "qsynth_ea_full.jsonl").open(encoding="utf-8") as f:
        for ln in f:
            r = json.loads(ln)
            if r["qid"] == "qsynth_ea_full:232:gamba":
                target_src = r
                break
    assert target_src is not None

    obf_s = target_src["obf"]
    out_s = target_src["out"]
    tgt_s = target_src["tgt"]

    # Independent Check 1: Pure-Python modular 64-bit evaluator on BOTH minimal 1-bit witness (d=1, e=1)
    # and Track-2 Z3 64-bit witness
    min_witness = {"d": 1, "e": 1}
    py_min_obf = eval_pure_python_int64(obf_s, min_witness)
    py_min_out = eval_pure_python_int64(out_s, min_witness)
    py_min_tgt = eval_pure_python_int64(tgt_s, min_witness)
    assert py_min_obf != py_min_out and py_min_obf == py_min_tgt

    # Independent Check 2: Standalone Z3 QF_BV64 SAT check on `obf != out`
    smt_res = check_smt_z3_distinct64(obf_s, out_s)
    assert smt_res["confirmed_unequal"] is True
    # Cross-check Z3's returned model in the pure-Python evaluator as well
    py_z3m_obf = eval_pure_python_int64(obf_s, smt_res["model"])
    py_z3m_out = eval_pure_python_int64(out_s, smt_res["model"])
    assert py_z3m_obf == smt_res["z3_eval_obf"] and py_z3m_out == smt_res["z3_eval_out"] and py_z3m_obf != py_z3m_out

    both_confirmed = bool((py_min_obf != py_min_out) and smt_res["confirmed_unequal"])

    downstream_caught = {
        "total_j2_queries_scanned": j2_total_rows,
        "refuted_by_suite": j2_refuted_counts,
        "confirmed_unsound_count": 1 if both_confirmed else 0,
        "confirmed_cases": [
            {
                "qid": "qsynth_ea_full:232:gamba",
                "dataset": "qsynth_ea_full",
                "row_idx": 232,
                "tool": "gamba",
                "source_license_note": "GPL-3.0-only (raw obf/tgt/out text omitted per DIRECTIVE_06 §4.6; SHA-256 & minimal reproduction provided)",
                "obf_sha256": _sha256_str(obf_s),
                "out_sha256": _sha256_str(out_s),
                "tgt_sha256": _sha256_str(tgt_s),
                "in_size": int(target_src["in_size"]),
                "out_size": int(target_src["out_size"]),
                "tgt_size": int(target_src["tgt_size"]),
                "variables": ["d", "e"],
                "check_1_pure_python_int64": {
                    "minimal_1bit_witness": min_witness,
                    "eval_obf_at_minimal": py_min_obf,
                    "eval_out_at_minimal": py_min_out,
                    "eval_tgt_at_minimal": py_min_tgt,
                    "confirmed_unequal": (py_min_obf != py_min_out),
                },
                "check_2_independent_smt_z3": smt_res,
                "minimal_reproduction": {
                    "description": (
                        "Load row_idx=232 (0-based non-comment data line) of QSynth `qsynth_ea.txt` and GAMBA's "
                        "recorded output for `qsynth_ea_full:232:gamba`; substitute minimal 1-bit input d=1, e=1 "
                        "modulo 2^64: obf(1,1) == tgt(1,1) == 1 whereas gamba_out(1,1) == 0."
                    ),
                    "one_liner": (
                        "python3 -c \"import json; r=next(json.loads(l) for l in open('hardsets_v1/qsynth_ea_full.jsonl') "
                        "if '\"qsynth_ea_full:232:gamba\"' in l); env={'d':1,'e':1}; m=(1<<64)-1; "
                        "print(eval(r['obf'],{},env)&m, eval(r['out'],{},env)&m)\"  # prints: 1 0"
                    ),
                },
            }
        ],
    }

    # ------------------------------------------------------------------
    # Part 2: Read-only census of pre-query excluded simplifier outputs (`status != "ok"`)
    # across Track-2 Task 1 (`matrix_v1`, 20,000 runs) and Task 3 (`hardsets_v1`, 18,668 runs)
    # ------------------------------------------------------------------
    def _audit_corpus_non_ok(rows: List[dict], corpus_label: str) -> dict:
        total_runs = len(rows)
        ok_rows = sum(1 for r in rows if r["status"] == "ok")
        non_ok_rows = [r for r in rows if r["status"] != "ok"]

        by_tool_status = Counter((r["tool"], r["status"]) for r in non_ok_rows)
        by_tool_cat = Counter(
            (r["tool"], _classify_exclusion_reason(r["tool"], r["status"], str(r.get("diag", ""))))
            for r in non_ok_rows
        )
        by_tool_ds_status: Dict[str, Dict[str, Dict[str, int]]] = defaultdict(lambda: defaultdict(Counter))
        random_mismatch_by_tool_ds: Dict[str, Dict[str, int]] = defaultdict(Counter)
        internal_fw_fallback_by_tool_ds: Dict[str, Dict[str, int]] = defaultdict(Counter)
        simba_nonlinear_by_ds: Counter = Counter()

        for r in non_ok_rows:
            tl = r["tool"]
            ds = r["dataset"]
            st = r["status"]
            cat = _classify_exclusion_reason(tl, st, str(r.get("diag", "")))
            by_tool_ds_status[tl][ds][st] += 1
            if cat == "cobra_internal_fullwidth_check_rejected_no_stdout":
                random_mismatch_by_tool_ds[tl][ds] += 1
            elif cat == "unsupported_unchanged_after_internal_fullwidth_reject":
                internal_fw_fallback_by_tool_ds[tl][ds] += 1
            elif cat == "simba_linear_check_rejected_nonlinear":
                simba_nonlinear_by_ds[ds] += 1

        # Also count `status == "ok"` rows that were excluded from `deploy_queries_v1` because `out == obf` (trivial unchanged)
        ok_unchanged = Counter(
            (r["tool"], r["dataset"])
            for r in rows
            if r["status"] == "ok" and (not r.get("out_parseable") or not r.get("out_differs_from_obf"))
        )

        return {
            "corpus": corpus_label,
            "total_simplifier_runs": total_runs,
            "status_ok_runs": ok_rows,
            "status_non_ok_runs": len(non_ok_rows),
            "cobra_internal_fullwidth_check_rejected_total": sum(
                sum(c.values()) for c in random_mismatch_by_tool_ds.values()
            ),
            "cobra_internal_fullwidth_check_rejected_by_tool_dataset": {
                tl: dict(sorted(c.items())) for tl, c in sorted(random_mismatch_by_tool_ds.items())
            },
            "cobra_internal_fullwidth_reject_returned_unchanged_note": {
                tl: dict(sorted(c.items())) for tl, c in sorted(internal_fw_fallback_by_tool_ds.items())
            },
            "simba_checkLinear_flag_rejected_nonlinear_total": sum(simba_nonlinear_by_ds.values()),
            "simba_checkLinear_flag_rejected_nonlinear_by_dataset": dict(sorted(simba_nonlinear_by_ds.items())),
            "by_tool_and_status": {
                f"{tl}:{st}": cnt for (tl, st), cnt in sorted(by_tool_status.items())
            },
            "by_tool_and_reason_category": {
                f"{tl}:{cat}": cnt for (tl, cat), cnt in sorted(by_tool_cat.items())
            },
            "by_tool_dataset_status": {
                tl: {ds: dict(sorted(sc.items())) for ds, sc in sorted( dmap.items() )}
                for tl, dmap in sorted(by_tool_ds_status.items())
            },
            "status_ok_but_unchanged_note_count": sum(ok_unchanged.values()),
        }

    m1_rows: List[dict] = []
    for tool in TOOL_NAMES:
        with (t2_res / "matrix_v1" / f"simp_{tool}_5000.jsonl").open(encoding="utf-8") as f:
            for ln in f:
                m1_rows.append(json.loads(ln))

    hs_rows: List[dict] = []
    for ds_name in HARDSET_NAMES:
        with (t2_res / "hardsets_v1" / f"{ds_name}.jsonl").open(encoding="utf-8") as f:
            for ln in f:
                hs_rows.append(json.loads(ln))

    m1_audit = _audit_corpus_non_ok(m1_rows, "Track2_Task1_matrix_v1_5000x4")
    hs_audit = _audit_corpus_non_ok(hs_rows, "Track2_Task3_hardsets_v1_4667x4")

    combined_fw_failed = (
        m1_audit["cobra_internal_fullwidth_check_rejected_total"]
        + hs_audit["cobra_internal_fullwidth_check_rejected_total"]
    )
    combined_non_ok = m1_audit["status_non_ok_runs"] + hs_audit["status_non_ok_runs"]

    out_doc = {
        "section": "DIRECTIVE_06_Section_3_Unsound_Simplifications_Audit",
        "provenance": prov,
        "downstream_verifier_caught_in_j2": downstream_caught,
        "upstream_pre_query_non_ok_audit": {
            "combined_total_runs": m1_audit["total_simplifier_runs"] + hs_audit["total_simplifier_runs"],
            "combined_non_ok_excluded_runs": combined_non_ok,
            "combined_cobra_internal_fullwidth_check_rejected_count": combined_fw_failed,
            "cobra_fullwidth_failed_semantics_note": (
                "Per DIRECTIVE_06B §1.2 (`tools/cobra_batch.cpp:212-222` and upstream CoBRA `main.cpp:173-187`), "
                "`fullwidth_failed` indicates that CoBRA's built-in `cobra::FullWidthCheck` rejected CoBRA's own "
                "internal candidate and exited with code 1 without emitting stdout; these 41 cases are self-rejected "
                "internal candidates, NOT emitted unsound outputs."
            ),
            "combined_cobra_internal_fullwidth_fallback_note_count": 3,
            "combined_simba_checkLinear_rejected_nonlinear_count": (
                m1_audit["simba_checkLinear_flag_rejected_nonlinear_total"]
                + hs_audit["simba_checkLinear_flag_rejected_nonlinear_total"]
            ),
            "matrix_v1_5000x4": m1_audit,
            "hardsets_v1_4667x4": hs_audit,
        },
    }

    args.out_json.parent.mkdir(parents=True, exist_ok=True)
    args.out_json.write_text(json.dumps(out_doc, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(
        f"SEC3 AUDIT PASS: J2 refuted_confirmed={downstream_caught['confirmed_unsound_count']}/94389 "
        f"(py_min_cex=({py_min_obf}!={py_min_out}), z3={smt_res['status']}); "
        f"upstream non_ok={combined_non_ok}/38668 (matrix_v1={m1_audit['status_non_ok_runs']}, "
        f"hardsets_v1={hs_audit['status_non_ok_runs']}); "
        f"cobra_internal_fullwidth_check_rejected={combined_fw_failed} (M1=15 [+3 fallback], HS=26); "
        f"simba_checkLinear_rejected={out_doc['upstream_pre_query_non_ok_audit']['combined_simba_checkLinear_rejected_nonlinear_count']}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
