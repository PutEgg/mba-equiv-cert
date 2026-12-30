#!/usr/bin/env python3
"""J1 Batch Evaluation & Soundness Harness (DIRECTIVE_04 §§3.4, 3.5).

STRICT DATA BOUNDARY (§3.4):
  - ONLY reads repo `split == "dev"` (17,653 rows from data/third_party/splits.jsonl)
    and Track-2 `split_global == "dev"` (3,273 raw / 3,078 dedup rows from
    mba_neurosym_lab/results/deploy_queries_v1_split_global[_dedup].jsonl).
  - NEVER reads repo `test`, Track-2 `test`, or `results/hardsets_v1/`.

STRICT COMPUTE BOUNDARY (§3.7):
  - Do NOT launch batch suites while machine is busy; wait for user notification ("机器空闲").

Suites:
  - s3_5_1    : Existing 3 mutation suites (S1(g) 5,772 + N1b 6,690 + N1d 1,260 = 13,722 non-equal)
  - s3_5_2    : Track-2 dev 5x mutations (3,273 x 5 = 16,365 confirmed non-equal)
  - s3_5_3    : 2,000 dev rows small-width exhaustive check (2-var w=8, 3-var w=6, consts mod 2^w)
  - s3_5_4    : Certificate verification + randomized & structural tamper suite across all 3 cert families
  - dev_bench : Full repo dev (17,653) + Track-2 dev raw (3,273) & dedup (3,078) stage/timing/cert stats
"""

from __future__ import annotations

import argparse
import ast
import copy
import datetime
import hashlib
import json
import multiprocessing as mp
import os
import random
import subprocess
import sys
import time
from collections import Counter, defaultdict
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

os.environ.setdefault("RAYON_NUM_THREADS", "1")
os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
os.environ.setdefault("MKL_NUM_THREADS", "1")

import numpy as np

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))

from scripts.run_s1_dev_audit import _load_dev_rows_with_exprs, _pct
from scripts.run_s1g_mutated_64bit import _get_probes_1k, mutate_dag
from src.cert_verify.verify_cert import verify_certificate
from src.eval_ref import (
    eval_dag_batch64,
    eval_dag_scalar,
    exhaustive_check_small_width,
    make_structured_and_random_probes64,
)
from src.ir import ExprDAG, classify_pair, compute_tags
from src.joint.common import analyze_mul_structure, confirm_counterexample
from src.joint.dispatcher import prove_joint_pair
from src.parser import parse_pair

_MASK64 = (1 << 64) - 1
_MUT_PROBE_CACHE_N1B: Dict[int, np.ndarray] = {}
_MUT_PROBE_CACHE_N1D: Dict[int, np.ndarray] = {}
MUT_KINDS = ("const_bitflip", "op_swap", "coeff_delta", "var_or_not_mut", "highbit_poly_perturb")


def _get_probes_mut(nv: int) -> np.ndarray:
    k = max(nv, 1)
    arr = _MUT_PROBE_CACHE_N1B.get(k)
    if arr is None:
        arr = make_structured_and_random_probes64(k, n_random=512, seed=20261207 + k)
        _MUT_PROBE_CACHE_N1B[k] = arr
    return arr


def _get_probes_mut_n1d(nv: int) -> np.ndarray:
    k = max(nv, 1)
    arr = _MUT_PROBE_CACHE_N1D.get(k)
    if arr is None:
        arr = make_structured_and_random_probes64(k, n_random=512, seed=20261213 + k)
        _MUT_PROBE_CACHE_N1D[k] = arr
    return arr


def _find_concrete_witness(e1: str, e2: str) -> Optional[Tuple[Dict[str, int], int, int]]:
    try:
        d1, d2, names = parse_pair(e1, e2)
    except Exception:
        return None
    _m1, in1, _ = analyze_mul_structure(d1)
    _m2, in2, _ = analyze_mul_structure(d2)
    if in1 or in2:
        return None
    X = _get_probes_mut(len(names))
    y1 = eval_dag_batch64(d1, X)
    y2 = eval_dag_batch64(d2, X)
    diff = np.flatnonzero(y1 != y2)
    if diff.size == 0:
        return None
    idx = int(diff[0])
    witness = {nm: int(X[j, idx]) for j, nm in enumerate(names)}
    return witness, int(y1[idx]), int(y2[idx])


def _find_witness_any_class(e1: str, e2: str) -> Optional[Tuple[Dict[str, int], int, int]]:
    try:
        d1, d2, names = parse_pair(e1, e2)
    except Exception:
        return None
    X = _get_probes_mut_n1d(len(names))
    y1 = eval_dag_batch64(d1, X)
    y2 = eval_dag_batch64(d2, X)
    diff = np.flatnonzero(y1 != y2)
    if diff.size == 0:
        return None
    idx = int(diff[0])
    witness = {nm: int(X[j, idx]) for j, nm in enumerate(names)}
    return witness, int(y1[idx]), int(y2[idx])


def _collect_mutable_sites(tree: ast.AST) -> Tuple[List[ast.Constant], List[ast.BinOp], List[ast.Name]]:
    consts: List[ast.Constant] = []
    binops: List[ast.BinOp] = []
    names: List[ast.Name] = []

    def walk(node: ast.AST, in_exp_or_shift_rhs: bool = False) -> None:
        if isinstance(node, ast.Constant) and isinstance(node.value, int) and not in_exp_or_shift_rhs:
            consts.append(node)
            return
        if isinstance(node, ast.Name) and not in_exp_or_shift_rhs:
            names.append(node)
            return
        if isinstance(node, ast.BinOp):
            if isinstance(node.op, (ast.Add, ast.Sub, ast.BitAnd, ast.BitOr, ast.BitXor)):
                binops.append(node)
            walk(node.left, in_exp_or_shift_rhs)
            rhs_locked = in_exp_or_shift_rhs or isinstance(node.op, (ast.Pow, ast.LShift))
            walk(node.right, rhs_locked)
            return
        for ch in ast.iter_child_nodes(node):
            walk(ch, in_exp_or_shift_rhs)

    walk(tree)
    return consts, binops, names


_LAST_AST_CACHE: Tuple[Optional[str], Optional[ast.Expression], List[ast.Constant], List[ast.BinOp], List[ast.Name]] = (
    None,
    None,
    [],
    [],
    [],
)


def _mutate_expr_kind(expr: str, var_names: List[str], kind: str, rng: random.Random) -> Optional[str]:
    global _LAST_AST_CACHE
    v0 = var_names[0] if var_names else "x"
    if kind == "highbit_poly_perturb":
        return rng.choice(
            [
                f"({expr}) + (4611686018427387904 * {v0} * ({v0} - 1))",
                f"({expr}) + (9223372036854775808 * {v0})",
                f"({expr}) + 9223372036854775808",
            ]
        )
    if _LAST_AST_CACHE[0] == expr:
        _, tree, consts, binops, names = _LAST_AST_CACHE
    else:
        try:
            tree = ast.parse(expr, mode="eval")
        except (SyntaxError, RecursionError):
            _LAST_AST_CACHE = (expr, None, [], [], [])
            return None
        consts, binops, names = _collect_mutable_sites(tree)
        _LAST_AST_CACHE = (expr, tree, consts, binops, names)
    if tree is None:
        return None
    if kind == "const_bitflip":
        if consts:
            node = rng.choice(consts)
            bit = rng.choice([0, 1, 2, 7, 15, 31, 62, 63])
            old_v = node.value
            try:
                node.value = (int(old_v) ^ (1 << bit)) & _MASK64
                return ast.unparse(tree)
            finally:
                node.value = old_v
        bit = rng.choice([0, 1, 31, 63])
        return f"({expr}) + {1 << bit}"
    if kind == "op_swap":
        if binops:
            node = rng.choice(binops)
            old_op = node.op
            try:
                if isinstance(old_op, ast.Add):
                    node.op = ast.Sub()
                elif isinstance(old_op, ast.Sub):
                    node.op = ast.Add()
                elif isinstance(old_op, ast.BitAnd):
                    node.op = rng.choice([ast.BitOr(), ast.BitXor()])
                elif isinstance(old_op, ast.BitOr):
                    node.op = rng.choice([ast.BitAnd(), ast.BitXor()])
                elif isinstance(old_op, ast.BitXor):
                    node.op = rng.choice([ast.BitAnd(), ast.BitOr()])
                return ast.unparse(tree)
            finally:
                node.op = old_op
        return f"({expr}) + ({v0} * {v0}) + 1"
    if kind == "coeff_delta":
        if consts:
            node = rng.choice(consts)
            delta = rng.choice([1, 2, 3, 1 << 32, 1 << 63])
            sign = rng.choice([1, -1])
            old_v = node.value
            try:
                node.value = (int(old_v) + sign * delta) & _MASK64
                return ast.unparse(tree)
            finally:
                node.value = old_v
        return f"({expr}) + {rng.choice([1, 3, 5])}"
    if kind == "var_or_not_mut":
        if names and len(var_names) >= 2:
            node = rng.choice(names)
            others = [nm for nm in var_names if nm != node.id]
            old_id = node.id
            try:
                node.id = rng.choice(others)
                return ast.unparse(tree)
            finally:
                node.id = old_id
        if names:
            target = rng.choice(names)
            old_id = target.id
            try:
                target.id = f"(~{old_id})"
                return ast.unparse(tree)
            finally:
                target.id = old_id
        return f"({expr}) + {v0}"
    return None

_TRACK2_BASE = Path(os.environ.get("MBA_TRACK2_ROOT", str(ROOT.parent / "mba_neurosym_lab")))
TRACK2_DEV_RAW = _TRACK2_BASE / "results" / "deploy_queries_v1_split_global.jsonl"
TRACK2_DEV_DEDUP = _TRACK2_BASE / "results" / "deploy_queries_v1_split_global_dedup.jsonl"
OUT_DIR = ROOT / "results" / "j1"
_MP_CTX = mp.get_context("spawn")

CERTIFIED_TYPES = frozenset(
    {
        "A6_CARRY_AUTOMATON_POTENTIAL",
        "RULE1_SYNTACTIC_MINTERM_POLY",
        "RULE1_ATOM_SIMP_MINTERM_POLY",
        "RULE2_FALLING_FACTORIAL",
    }
)

S1G_MUT_JSONL = ROOT / "results" / "s1g_mutated_64bit.jsonl"
S1G_MUT_SUMMARY = ROOT / "results" / "s1g_mutated_64bit_summary.json"
N1B_MUT_JSONL = ROOT / "explore" / "n1b" / "results" / "n1b_2_7_mut64.jsonl"
N1B_MUT_SUMMARY = ROOT / "explore" / "n1b" / "results" / "n1b_2_7_mut64_summary.json"
N1D_MUT_JSONL = ROOT / "explore" / "n1d" / "results" / "n1d_mut64_soundness.jsonl"
N1D_MUT_SUMMARY = ROOT / "explore" / "n1d" / "results" / "n1d_summary.json"


def _load_avg() -> dict:
    la = os.getloadavg()
    return {
        "timestamp_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(timespec="seconds"),
        "load_1m": round(la[0], 3),
        "load_5m": round(la[1], 3),
        "load_15m": round(la[2], 3),
        "cpu_count": os.cpu_count(),
    }


def _git_provenance() -> dict:
    head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    dirty = bool(
        subprocess.check_output(["git", "status", "--porcelain", "--untracked-files=no"], cwd=ROOT, text=True).strip()
    )
    return {"git_head": head, "git_dirty": dirty}


def _load_track2_dev(path: Path) -> List[dict]:
    """Load strictly split_global == 'dev' rows from Track-2 JSONL (hard-forbids test rows)."""
    assert "hardsets" not in str(path)
    out: List[dict] = []
    with path.open(encoding="utf-8") as f:
        for ln in f:
            r = json.loads(ln)
            if r.get("split_global") == "dev":
                out.append(r)
    return out


# ---------------------------------------------------------------------------
# Worker helpers
# ---------------------------------------------------------------------------


def _eval_joint_noneq_item(args: Tuple[str, str, str, int, float]) -> dict:
    qid, obf, out_e, w, timeout_s = args
    r = prove_joint_pair(obf, out_e, w=w, timeout_s=timeout_s, qid=qid, emit_cert=False)
    cex_ok = None
    if r.verdict == "REFUTED":
        d1, d2, names = parse_pair(obf, out_e)
        cex_ok = confirm_counterexample(d1, d2, names, r.counterexample or {}, w) is not None
    return {
        "qid": qid,
        "verdict": r.verdict,
        "reason": r.reason,
        "stage": r.stage,
        "cert_type": r.cert_type,
        "route": r.route,
        "ms": r.elapsed_ms,
        "cex_ok": cex_ok,
        "false_proved_equal": r.verdict == "PROVED_EQUAL",
    }


def _eval_dev_bench_item(args: Tuple[str, str, str, str, int, float, bool]) -> dict:
    qid, ds, obf, out_e, w, timeout_s, verify_certs = args
    r = prove_joint_pair(obf, out_e, w=w, timeout_s=timeout_s, qid=qid, emit_cert=verify_certs)
    cert_verified: Optional[bool] = None
    cert_err: Optional[str] = None
    verify_ms = 0.0
    if verify_certs and r.verdict == "PROVED_EQUAL" and r.cert_type in CERTIFIED_TYPES:
        if r.cert_obj is None:
            cert_verified = False
            cert_err = f"Missing cert_obj for certified stage {r.stage} ({r.cert_type})"
        else:
            tv0 = time.perf_counter()
            vr = verify_certificate(obf, out_e, w, r.cert_obj)
            verify_ms = round((time.perf_counter() - tv0) * 1000.0, 3)
            cert_verified = vr.ok
            cert_err = vr.error
    cex_ok = None
    if r.verdict == "REFUTED":
        d1, d2, names = parse_pair(obf, out_e)
        cex_ok = confirm_counterexample(d1, d2, names, r.counterexample or {}, w) is not None
    return {
        "qid": qid,
        "dataset": ds,
        "verdict": r.verdict,
        "reason": r.reason,
        "stage": r.stage,
        "cert_type": r.cert_type,
        "route": r.route,
        "tags": r.tags,
        "ms": r.elapsed_ms,
        "cert_verified": cert_verified,
        "cert_err": cert_err,
        "verify_ms": verify_ms,
        "cex_ok": cex_ok,
    }


# ---------------------------------------------------------------------------
# Suite 3.5.1: Existing 3 mutation sets (DIRECTIVE_04A §1.1: verify SHA-256 & read original files)
# ---------------------------------------------------------------------------


def verify_file_sha256_against_summary(jsonl_path: Path, summary_path: Path, sha_key: str) -> Tuple[str, dict]:
    """Verify a committed mutation JSONL's SHA-256 matches the committed summary; stop immediately on mismatch."""
    if not jsonl_path.exists():
        raise FileNotFoundError(f"Original mutation file missing: {jsonl_path}")
    if not summary_path.exists():
        raise FileNotFoundError(f"Committed summary file missing: {summary_path}")
    summary = json.loads(summary_path.read_text(encoding="utf-8"))
    expected = summary.get(sha_key)
    if not isinstance(expected, str) or len(expected) != 64:
        raise ValueError(f"Invalid SHA-256 entry {sha_key!r} in {summary_path}")
    actual = hashlib.sha256(jsonl_path.read_bytes()).hexdigest()
    if actual != expected:
        raise RuntimeError(
            f"SHA-256 MISMATCH for {jsonl_path}: expected {expected} (from {summary_path}#{sha_key}), got {actual}"
        )
    return actual, summary


def _load_and_verify_s1g_5772(
    dev_by_key: Dict[Tuple[str, int], dict],
    max_source_rows: Optional[int] = None,
) -> Tuple[List[Tuple[str, str, str]], dict]:
    """Verify results/s1g_mutated_64bit.jsonl SHA-256, read its exact rows, and assert 100% row-by-row match."""
    sha, summary = verify_file_sha256_against_summary(S1G_MUT_JSONL, S1G_MUT_SUMMARY, "jsonl_sha256")
    seed = int(summary["seed"])

    orig_recs: List[dict] = []
    with S1G_MUT_JSONL.open(encoding="utf-8") as f:
        for ln in f:
            orig_recs.append(json.loads(ln))
    if max_source_rows is None:
        assert len(orig_recs) == 6000, f"Expected 6000 rows in {S1G_MUT_JSONL}, got {len(orig_recs)}"
    else:
        orig_recs = orig_recs[:max_source_rows]

    items: List[Tuple[str, str, str]] = []
    for rec in orig_recs:
        key = (rec["dataset_id"], int(rec["row_idx"]))
        r = dev_by_key[key]
        h = hashlib.sha256(f"{seed}:{r['dataset_id']}:{r['row_idx']}".encode()).digest()
        row_seed = int.from_bytes(h[:8], "little")
        d_obf, d_gt, names = parse_pair(r["obf"], r["gt"])
        d_mut, mut_kind = mutate_dag(d_obf, random.Random(row_seed))
        probes = _get_probes_1k(len(names))
        confirmed = bool(np.any(eval_dag_batch64(d_mut, probes) != eval_dag_batch64(d_gt, probes)))
        assert mut_kind == rec["mutation"], f"S1(g) mutation mismatch on {key}: {mut_kind} != {rec['mutation']}"
        assert confirmed == bool(rec["confirmed_noneq"]), f"S1(g) confirmed_noneq mismatch on {key}"
        if confirmed:
            mut_cls, mut_out_reasons = classify_pair(d_mut, d_gt)
            mut_tags = compute_tags(d_mut, d_gt, w=64)
            assert mut_cls == rec["mut_class"], f"S1(g) mut_class mismatch on {key}"
            assert mut_out_reasons == rec["mut_out_reasons"], f"S1(g) mut_out_reasons mismatch on {key}"
            assert mut_tags == rec["tags"], f"S1(g) tags mismatch on {key}"
            assert len(names) == int(rec["n_vars"]), f"S1(g) n_vars mismatch on {key}"
            items.append((f"s1g:{r['dataset_id']}#{r['row_idx']}", d_mut.to_infix(), r["gt"]))

    if max_source_rows is None:
        assert len(items) == 5772, f"Expected 5772 confirmed S1(g) pairs, got {len(items)}"
    meta = {
        "jsonl_path": str(S1G_MUT_JSONL.relative_to(ROOT)),
        "summary_path": str(S1G_MUT_SUMMARY.relative_to(ROOT)),
        "sha256": sha,
        "seed": seed,
        "source_rows_checked": len(orig_recs),
        "confirmed_noneq_pairs": len(items),
        "exact_row_match": True,
    }
    return items, meta


def _group_original_slot_records(jsonl_path: Path) -> List[Tuple[Tuple[str, int], List[dict]]]:
    """Read original 5-slot mutation JSONL preserving exact source-row appearance order."""
    order: List[Tuple[str, int]] = []
    by_key: Dict[Tuple[str, int], List[dict]] = {}
    with jsonl_path.open(encoding="utf-8") as f:
        for ln in f:
            rec = json.loads(ln)
            key = (rec["dataset_id"], int(rec["row_idx"]))
            if key not in by_key:
                order.append(key)
                by_key[key] = []
            by_key[key].append(rec)
    out: List[Tuple[Tuple[str, int], List[dict]]] = []
    for key in order:
        slots = sorted(by_key[key], key=lambda r: int(r["mut_slot"]))
        out.append((key, slots))
    return out


def _load_and_verify_n1b_6690(
    dev_by_key: Dict[Tuple[str, int], dict],
    max_source_groups: Optional[int] = None,
) -> Tuple[List[Tuple[str, str, str]], dict]:
    """Verify explore/n1b/results/n1b_2_7_mut64.jsonl SHA-256, read exact rows, and assert 100% match."""
    sha, summary = verify_file_sha256_against_summary(N1B_MUT_JSONL, N1B_MUT_SUMMARY, "jsonl_sha256")
    seed = int(summary["seed"])
    groups = _group_original_slot_records(N1B_MUT_JSONL)
    if max_source_groups is None:
        assert len(groups) == 1338, f"Expected 1338 source rows in {N1B_MUT_JSONL}, got {len(groups)}"
    else:
        groups = groups[:max_source_groups]

    items: List[Tuple[str, str, str]] = []
    for idx, ((ds, ridx), exp_slots) in enumerate(groups):
        row = dev_by_key[(ds, ridx)]
        obf, gt = row["obf"], row["gt"]
        _, _, vnames = parse_pair(obf, gt)
        rng = random.Random(seed + idx * 17)
        seen: set = set()
        assert len(exp_slots) == len(MUT_KINDS), f"N1b slot count mismatch on {(ds, ridx)}"
        for m_idx, kind in enumerate(MUT_KINDS):
            chosen = None
            for attempt in range(10):
                uk = kind if attempt < 8 else "highbit_poly_perturb"
                cand = _mutate_expr_kind(obf, vnames, uk, rng)
                if cand is None or cand == obf or cand in seen:
                    continue
                wit = _find_concrete_witness(cand, gt)
                if wit is not None:
                    seen.add(cand)
                    chosen = (uk, cand, wit[0], wit[1], wit[2])
                    break
            if chosen is None:
                cand = f"({obf}) + {1 << (m_idx * 13)}"
                wit = _find_concrete_witness(cand, gt)
                assert wit is not None
                chosen = ("fallback_const_add", cand, wit[0], wit[1], wit[2])

            actual_kind, mut_obf, witness, y1, y2 = chosen
            exp = exp_slots[m_idx]
            assert exp["dataset_id"] == ds and int(exp["row_idx"]) == ridx
            assert int(exp["mut_slot"]) == m_idx
            assert exp["mut_kind"] == actual_kind, f"N1b mut_kind mismatch on {(ds, ridx, m_idx)}: {actual_kind} != {exp['mut_kind']}"
            assert exp["witness"] == witness, f"N1b witness mismatch on {(ds, ridx, m_idx)}"
            assert int(exp["y_mut"]) == y1 and int(exp["y_gt"]) == y2, f"N1b y_mut/y_gt mismatch on {(ds, ridx, m_idx)}"
            items.append((f"n1b:{ds}#{ridx}#m{m_idx}", mut_obf, gt))

    if max_source_groups is None:
        assert len(items) == 6690, f"Expected 6690 N1b pairs, got {len(items)}"
    meta = {
        "jsonl_path": str(N1B_MUT_JSONL.relative_to(ROOT)),
        "summary_path": str(N1B_MUT_SUMMARY.relative_to(ROOT)),
        "sha256": sha,
        "seed": seed,
        "source_groups_checked": len(groups),
        "confirmed_noneq_pairs": len(items),
        "exact_row_match": True,
    }
    return items, meta


def _load_and_verify_n1d_1260(
    dev_by_key: Dict[Tuple[str, int], dict],
    max_source_groups: Optional[int] = None,
) -> Tuple[List[Tuple[str, str, str]], dict]:
    """Verify explore/n1d/results/n1d_mut64_soundness.jsonl SHA-256, read exact rows, and assert 100% match."""
    sha, summary = verify_file_sha256_against_summary(N1D_MUT_JSONL, N1D_MUT_SUMMARY, "mut_jsonl_sha256")
    seed = int(summary["seed"])
    groups = _group_original_slot_records(N1D_MUT_JSONL)
    if max_source_groups is None:
        assert len(groups) == 252, f"Expected 252 source rows in {N1D_MUT_JSONL}, got {len(groups)}"
    else:
        groups = groups[:max_source_groups]

    items: List[Tuple[str, str, str]] = []
    for idx, ((ds, ridx), exp_slots) in enumerate(groups):
        row = dev_by_key[(ds, ridx)]
        obf, gt = row["obf"], row["gt"]
        _, _, vnames = parse_pair(obf, gt)
        rng = random.Random(seed + idx * 17)
        seen: set = set()
        assert len(exp_slots) == len(MUT_KINDS), f"N1d slot count mismatch on {(ds, ridx)}"
        for m_idx, kind in enumerate(MUT_KINDS):
            chosen = None
            for attempt in range(10):
                uk = kind if attempt < 8 else "highbit_poly_perturb"
                cand = _mutate_expr_kind(obf, vnames, uk, rng)
                if cand is None or cand == obf or cand in seen:
                    continue
                wit = _find_witness_any_class(cand, gt)
                if wit is not None:
                    seen.add(cand)
                    chosen = (uk, cand, wit[0], wit[1], wit[2])
                    break
            if chosen is None:
                cand = f"({obf}) + {1 << (m_idx * 13)}"
                wit = _find_witness_any_class(cand, gt)
                assert wit is not None
                chosen = ("fallback_const_add", cand, wit[0], wit[1], wit[2])

            actual_kind, mut_obf, witness, y1, y2 = chosen
            exp = exp_slots[m_idx]
            assert exp["qid"] == f"{ds}#{ridx}#m{m_idx}"
            assert exp["dataset_id"] == ds and int(exp["row_idx"]) == ridx
            assert int(exp["mut_slot"]) == m_idx
            assert exp["mut_kind"] == actual_kind, f"N1d mut_kind mismatch on {(ds, ridx, m_idx)}: {actual_kind} != {exp['mut_kind']}"
            assert exp["witness"] == witness, f"N1d witness mismatch on {(ds, ridx, m_idx)}"
            assert int(exp["y_mut"]) == y1 and int(exp["y_gt"]) == y2, f"N1d y_mut/y_gt mismatch on {(ds, ridx, m_idx)}"
            items.append((f"n1d:{ds}#{ridx}#m{m_idx}", mut_obf, gt))

    if max_source_groups is None:
        assert len(items) == 1260, f"Expected 1260 N1d pairs, got {len(items)}"
    meta = {
        "jsonl_path": str(N1D_MUT_JSONL.relative_to(ROOT)),
        "summary_path": str(N1D_MUT_SUMMARY.relative_to(ROOT)),
        "sha256": sha,
        "seed": seed,
        "source_groups_checked": len(groups),
        "confirmed_noneq_pairs": len(items),
        "exact_row_match": True,
    }
    return items, meta


def run_s3_5_1(workers: int, timeout_s: float) -> dict:
    la0 = _load_avg()
    t0 = time.perf_counter()
    dev_rows = _load_dev_rows_with_exprs()
    dev_by_key = {(r["dataset_id"], int(r["row_idx"])): r for r in dev_rows}

    s1g_items, s1g_meta = _load_and_verify_s1g_5772(dev_by_key)
    n1b_items, n1b_meta = _load_and_verify_n1b_6690(dev_by_key)
    n1d_items, n1d_meta = _load_and_verify_n1d_1260(dev_by_key)
    sets = {
        "s1g_5772": s1g_items,
        "n1b_6690": n1b_items,
        "n1d_1260": n1d_items,
    }
    source_verification = {
        "s1g_5772": s1g_meta,
        "n1b_6690": n1b_meta,
        "n1d_1260": n1d_meta,
    }

    out_jsonl = OUT_DIR / "j1_s3_5_1_existing_mutations.jsonl"
    by_set: Dict[str, Counter] = defaultdict(Counter)
    by_set_stage: Dict[str, Counter] = defaultdict(Counter)
    false_eq: List[dict] = []
    cex_fails = 0
    times_ms: List[float] = []

    with out_jsonl.open("w", encoding="utf-8") as fout:
        for sname, pairs in sets.items():
            tasks = [(qid, obf, gt, 64, timeout_s) for qid, obf, gt in pairs]
            with _MP_CTX.Pool(processes=workers) as pool:
                for rec in pool.imap(_eval_joint_noneq_item, tasks, chunksize=16):
                    rec["suite"] = sname
                    fout.write(json.dumps(rec, separators=(",", ":")) + "\n")
                    by_set[sname][rec["verdict"]] += 1
                    by_set_stage[sname][f"{rec['verdict']}:{rec['stage']}"] += 1
                    times_ms.append(rec["ms"])
                    if rec["false_proved_equal"]:
                        false_eq.append(rec)
                    if rec["verdict"] == "REFUTED" and rec["cex_ok"] is not True:
                        cex_fails += 1

    summary = {
        "stage": "J1_s3_5_1_existing_mutations",
        "provenance": _git_provenance(),
        "source_verification": source_verification,
        "load_avg_start": la0,
        "load_avg_end": _load_avg(),
        "elapsed_s": round(time.perf_counter() - t0, 2),
        "total_pairs": sum(len(v) for v in sets.values()),
        "false_proved_equal_count": len(false_eq),
        "false_proved_equal_samples": false_eq[:20],
        "cex_failures": cex_fails,
        "pass": (len(false_eq) == 0 and cex_fails == 0),
        "by_set_verdicts": {k: dict(sorted(c.items())) for k, c in by_set.items()},
        "by_set_stage": {k: dict(sorted(c.items())) for k, c in by_set_stage.items()},
        "timings_ms": {"median": _pct(times_ms, 0.5), "p90": _pct(times_ms, 0.9), "p99": _pct(times_ms, 0.99)},
    }
    (OUT_DIR / "j1_s3_5_1_existing_mutations_summary.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(f"s3_5_1 DONE in {summary['elapsed_s']}s: total={summary['total_pairs']}, false_eq={len(false_eq)}, cex_fails={cex_fails}")
    return summary


# ---------------------------------------------------------------------------
# Suite 3.5.2: Track-2 dev 5x mutations (3,273 x 5 = 16,365 confirmed non-equal)
# ---------------------------------------------------------------------------


def _gen_and_eval_track2_mut_batch(args: Tuple[dict, int, float]) -> List[dict]:
    row, seed_base, timeout_s = args
    rng = random.Random(seed_base)
    obf, out_e = row["obf"], row["out"]
    w = int(row.get("width", 64))
    _, _, vnames = parse_pair(obf, out_e)
    seen: set = set()
    recs: List[dict] = []
    for m_idx, kind in enumerate(MUT_KINDS):
        chosen = None
        actual_kind = kind
        for attempt in range(10):
            uk = kind if attempt < 8 else "highbit_poly_perturb"
            cand = _mutate_expr_kind(obf, vnames, uk, rng)
            if cand is None or cand == obf or cand in seen:
                continue
            wit = _find_witness_any_class(cand, out_e)
            if wit is not None:
                seen.add(cand)
                chosen = (uk, cand)
                break
        if chosen is None:
            cand = f"({obf}) + {1 << (m_idx * 13)}"
            if _find_witness_any_class(cand, out_e) is not None:
                chosen = ("fallback_const_add", cand)
        if chosen is None:
            continue
        actual_kind, mut_obf = chosen
        qid = f"t2mut:{row['qid']}#m{m_idx}"
        r = prove_joint_pair(mut_obf, out_e, w=w, timeout_s=timeout_s, qid=qid, emit_cert=False)
        cex_ok = None
        if r.verdict == "REFUTED":
            d1, d2, nms = parse_pair(mut_obf, out_e)
            cex_ok = confirm_counterexample(d1, d2, nms, r.counterexample or {}, w) is not None
        recs.append(
            {
                "qid": qid,
                "dataset": row.get("dataset"),
                "tool": row.get("tool"),
                "mut_slot": m_idx,
                "mut_kind": actual_kind,
                "verdict": r.verdict,
                "reason": r.reason,
                "stage": r.stage,
                "route": r.route,
                "ms": r.elapsed_ms,
                "cex_ok": cex_ok,
                "false_proved_equal": r.verdict == "PROVED_EQUAL",
            }
        )
    return recs


def run_s3_5_2(workers: int, timeout_s: float) -> dict:
    la0 = _load_avg()
    t0 = time.perf_counter()
    dev_t2 = _load_track2_dev(TRACK2_DEV_RAW)
    tasks = [(r, 20261220 + idx * 23, timeout_s) for idx, r in enumerate(dev_t2)]

    out_jsonl = OUT_DIR / "j1_s3_5_2_track2_dev_mutations.jsonl"
    verdicts = Counter()
    by_stage = Counter()
    by_mut_kind = Counter()
    false_eq: List[dict] = []
    cex_fails = 0
    times_ms: List[float] = []

    with out_jsonl.open("w", encoding="utf-8") as fout:
        with _MP_CTX.Pool(processes=workers) as pool:
            for batch in pool.imap(_gen_and_eval_track2_mut_batch, tasks, chunksize=8):
                for rec in batch:
                    fout.write(json.dumps(rec, separators=(",", ":")) + "\n")
                    verdicts[rec["verdict"]] += 1
                    by_stage[f"{rec['verdict']}:{rec['stage']}"] += 1
                    by_mut_kind[rec["mut_kind"]] += 1
                    times_ms.append(rec["ms"])
                    if rec["false_proved_equal"]:
                        false_eq.append(rec)
                    if rec["verdict"] == "REFUTED" and rec["cex_ok"] is not True:
                        cex_fails += 1

    summary = {
        "stage": "J1_s3_5_2_track2_dev_mutations",
        "provenance": _git_provenance(),
        "load_avg_start": la0,
        "load_avg_end": _load_avg(),
        "elapsed_s": round(time.perf_counter() - t0, 2),
        "source_dev_rows": len(dev_t2),
        "total_mutations": sum(verdicts.values()),
        "false_proved_equal_count": len(false_eq),
        "false_proved_equal_samples": false_eq[:20],
        "cex_failures": cex_fails,
        "pass": (len(false_eq) == 0 and cex_fails == 0),
        "verdicts": dict(sorted(verdicts.items())),
        "by_stage": dict(sorted(by_stage.items())),
        "by_mut_kind": dict(sorted(by_mut_kind.items())),
        "timings_ms": {"median": _pct(times_ms, 0.5), "p90": _pct(times_ms, 0.9), "p99": _pct(times_ms, 0.99)},
    }
    (OUT_DIR / "j1_s3_5_2_track2_dev_mutations_summary.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(f"s3_5_2 DONE in {summary['elapsed_s']}s: total={summary['total_mutations']}, false_eq={len(false_eq)}, cex_fails={cex_fails}")
    return summary


# ---------------------------------------------------------------------------
# Suite 3.5.3: 2,000 dev rows small-width exhaustive check (2-var w=8, 3-var w=6)
# ---------------------------------------------------------------------------


def _mod_dag_consts_str(dag: ExprDAG, w: int) -> str:
    """Rebuild ExprDAG with every CONST reduced modulo 2^w and return infix expression."""
    mask = (1 << w) - 1
    dst = ExprDAG(dag.var_names)
    o2n: Dict[int, int] = {}
    for u in dag.reachable_nodes():
        nd = dag.nodes[u]
        if nd.op == "VAR":
            o2n[u] = dst.var(nd.lhs)
        elif nd.op == "CONST":
            o2n[u] = dst.const(nd.val & mask)
        elif nd.op in ("NEG", "NOT"):
            o2n[u] = dst.unary(nd.op, o2n[nd.lhs])
        else:
            o2n[u] = dst.binary(nd.op, o2n[nd.lhs], o2n[nd.rhs])
    dst.root = o2n[dag.root]
    return dst.to_infix()


def _eval_small_width_item(args: Tuple[str, str, str, int, float]) -> dict:
    qid, obf_w, gt_w, w, timeout_s = args
    d1, d2, names = parse_pair(obf_w, gt_w)
    truth_eq, _ = exhaustive_check_small_width(d1, d2, w)
    rj = prove_joint_pair(obf_w, gt_w, w=w, timeout_s=timeout_s, qid=qid, emit_cert=True)
    cert_ok: Optional[bool] = None
    cert_err: Optional[str] = None
    if rj.verdict == "PROVED_EQUAL" and rj.cert_type in CERTIFIED_TYPES:
        if rj.cert_obj is None:
            cert_ok = False
            cert_err = f"Missing cert_obj for certified stage {rj.stage} ({rj.cert_type})"
        else:
            vr = verify_certificate(obf_w, gt_w, w, rj.cert_obj)
            cert_ok = vr.ok
            cert_err = vr.error
    disagree = (rj.verdict == "PROVED_EQUAL" and not truth_eq) or (rj.verdict == "REFUTED" and truth_eq)
    cex_ok = None
    if rj.verdict == "REFUTED":
        cex_ok = confirm_counterexample(d1, d2, names, rj.counterexample or {}, w) is not None
    return {
        "qid": qid,
        "width": w,
        "n_vars": len(names),
        "truth_eq": truth_eq,
        "verdict": rj.verdict,
        "stage": rj.stage,
        "cert_type": rj.cert_type,
        "cert_ok": cert_ok,
        "cert_err": cert_err,
        "cex_ok": cex_ok,
        "disagree": disagree,
        "ms": rj.elapsed_ms,
    }


def run_s3_5_3(workers: int, timeout_s: float, n_sample: int = 2000) -> dict:
    la0 = _load_avg()
    t0 = time.perf_counter()
    dev_rows = _load_dev_rows_with_exprs()
    rng = random.Random(20261202)

    pool_2_3: List[Tuple[dict, int]] = []
    for r in dev_rows:
        d1, d2, names = parse_pair(r["obf"], r["gt"])
        act = sorted(set(d1.active_var_indices()) | set(d2.active_var_indices()))
        nv = len(act)
        if nv <= 2:
            pool_2_3.append((r, 8))
        elif nv == 3:
            pool_2_3.append((r, 6))

    # Stratified sample across (row_class, dataset_id) up to n_sample = 2,000
    by_ds: Dict[str, List[Tuple[dict, int]]] = defaultdict(list)
    for item in pool_2_3:
        by_ds[item[0]["dataset_id"]].append(item)
    for ds in by_ds:
        by_ds[ds].sort(key=lambda x: x[0]["row_idx"])
        rng.shuffle(by_ds[ds])
    ds_ids = sorted(by_ds.keys())
    selected: List[Tuple[dict, int]] = []
    idx = 0
    while len(selected) < min(n_sample, len(pool_2_3)):
        added = False
        for ds in ds_ids:
            if idx < len(by_ds[ds]) and len(selected) < n_sample:
                selected.append(by_ds[ds][idx])
                added = True
        if not added:
            break
        idx += 1

    tasks: List[Tuple[str, str, str, int, float]] = []
    for r, w in selected:
        d1, d2, _ = parse_pair(r["obf"], r["gt"])
        obf_w = _mod_dag_consts_str(d1, w)
        gt_w = _mod_dag_consts_str(d2, w)
        tasks.append((f"sw:{r['dataset_id']}#{r['row_idx']}:w{w}", obf_w, gt_w, w, timeout_s))

    out_jsonl = OUT_DIR / "j1_s3_5_3_small_width_exhaustive.jsonl"
    verdicts = Counter()
    by_stage = Counter()
    by_width = Counter()
    disagreements: List[dict] = []
    cert_checked = 0
    cert_accepted = 0
    cert_failures: List[dict] = []
    cex_failures = 0
    times_ms: List[float] = []

    with out_jsonl.open("w", encoding="utf-8") as fout:
        with _MP_CTX.Pool(processes=workers) as pool:
            for rec in pool.imap(_eval_small_width_item, tasks, chunksize=8):
                fout.write(json.dumps(rec, separators=(",", ":")) + "\n")
                verdicts[f"truth={rec['truth_eq']}|{rec['verdict']}"] += 1
                by_stage[f"{rec['verdict']}:{rec['stage']}"] += 1
                by_width[str(rec["width"])] += 1
                times_ms.append(rec["ms"])
                if rec["disagree"]:
                    disagreements.append(rec)
                if rec["cert_ok"] is not None:
                    cert_checked += 1
                    if rec["cert_ok"]:
                        cert_accepted += 1
                    else:
                        cert_failures.append(rec)
                if rec["verdict"] == "REFUTED" and rec["cex_ok"] is not True:
                    cex_failures += 1

    accept_rate = 100.0 if cert_checked == 0 else round(100.0 * cert_accepted / cert_checked, 4)
    summary = {
        "stage": "J1_s3_5_3_small_width_exhaustive",
        "provenance": _git_provenance(),
        "load_avg_start": la0,
        "load_avg_end": _load_avg(),
        "elapsed_s": round(time.perf_counter() - t0, 2),
        "total_checked": len(tasks),
        "by_width": dict(sorted(by_width.items())),
        "disagreements_count": len(disagreements),
        "disagreements_samples": disagreements[:20],
        "honest_cert_checked": cert_checked,
        "honest_cert_accepted": cert_accepted,
        "honest_cert_rejected": len(cert_failures),
        "honest_cert_acceptance_rate_pct": accept_rate,
        "cert_failures_count": len(cert_failures),
        "cert_failures_samples": cert_failures[:20],
        "cex_failures_count": cex_failures,
        "pass": (len(disagreements) == 0 and len(cert_failures) == 0 and cex_failures == 0),
        "verdict_vs_truth": dict(sorted(verdicts.items())),
        "by_stage": dict(sorted(by_stage.items())),
        "timings_ms": {"median": _pct(times_ms, 0.5), "p90": _pct(times_ms, 0.9), "p99": _pct(times_ms, 0.99)},
    }
    (OUT_DIR / "j1_s3_5_3_small_width_exhaustive_summary.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(
        f"s3_5_3 DONE in {summary['elapsed_s']}s: checked={len(tasks)}, disagree={len(disagreements)}, "
        f"honest_certs={cert_accepted}/{cert_checked} (fail={len(cert_failures)})"
    )
    return summary


# ---------------------------------------------------------------------------
# Suite 3.5.4: Randomized & Semantic Certificate Tamper Rejection (DIRECTIVE_04 §3.5.4 + 04A §2.2, §3)
# ---------------------------------------------------------------------------


def mutate_const_for_binding_tamper(expr: str) -> str:
    """Modify a single constant in `expr` (never in ** or << rhs); fallback to '(expr) + 1'."""
    try:
        tree = ast.parse(expr, mode="eval")
        consts: List[ast.Constant] = []

        def walk(node: ast.AST, locked: bool = False) -> None:
            if isinstance(node, ast.Constant) and isinstance(node.value, int) and not isinstance(node.value, bool) and not locked:
                consts.append(node)
                return
            if isinstance(node, ast.BinOp):
                walk(node.left, locked)
                rhs_locked = locked or isinstance(node.op, (ast.Pow, ast.LShift, ast.RShift))
                walk(node.right, rhs_locked)
                return
            for ch in ast.iter_child_nodes(node):
                walk(ch, locked)

        walk(tree)
        if consts:
            consts[0].value = int(consts[0].value) + 1
            out = ast.unparse(tree)
            if out != expr:
                return out
    except Exception:
        pass
    return f"({expr}) + 1"


def tamper_in_range_state_swaps(cert: Dict[str, Any], rng: random.Random) -> List[Tuple[str, Dict[str, Any]]]:
    """Generate genuine in-range valid-ID semantic tampers (zero out-of-bounds IDs!):
      1. `state_map_valid_swap`: swap two distinct valid target state IDs in a derivation's `state_map`.
      2. `nexts_valid_swap`: swap two distinct valid transition target IDs in an atom's `nexts`.
    """
    if cert.get("cert_type") not in ("A6_CARRY_AUTOMATON_POTENTIAL", "RULE1_ATOM_SIMP_MINTERM_POLY"):
        return []
    atoms = cert.get("atoms", [])
    derivs = cert.get("derivations", [])
    out: List[Tuple[str, Dict[str, Any]]] = []

    # 1. Valid in-range state_map swap
    smap_sites: List[Tuple[int, int, int, int]] = []  # (d_idx, layer_i, ent_a, ent_b)
    for d_idx, d in enumerate(derivs):
        smap = d.get("state_map")
        if not smap:
            continue
        aid = d["atom_id"]
        a_outs = atoms[aid]["outs"]
        for li, layer_entries in enumerate(smap):
            if len(a_outs[li]) < 2 or len(layer_entries) < 2:
                continue
            by_tgt: Dict[int, int] = {}
            for e_idx, entry in enumerate(layer_entries):
                tgt = entry[-1]
                if tgt not in by_tgt:
                    by_tgt[tgt] = e_idx
            if len(by_tgt) >= 2:
                tgts = sorted(by_tgt.keys())
                smap_sites.append((d_idx, li, by_tgt[tgts[0]], by_tgt[tgts[1]]))
    if smap_sites:
        d_idx, li, e1, e2 = rng.choice(smap_sites)
        c = copy.deepcopy(cert)
        le = c["derivations"][d_idx]["state_map"][li]
        le[e1][-1], le[e2][-1] = le[e2][-1], le[e1][-1]
        out.append(("state_map_valid_swap", c))

    # 2. Valid in-range transition target swap in atom.nexts
    nexts_sites: List[Tuple[int, int, int, int, int]] = []  # (a_idx, layer_i, q, s1, s2)
    nexts_alt_sites: List[Tuple[int, int, int, int, int]] = []  # (a_idx, layer_i, q, s, new_valid_tgt)
    for a_idx, a in enumerate(atoms):
        a_outs = a["outs"]
        a_nexts = a["nexts"]
        for li, ln in enumerate(a_nexts):
            n_nxt = len(a_outs[li + 1])
            if n_nxt < 2:
                continue
            for q, nt in enumerate(ln):
                by_val: Dict[int, int] = {}
                for s_i, tgt in enumerate(nt):
                    if tgt not in by_val:
                        by_val[tgt] = s_i
                if len(by_val) >= 2:
                    vals = sorted(by_val.keys())
                    nexts_sites.append((a_idx, li, q, by_val[vals[0]], by_val[vals[1]]))
                elif nt:
                    nexts_alt_sites.append((a_idx, li, q, 0, (nt[0] + 1) % n_nxt))
    if nexts_sites:
        a_idx, li, q, s1, s2 = rng.choice(nexts_sites)
        c = copy.deepcopy(cert)
        nt = c["atoms"][a_idx]["nexts"][li][q]
        nt[s1], nt[s2] = nt[s2], nt[s1]
        out.append(("nexts_valid_swap", c))
    elif nexts_alt_sites:
        a_idx, li, q, s_i, new_tgt = rng.choice(nexts_alt_sites)
        c = copy.deepcopy(cert)
        c["atoms"][a_idx]["nexts"][li][q][s_i] = new_tgt
        out.append(("nexts_valid_swap", c))

    return out


def tamper_paired_const_and_u00(cert: Dict[str, Any]) -> Optional[Dict[str, Any]]:
    """Paired compensating edit: K += 1 and U[0][0] -= 1 (mod 2^w) so (K + U[0][0]) mod 2^w == 0 still holds."""
    if cert.get("cert_type") != "A6_CARRY_AUTOMATON_POTENTIAL":
        return None
    c = copy.deepcopy(cert)
    mask = (1 << c["width"]) - 1
    c["diff_weighted"]["K"] = (c["diff_weighted"]["K"] + 1) & mask
    c["potential"]["K"] = (c["potential"]["K"] + 1) & mask
    c["potential"]["U"][0][0] = (c["potential"]["U"][0][0] - 1) & mask
    assert ((c["diff_weighted"]["K"] + c["potential"]["U"][0][0]) & mask) == 0
    return c


def tamper_paired_const_and_u00_consistent_dag(
    obf: str, out_e: str, width: int, cert: Dict[str, Any]
) -> Optional[Tuple[str, str, Dict[str, Any]]]:
    """Strongest paired compensating edit: build honest DAG + node_proofs for '(obf) + 1' so
    steps 1..5 AND final sum (K' + U'[0][0]) mod 2^w == 0 ALL pass; ONLY the layer-0 potential
    recurrence catches the forged U'[0][0] = U[0][0] - 1!
    """
    if cert.get("cert_type") != "A6_CARRY_AUTOMATON_POTENTIAL":
        return None
    c = copy.deepcopy(cert)
    mask = (1 << width) - 1
    # Append valid CONST(1) atom and derivation
    aid_one = len(c["atoms"])
    c["atoms"].append(
        {
            "id": aid_one,
            "width": width,
            "streams": [],
            "outs": [[1]] + [[0] for _ in range(width - 1)],
            "nexts": [[[0]] for _ in range(width - 1)],
        }
    )
    did_one = len(c["derivations"])
    c["derivations"].append(
        {"deriv_id": did_one, "kind": "CONST", "val": 1 & mask, "width": width, "atom_id": aid_one}
    )
    # Extend dag1 with ADD(old_root, CONST(1))
    old_root = c["dag1"]["root"]
    max_nid = max(nd["id"] for nd in c["dag1"]["nodes"])
    nid_one = max_nid + 1
    nid_add = max_nid + 2
    c["dag1"]["nodes"].append({"id": nid_one, "op": "CONST", "lhs": -1, "rhs": -1, "val": 1})
    c["dag1"]["nodes"].append({"id": nid_add, "op": "ADD", "lhs": old_root, "rhs": nid_one, "val": 0})
    c["dag1"]["root"] = nid_add
    # Add valid node_proofs for CONST(1) and ADD
    c["node_proofs_1"][str(nid_one)] = {
        "weighted": {"K": 1 & mask, "terms": []},
        "bit_atom": aid_one,
        "deriv_id": did_one,
    }
    w_add = copy.deepcopy(c["node_proofs_1"][str(old_root)]["weighted"])
    w_add["K"] = (w_add["K"] + 1) & mask
    c["node_proofs_1"][str(nid_add)] = {"weighted": w_add}
    # Update diff_weighted.K and potential.K by +1, compensate U[0][0] by -1
    c["diff_weighted"]["K"] = (c["diff_weighted"]["K"] + 1) & mask
    c["potential"]["K"] = (c["potential"]["K"] + 1) & mask
    c["potential"]["U"][0][0] = (c["potential"]["U"][0][0] - 1) & mask
    assert ((c["diff_weighted"]["K"] + c["potential"]["U"][0][0]) & mask) == 0
    return f"({obf}) + 1", out_e, c


def _random_tamper_cert(cert: Dict[str, Any], rng: random.Random) -> Dict[str, Any]:
    """Apply a guaranteed non-trivial random mutation (structural + semantic) to a valid JSON certificate."""
    ct = cert["cert_type"]
    c = copy.deepcopy(cert)
    if ct == "A6_CARRY_AUTOMATON_POTENTIAL":
        ops = [
            "atom_out",
            "pot_u",
            "diff_k",
            "dag_op",
            "deriv_drop",
            "width",
            "node_proof_k",
            "state_map_valid",
            "paired_const_u00",
        ]
        op = rng.choice(ops)
        if op == "atom_out" and c["atoms"]:
            a = rng.choice(c["atoms"])
            li = rng.randrange(len(a["outs"]))
            qi = rng.randrange(len(a["outs"][li]))
            a["outs"][li][qi] ^= 1
            return c
        if op == "pot_u":
            li = rng.randrange(len(c["potential"]["U"]))
            qi = rng.randrange(len(c["potential"]["U"][li]))
            c["potential"]["U"][li][qi] ^= 1
            return c
        if op == "diff_k":
            c["diff_weighted"]["K"] = (c["diff_weighted"]["K"] + 1) & ((1 << c["width"]) - 1)
            return c
        if op == "dag_op":
            nd = rng.choice(c["dag1"]["nodes"])
            nd["op"] = "XOR" if nd["op"] != "XOR" else "AND"
            return c
        if op == "deriv_drop" and c["derivations"]:
            c["derivations"].pop(rng.randrange(len(c["derivations"])))
            return c
        if op == "node_proof_k":
            k = rng.choice(list(c["node_proofs_1"].keys()))
            c["node_proofs_1"][k]["weighted"]["K"] = (c["node_proofs_1"][k]["weighted"]["K"] + 1) & ((1 << c["width"]) - 1)
            return c
        if op == "state_map_valid":
            swaps = tamper_in_range_state_swaps(cert, rng)
            if swaps:
                return rng.choice(swaps)[1]
            smaps = [d for d in c["derivations"] if "state_map" in d and d["state_map"]]
            if smaps:
                d = rng.choice(smaps)
                li = rng.randrange(len(d["state_map"]))
                d["state_map"][li][0][-1] = 999999
                return c
        if op == "paired_const_u00":
            pc = tamper_paired_const_and_u00(cert)
            if pc is not None:
                return pc
        c["width"] += 1
        return c

    if ct == "RULE1_SYNTACTIC_MINTERM_POLY":
        ops = ["exp_poly", "mt_formula", "mt_drop", "atom_exp", "opaque", "width"]
        op = rng.choice(ops)
        if op == "exp_poly":
            c["expanded_poly"] = [[[], 1]]
            return c
        if op == "mt_formula" and c["minterm_basis"]:
            rng.choice(c["minterm_basis"])["formula"] = "(__tampered__)"
            return c
        if op == "mt_drop" and c["minterm_basis"]:
            c["minterm_basis"].pop(rng.randrange(len(c["minterm_basis"])))
            return c
        if op == "atom_exp" and c["atom_expansions"]:
            ae = rng.choice(c["atom_expansions"])
            if ae["poly"]:
                ae["poly"][0][1] = (ae["poly"][0][1] + 1) & ((1 << c["width"]) - 1) or 1
                return c
        if op == "opaque" and c["opaque_atoms"]:
            rng.choice(c["opaque_atoms"])["expr"] = "(0)"
            return c
        c["width"] += 1
        return c

    if ct == "RULE1_ATOM_SIMP_MINTERM_POLY":
        ops = ["exp_poly", "atom_out", "simp_res", "deriv_drop", "sym_id", "state_map_valid", "width"]
        op = rng.choice(ops)
        if op == "exp_poly":
            c["expanded_poly"] = [[[], 1]]
            return c
        if op == "atom_out" and c["atoms"]:
            a = rng.choice(c["atoms"])
            a["outs"][0][0] ^= 1
            return c
        if op == "simp_res" and c["simplified_subtrees"]:
            rng.choice(c["simplified_subtrees"])["result_atom_id"] += 100
            return c
        if op == "deriv_drop" and c["derivations"]:
            c["derivations"].pop(rng.randrange(len(c["derivations"])))
            return c
        if op == "sym_id" and c["symbolic_atoms"]:
            rng.choice(c["symbolic_atoms"])["sym_id"] += 5
            return c
        if op == "state_map_valid":
            swaps = tamper_in_range_state_swaps(cert, rng)
            if swaps:
                return rng.choice(swaps)[1]
        c["width"] += 1
        return c

    if ct == "RULE2_FALLING_FACTORIAL":
        ops = ["mon_c", "ff_c", "ff_v2c", "ff_v2f", "ff_v2s", "ff_drop", "width"]
        op = rng.choice(ops)
        if op == "mon_c" and c["monomial_poly"]:
            m = rng.choice(c["monomial_poly"])
            m["coeff"] = (m["coeff"] ^ 1) or 2
            return c
        if op == "ff_c" and c["ff_terms"]:
            t = rng.choice(c["ff_terms"])
            t["coeff"] = (t["coeff"] ^ 1) or 2
            return c
        if op == "ff_v2c" and c["ff_terms"]:
            rng.choice(c["ff_terms"])["v2_coeff"] += 1
            return c
        if op == "ff_v2f" and c["ff_terms"] and c["ff_terms"][0]["v2_facts"]:
            rng.choice(c["ff_terms"])["v2_facts"][0] += 1
            return c
        if op == "ff_v2s" and c["ff_terms"]:
            rng.choice(c["ff_terms"])["v2_sum"] += 1
            return c
        if op == "ff_drop" and c["ff_terms"]:
            c["ff_terms"].pop(rng.randrange(len(c["ff_terms"])))
            return c
        c["width"] += 1
        return c

    c["cert_type"] = "TAMPERED"
    return c


def run_s3_5_4(n_per_family: int = 50, tampers_per_cert: int = 10) -> dict:
    """Collect real dev certificates for all 3 certified families + run randomized & semantic tamper controls."""
    la0 = _load_avg()
    t0 = time.perf_counter()
    dev_rows = _load_dev_rows_with_exprs()
    rng = random.Random(20261204)

    # Sample candidate dev rows likely to hit A6 (including stateful carry-det!), Rule1 syntactic, Rule1 atom-simp, and Rule2
    in_rows = [r for r in dev_rows if r["row_class"] == "IN"]
    out_rows = [r for r in dev_rows if r["row_class"] == "OUT"]
    rng.shuffle(in_rows)
    rng.shuffle(out_rows)

    collected: Dict[str, List[Tuple[str, str, int, Dict[str, Any]]]] = defaultdict(list)
    targets = {
        "A6_CARRY_AUTOMATON_POTENTIAL": n_per_family,
        "RULE1_SYNTACTIC_MINTERM_POLY": n_per_family,
        "RULE1_ATOM_SIMP_MINTERM_POLY": 25,
        "RULE2_FALLING_FACTORIAL": n_per_family,
    }

    stateful_a6_count = 0
    for r in in_rows:
        if len(collected["A6_CARRY_AUTOMATON_POTENTIAL"]) >= targets["A6_CARRY_AUTOMATON_POTENTIAL"] and stateful_a6_count >= 15:
            break
        res = prove_joint_pair(r["obf"], r["gt"], w=64, timeout_s=5.0, emit_cert=True)
        if res.verdict == "PROVED_EQUAL" and res.cert_obj is not None and res.cert_type == "A6_CARRY_AUTOMATON_POTENTIAL":
            has_multistate = any(len(ly) >= 2 for a in res.cert_obj["atoms"] for ly in a["outs"])
            if len(collected["A6_CARRY_AUTOMATON_POTENTIAL"]) < targets["A6_CARRY_AUTOMATON_POTENTIAL"]:
                collected[res.cert_type].append((r["obf"], r["gt"], 64, res.cert_obj))
                if has_multistate:
                    stateful_a6_count += 1
            elif has_multistate and stateful_a6_count < 15:
                collected[res.cert_type].append((r["obf"], r["gt"], 64, res.cert_obj))
                stateful_a6_count += 1

    for r in out_rows:
        if all(len(collected[k]) >= targets[k] for k in ("RULE1_SYNTACTIC_MINTERM_POLY", "RULE1_ATOM_SIMP_MINTERM_POLY", "RULE2_FALLING_FACTORIAL")):
            break
        res = prove_joint_pair(r["obf"], r["gt"], w=64, timeout_s=5.0, emit_cert=True)
        if res.verdict == "PROVED_EQUAL" and res.cert_obj is not None and res.cert_type in targets:
            if len(collected[res.cert_type]) < targets[res.cert_type]:
                collected[res.cert_type].append((r["obf"], r["gt"], 64, res.cert_obj))

    valid_checked = Counter()
    valid_passed = Counter()
    tamper_tested = Counter()
    tamper_rejected = Counter()
    semantic_tested = Counter()
    semantic_rejected = Counter()
    tamper_accepted_bugs: List[dict] = []

    for ctype, items in sorted(collected.items()):
        for idx, (obf, gt, w, cert) in enumerate(items):
            # 1. Honest certificate MUST be accepted 100% (DIRECTIVE_04A §3)
            valid_checked[ctype] += 1
            vr = verify_certificate(obf, gt, w, cert)
            if vr.ok:
                valid_passed[ctype] += 1
            else:
                tamper_accepted_bugs.append({"kind": "valid_rejected", "cert_type": ctype, "idx": idx, "err": vr.error})

            # 2. Semantic tamper A: cross-expression binding (genuine cert vs 1-const-mutated obf & out)
            for side, (m_obf, m_gt) in (
                ("obf", (mutate_const_for_binding_tamper(obf), gt)),
                ("out", (obf, mutate_const_for_binding_tamper(gt))),
            ):
                semantic_tested["cross_expr_binding"] += 1
                tr = verify_certificate(m_obf, m_gt, w, cert)
                if not tr.ok:
                    semantic_rejected["cross_expr_binding"] += 1
                else:
                    tamper_accepted_bugs.append({"kind": f"cross_expr_binding_{side}_accepted", "cert_type": ctype, "idx": idx})

            # 3. Semantic tamper B: valid in-range state_map / nexts ID swaps (zero OOB)
            for swap_kind, tc in tamper_in_range_state_swaps(cert, rng):
                semantic_tested[swap_kind] += 1
                tr = verify_certificate(obf, gt, w, tc)
                if not tr.ok:
                    semantic_rejected[swap_kind] += 1
                else:
                    tamper_accepted_bugs.append({"kind": f"{swap_kind}_accepted", "cert_type": ctype, "idx": idx})

            # 4. Semantic tamper C: paired compensating edit K+1 & U[0][0]-1 (both direct & consistent-DAG)
            pc = tamper_paired_const_and_u00(cert)
            if pc is not None:
                semantic_tested["paired_const_u00_direct"] += 1
                tr = verify_certificate(obf, gt, w, pc)
                if not tr.ok:
                    semantic_rejected["paired_const_u00_direct"] += 1
                else:
                    tamper_accepted_bugs.append({"kind": "paired_const_u00_direct_accepted", "cert_type": ctype, "idx": idx})

            p_dag = tamper_paired_const_and_u00_consistent_dag(obf, gt, w, cert)
            if p_dag is not None:
                m_obf, m_gt, tc = p_dag
                semantic_tested["paired_const_u00_consistent_dag"] += 1
                tr = verify_certificate(m_obf, m_gt, w, tc)
                if (not tr.ok) and tr.error is not None and "potential recurrence failed" in tr.error:
                    semantic_rejected["paired_const_u00_consistent_dag"] += 1
                else:
                    tamper_accepted_bugs.append(
                        {"kind": "paired_const_u00_consistent_dag_wrong_result", "cert_type": ctype, "idx": idx, "ok": tr.ok, "err": tr.error}
                    )

            # 5. Randomized structural + semantic tampers
            for t_i in range(tampers_per_cert):
                tc = _random_tamper_cert(cert, rng)
                tamper_tested[ctype] += 1
                tr = verify_certificate(obf, gt, w, tc)
                if not tr.ok:
                    tamper_rejected[ctype] += 1
                else:
                    tamper_accepted_bugs.append({"kind": "tamper_accepted", "cert_type": ctype, "idx": idx, "t_i": t_i})

    total_valid_checked = sum(valid_checked.values())
    total_valid_passed = sum(valid_passed.values())
    required_semantic_kinds = (
        "cross_expr_binding",
        "state_map_valid_swap",
        "nexts_valid_swap",
        "paired_const_u00_direct",
        "paired_const_u00_consistent_dag",
    )
    all_semantic_covered = all(semantic_tested[k] > 0 and semantic_rejected[k] == semantic_tested[k] for k in required_semantic_kinds)
    summary = {
        "stage": "J1_s3_5_4_cert_tamper_control",
        "provenance": _git_provenance(),
        "load_avg_start": la0,
        "load_avg_end": _load_avg(),
        "elapsed_s": round(time.perf_counter() - t0, 2),
        "valid_checked": dict(valid_checked),
        "valid_passed": dict(valid_passed),
        "honest_cert_rejected": total_valid_checked - total_valid_passed,
        "honest_cert_acceptance_rate_pct": 100.0 if total_valid_checked == 0 else round(100.0 * total_valid_passed / total_valid_checked, 4),
        "tamper_tested": dict(tamper_tested),
        "tamper_rejected": dict(tamper_rejected),
        "semantic_tamper_tested": dict(sorted(semantic_tested.items())),
        "semantic_tamper_rejected": dict(sorted(semantic_rejected.items())),
        "all_semantic_controls_covered": all_semantic_covered,
        "failures_count": len(tamper_accepted_bugs),
        "failures": tamper_accepted_bugs[:20],
        "pass": (
            len(tamper_accepted_bugs) == 0
            and total_valid_checked > 0
            and total_valid_passed == total_valid_checked
            and all_semantic_covered
        ),
    }
    (OUT_DIR / "j1_s3_5_4_cert_tamper_summary.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(
        f"s3_5_4 DONE in {summary['elapsed_s']}s: valid={dict(valid_passed)}/{dict(valid_checked)}, "
        f"rand_rej={dict(tamper_rejected)}/{dict(tamper_tested)}, "
        f"semantic_rej={dict(semantic_rejected)}/{dict(semantic_tested)}, fails={len(tamper_accepted_bugs)}"
    )
    return summary


# ---------------------------------------------------------------------------
# Dev Benchmark: Repo dev (17,653) + Track-2 dev raw (3,273) & dedup (3,078)
# ---------------------------------------------------------------------------


def run_dev_bench(workers: int, timeout_s: float, verify_certs: bool = True) -> dict:
    la0 = _load_avg()
    t0 = time.perf_counter()
    dev_repo = _load_dev_rows_with_exprs()
    dev_t2_raw = _load_track2_dev(TRACK2_DEV_RAW)
    dev_t2_dedup_qids = {r["qid"] for r in _load_track2_dev(TRACK2_DEV_DEDUP)}

    # 1. Repo dev (17,653 rows)
    repo_tasks = [
        (f"dev:{r['dataset_id']}#{r['row_idx']}", r["dataset_id"], r["obf"], r["gt"], 64, timeout_s, verify_certs)
        for r in dev_repo
    ]
    repo_jsonl = OUT_DIR / "j1_dev_repo_17653.jsonl"
    repo_verdicts = Counter()
    repo_by_route: Dict[str, Counter] = defaultdict(Counter)
    repo_by_stage = Counter()
    repo_by_cert_type = Counter()
    repo_times: List[float] = []
    repo_cert_checked = 0
    repo_cert_ok = 0
    repo_cert_fail = 0
    repo_cert_fail_samples: List[dict] = []
    repo_cex_fail = 0
    repo_verify_times: List[float] = []

    with repo_jsonl.open("w", encoding="utf-8") as fout:
        with _MP_CTX.Pool(processes=workers) as pool:
            for rec in pool.imap(_eval_dev_bench_item, repo_tasks, chunksize=16):
                fout.write(json.dumps(rec, separators=(",", ":")) + "\n")
                repo_verdicts[rec["verdict"]] += 1
                repo_by_route[rec["route"]][rec["verdict"]] += 1
                repo_by_stage[f"{rec['verdict']}:{rec['stage']}"] += 1
                if rec["cert_type"]:
                    repo_by_cert_type[rec["cert_type"]] += 1
                repo_times.append(rec["ms"])
                if rec["cert_verified"] is not None:
                    repo_cert_checked += 1
                    repo_verify_times.append(rec["verify_ms"])
                    if rec["cert_verified"]:
                        repo_cert_ok += 1
                    else:
                        repo_cert_fail += 1
                        if len(repo_cert_fail_samples) < 20:
                            repo_cert_fail_samples.append(rec)
                if rec["verdict"] == "REFUTED" and rec["cex_ok"] is not True:
                    repo_cex_fail += 1

    # 2. Track-2 dev raw (3,273 rows) + dedup view (3,078 rows)
    t2_tasks = [
        (r["qid"], str(r.get("dataset")), r["obf"], r["out"], int(r.get("width", 64)), timeout_s, verify_certs)
        for r in dev_t2_raw
    ]
    t2_jsonl = OUT_DIR / "j1_dev_track2_3273.jsonl"
    t2_raw_v = Counter()
    t2_raw_stage = Counter()
    t2_raw_route: Dict[str, Counter] = defaultdict(Counter)
    t2_raw_ct = Counter()
    t2_raw_times: List[float] = []
    t2_dedup_v = Counter()
    t2_dedup_stage = Counter()
    t2_dedup_ct = Counter()
    t2_cert_checked = 0
    t2_cert_ok = 0
    t2_cert_fail = 0
    t2_cert_fail_samples: List[dict] = []
    t2_cex_fail = 0
    t2_verify_times: List[float] = []

    with t2_jsonl.open("w", encoding="utf-8") as fout:
        with _MP_CTX.Pool(processes=workers) as pool:
            for rec in pool.imap(_eval_dev_bench_item, t2_tasks, chunksize=16):
                in_dedup = rec["qid"] in dev_t2_dedup_qids
                rec["in_dedup"] = in_dedup
                fout.write(json.dumps(rec, separators=(",", ":")) + "\n")
                t2_raw_v[rec["verdict"]] += 1
                t2_raw_stage[f"{rec['verdict']}:{rec['stage']}"] += 1
                t2_raw_route[rec["route"]][rec["verdict"]] += 1
                if rec["cert_type"]:
                    t2_raw_ct[rec["cert_type"]] += 1
                t2_raw_times.append(rec["ms"])
                if in_dedup:
                    t2_dedup_v[rec["verdict"]] += 1
                    t2_dedup_stage[f"{rec['verdict']}:{rec['stage']}"] += 1
                    if rec["cert_type"]:
                        t2_dedup_ct[rec["cert_type"]] += 1
                if rec["cert_verified"] is not None:
                    t2_cert_checked += 1
                    t2_verify_times.append(rec["verify_ms"])
                    if rec["cert_verified"]:
                        t2_cert_ok += 1
                    else:
                        t2_cert_fail += 1
                        if len(t2_cert_fail_samples) < 20:
                            t2_cert_fail_samples.append(rec)
                if rec["verdict"] == "REFUTED" and rec["cex_ok"] is not True:
                    t2_cex_fail += 1

    repo_accept_rate = 100.0 if repo_cert_checked == 0 else round(100.0 * repo_cert_ok / repo_cert_checked, 4)
    t2_accept_rate = 100.0 if t2_cert_checked == 0 else round(100.0 * t2_cert_ok / t2_cert_checked, 4)
    summary = {
        "stage": "J1_dev_benchmark",
        "provenance": _git_provenance(),
        "load_avg_start": la0,
        "load_avg_end": _load_avg(),
        "elapsed_s": round(time.perf_counter() - t0, 2),
        "pass": (repo_cert_fail == 0 and t2_cert_fail == 0 and repo_cex_fail == 0 and t2_cex_fail == 0),
        "repo_dev": {
            "total": len(dev_repo),
            "verdicts": dict(sorted(repo_verdicts.items())),
            "by_route": {k: dict(sorted(c.items())) for k, c in sorted(repo_by_route.items())},
            "by_stage": dict(sorted(repo_by_stage.items())),
            "by_cert_type": dict(sorted(repo_by_cert_type.items())),
            "cert_checked": repo_cert_checked,
            "cert_ok": repo_cert_ok,
            "cert_fail": repo_cert_fail,
            "honest_cert_acceptance_rate_pct": repo_accept_rate,
            "cert_fail_samples": repo_cert_fail_samples,
            "cex_fail": repo_cex_fail,
            "timings_ms": {"median": _pct(repo_times, 0.5), "p90": _pct(repo_times, 0.9), "p99": _pct(repo_times, 0.99)},
            "cert_verify_ms": {"median": _pct(repo_verify_times, 0.5), "p90": _pct(repo_verify_times, 0.9), "p99": _pct(repo_verify_times, 0.99)},
        },
        "track2_dev_raw": {
            "total": len(dev_t2_raw),
            "verdicts": dict(sorted(t2_raw_v.items())),
            "by_route": {k: dict(sorted(c.items())) for k, c in sorted(t2_raw_route.items())},
            "by_stage": dict(sorted(t2_raw_stage.items())),
            "by_cert_type": dict(sorted(t2_raw_ct.items())),
            "cert_checked": t2_cert_checked,
            "cert_ok": t2_cert_ok,
            "cert_fail": t2_cert_fail,
            "honest_cert_acceptance_rate_pct": t2_accept_rate,
            "cert_fail_samples": t2_cert_fail_samples,
            "cex_fail": t2_cex_fail,
            "timings_ms": {"median": _pct(t2_raw_times, 0.5), "p90": _pct(t2_raw_times, 0.9), "p99": _pct(t2_raw_times, 0.99)},
            "cert_verify_ms": {"median": _pct(t2_verify_times, 0.5), "p90": _pct(t2_verify_times, 0.9), "p99": _pct(t2_verify_times, 0.99)},
        },
        "track2_dev_dedup": {
            "total": len(dev_t2_dedup_qids),
            "verdicts": dict(sorted(t2_dedup_v.items())),
            "by_stage": dict(sorted(t2_dedup_stage.items())),
            "by_cert_type": dict(sorted(t2_dedup_ct.items())),
        },
    }
    (OUT_DIR / "j1_dev_benchmark_summary.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(
        f"dev_bench DONE in {summary['elapsed_s']}s: repo_dev={dict(repo_verdicts)} (certs={repo_cert_ok}/{repo_cert_checked}, fail={repo_cert_fail}), "
        f"track2_dev={dict(t2_raw_v)} (certs={t2_cert_ok}/{t2_cert_checked}, fail={t2_cert_fail})"
    )
    return summary


def main() -> int:
    ap = argparse.ArgumentParser(description="J1 dev-only soundness & benchmark harness (run ONLY when machine is idle!).")
    ap.add_argument("--suite", choices=["s3_5_1", "s3_5_2", "s3_5_3", "s3_5_4", "dev_bench", "all"], required=True)
    ap.add_argument("--workers", type=int, default=4)
    ap.add_argument("--timeout-s", type=float, default=10.0)
    args = ap.parse_args()
    assert 1 <= args.workers <= 8
    OUT_DIR.mkdir(parents=True, exist_ok=True)

    results: List[dict] = []
    if args.suite in ("s3_5_4", "all"):
        results.append(run_s3_5_4())
    if args.suite in ("s3_5_3", "all"):
        results.append(run_s3_5_3(args.workers, args.timeout_s))
    if args.suite in ("s3_5_1", "all"):
        results.append(run_s3_5_1(args.workers, args.timeout_s))
    if args.suite in ("s3_5_2", "all"):
        results.append(run_s3_5_2(args.workers, args.timeout_s))
    if args.suite in ("dev_bench", "all"):
        results.append(run_dev_bench(args.workers, args.timeout_s, verify_certs=True))
    return 0 if all(r.get("pass", False) for r in results) else 1


if __name__ == "__main__":
    raise SystemExit(main())
