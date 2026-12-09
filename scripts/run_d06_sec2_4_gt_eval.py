#!/usr/bin/env python3
"""DIRECTIVE_06 §2.4: Ground-Truth (`obf == gt/tgt`) Evaluation & Published Baselines.

Discipline (§2.4, §4.5, §4.6, §6):
  - Zero changes to `src/` (`j1-frozen`).
  - Zero hardcoded machine/user absolute paths (`--track2-root` defaults to `../mba_neurosym_lab`).
  - No non-permissive raw expression strings written into committed summary JSON (§4.6).
  - Evaluates:
      1. All 55 third-party datasets with ground truth in `data/third_party/MANIFEST.json` (`87,525` rows =
         `17,653` `dev` from `results/j1/j1_dev_repo_17653.jsonl` + `69,872` `test` from `results/j2/j2_suite_c.jsonl`),
         reporting `J1_CERTIFIED_NOSMT` and `J1_TOTAL_NOSMT`, alongside frozen S2 sampled SMT results (`2,098` rows)
         and published numbers/citations/metric differences from original papers/tools.
      2. All 8 `hardsets_v1` datasets containing reference answers (`3,990` total rows, `3,664` rows with non-null `tgt`),
         running `J1` (with independent certificate verification) AND the two strongest Gate-M SMT configurations
         (`bitwuzla` default & `z3` default, `10.0s` single-threaded including parse) under `j2-harness-v2`
         process-group `os.killpg(SIGKILL)` + `RLIMIT_AS = 4 GiB` isolation.
"""

from __future__ import annotations

import argparse
import collections
import datetime
import hashlib
import json
import os
import queue
import resource
import select
import shutil
import signal
import subprocess
import sys
import tempfile
import threading
import time
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from typing import Any, Deque, Dict, Iterator, List, Optional, Sequence, Tuple

os.environ["RAYON_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"
os.environ["NUMEXPR_NUM_THREADS"] = "1"

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))

import bitwuzla
import z3

from src.cert_verify.verify_cert import verify_certificate
from src.eval_ref import eval_dag_scalar
from src.ir import ExprDAG, align_var_names
from src.joint.dispatcher import prove_joint_pair
from src.parser import ParseError, parse_pair

WORKER_RLIMIT_AS_BYTES = 4 * 1024 * 1024 * 1024
WORKER_RECYCLE_MAX_TASKS = 250
WORKER_RECYCLE_MAX_RSS_BYTES = 1 * 1024 * 1024 * 1024
HARDKILL_GRACE_S = 0.25

HARDSET_GT_DATASETS: Tuple[str, ...] = (
    "real_cobra_obfuscatorx",
    "simplifier_bools_with_consts",
    "simplifier_permutation64",
    "cobra_oses_all",
    "qsynth_ea_full",
    "simplifier_msimba",
    "simplifier_univariate64",
    "simplifier_multivariate64",
)

CERTIFIED_TYPES = frozenset(
    {
        "A6_CARRY_AUTOMATON_POTENTIAL",
        "RULE1_SYNTACTIC_MINTERM_POLY",
        "RULE1_ATOM_SIMP_MINTERM_POLY",
        "RULE2_FALLING_FACTORIAL",
    }
)


def _git_provenance(allow_dirty: bool) -> dict:
    j1_commit = subprocess.check_output(["git", "rev-parse", "j1-frozen^{commit}"], cwd=ROOT, text=True).strip()
    diff_src = subprocess.check_output(["git", "diff", j1_commit, "--", "src/"], cwd=ROOT, text=True)
    if diff_src:
        raise RuntimeError("CODE LOCK VIOLATION: src/ differs from j1-frozen!")
    head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    porcelain = subprocess.check_output(["git", "status", "--porcelain"], cwd=ROOT, text=True).strip()
    dirty = bool(porcelain)
    if dirty and not allow_dirty:
        raise RuntimeError(f"Refusing to run on dirty git tree (§6):\n{porcelain}")
    la = os.getloadavg()
    return {
        "git_head": head,
        "git_dirty": dirty,
        "j1_frozen_commit": j1_commit,
        "src_diff_vs_j1_frozen_bytes": 0,
        "generated_at_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(timespec="seconds"),
        "load_1m": round(la[0], 3),
        "load_5m": round(la[1], 3),
        "load_15m": round(la[2], 3),
    }


def _rate_pct(num: int, den: int) -> float:
    return 0.0 if den <= 0 else round(100.0 * num / den, 2)


def _current_rss_bytes() -> int:
    try:
        statm = Path("/proc/self/statm").read_text(encoding="ascii").split()
        return int(statm[1]) * int(os.sysconf("SC_PAGESIZE"))
    except Exception:
        return 0


def _write_stdout_line(obj: dict) -> None:
    raw = (json.dumps(obj, separators=(",", ":"), ensure_ascii=False) + "\n").encode("utf-8")
    sys.stdout.buffer.write(raw)
    sys.stdout.buffer.flush()


# ---------------------------------------------------------------------------
# Published Baselines & Metric-Difference Metadata (§2.4 line 54)
# ---------------------------------------------------------------------------
PUBLISHED_FAMILY_BASELINES: Dict[str, dict] = {
    "loki_tiny": {
        "published_numbers": (
            "GAMBA 100.0% (25,000/25,000), CoBRA 100.0% (25,000/25,000); "
            "LOKI USENIX'22 reports contemporary synthesizers/MBA-Blast drop to 0%--19% on deeper LOKI tiers."
        ),
        "citations": (
            "Schloegel et al., USENIX Security 2022; Reichenwallner & Meerwald-Stadler (GAMBA), WoRMA@EuroS&P 2023; "
            "Trail of Bits CoBRA DATASETS.md (2026)."
        ),
        "metric_difference": (
            "Published tools measure end-to-end simplification (`S(obf)` size/match + spot-check or optional Z3); "
            "our metric formally proves `obf == gt (mod 2^64)` with an independently checkable certificate."
        ),
    },
    "neureduce": {
        "published_numbers": (
            "NeuReduce 78.2% (7,824/10,000), Arybo 8.6%, SSPAM 14.2%, Syntia 15.8%, "
            "MBA-Flatten 85.6%, SiMBA 100.0%, GAMBA 100.0%, CoBRA 100.0%."
        ),
        "citations": (
            "Feng et al., Findings of EMNLP 2020; GAMBA arXiv:2305.06763v2 Table 2 (40 min timeout); "
            "CoBRA DATASETS.md (2026)."
        ),
        "metric_difference": (
            "GAMBA Table 2 counts `S(e) == e*` or `S(S(e)-S(e*)) == 0` / low-bitwidth SMT; "
            "CoBRA uses random 64-bit spot-checks by default; we prove exact 64-bit equivalence with certificates."
        ),
    },
    "simba_eseries": {
        "published_numbers": "SiMBA 100.0%, CoBRA 100.0% (16,000/16,000 across E1--E5, 2--5 vars).",
        "citations": "Reichenwallner & Meerwald-Stadler (SiMBA), CheckMATE@CCS 2022 (arXiv:2209.06335); CoBRA DATASETS.md (2026).",
        "metric_difference": (
            "SiMBA/CoBRA report simplification rate (verified on `{0,1}^t` or random 64-bit spot-checks); "
            "we emit machine-checkable 64-bit equivalence certificates for `obf == gt`."
        ),
    },
    "msimba_semilinear": {
        "published_numbers": (
            "MSiMBA reports mean output AST nodes vs ground truth: 3--7/3--7 (exact match) on modified E1--E5 (2--4 vars), "
            "12.29 vs 11.94 on semi-linear MBA-Obf, and 6.02 vs 5.00 on self-generated `msimba.txt` (vs GAMBA 124.12, ProMBA 190.18); "
            "CoBRA reports 1,000/1,000 (100.0%) simplified on `msimba.txt`."
        ),
        "citations": "Skees, arXiv:2406.10016v2 Tables 1--3 & §7.3 (2024); CoBRA DATASETS.md (2026).",
        "metric_difference": (
            "MSiMBA paper reports AST node-count proximity rather than formal equivalence rate; "
            "CoBRA default uses random 64-bit spot-checks; we formally prove `obf == gt (mod 2^64)`."
        ),
    },
    "mba_flatten": {
        "published_numbers": "CoBRA 100.0% on 2,060/3,008 parsed lines (948 lines skipped by CoBRA's parser).",
        "citations": "Liu et al., Security and Communication Networks 2022; CoBRA DATASETS.md (2026).",
        "metric_difference": (
            "Our `gamba__mba_flatten` parses all 3,000 data rows (including 940 rows skipped by CoBRA's benchmark harness) "
            "and formally proves `obf == gt (mod 2^64)`."
        ),
    },
    "pldi_mba_solver": {
        "published_numbers": (
            "Combined 3,000 rows (GAMBA Table 6): SSPAM 34.2%, Syntia 14.6%, MBA-Blast 58.8% (1,237 timeouts), "
            "MBA-Solver 96.6% (2,899/3,000, 101 timeouts; requires oracle subexpression column on nonpoly), "
            "MBA-Flatten 98.1% (57 timeouts), SiMBA 61.5%, GAMBA 100.0% (2,998 exact + 2 alg-diff); CoBRA 100.0% (3,019/3,019)."
        ),
        "citations": "Xu et al., PLDI 2021; GAMBA arXiv:2305.06763v2 Table 6; CoBRA DATASETS.md (2026).",
        "metric_difference": (
            "PLDI'21 `MBA-Solver` uses 2-bit Z3 check (`bitnumber=2` in artifact) + manual subexpression hints on nonpoly; "
            "GAMBA/CoBRA measure simplification without proof certificates; we prove 64-bit `obf == gt` from raw pairs alone."
        ),
    },
    "mba_blast": {
        "published_numbers": "CoBRA 100.0% (62/62 on `blast_dataset1`, 2,500/2,500 on `dataset2_64bit`); lean-mlir `Blase` evaluates `bv_mba` & `bv_automata_circuit` on `dataset2_64bit`.",
        "citations": "Liu et al., USENIX Security 2021; Bhat et al., OOPSLA 2025 (`lean-mlir`); CoBRA DATASETS.md (2026).",
        "metric_difference": (
            "MBA-Blast reports simplification rate; `lean-mlir` `bv_mba` proves linear MBAs in Lean 4 (`dataset2_64bit` has small constants in [-76, 82]); "
            "we prove 64-bit equivalence with external JSON certificates."
        ),
    },
    "mba_obfuscator": {
        "published_numbers": (
            "On 1,000 linear / 1,000 nonlinear subsets (GAMBA Tables 3--4): Arybo 56.9% / 8.4%, SSPAM 38.6% / 10.3%, "
            "Syntia 9.7% / 9.8%, NeuReduce 75.6% / 0.1%, MBA-Blast 100.0% / 14.7%, MBA-Flatten 100.0% / 95.3%, "
            "SiMBA 100.0% / 100.0%, GAMBA 100.0% / 100.0%; CoBRA 100.0%."
        ),
        "citations": "Liu et al., ICICS 2021 (`nhpcc502/MBA-Obfuscator`, MIT); GAMBA arXiv:2305.06763v2 Tables 3--4; CoBRA DATASETS.md (2026).",
        "metric_difference": (
            "Direct `MBA-Obfuscator` files contain 1,500 poly + 1,500 nonpoly rows (vs 1,000 linear + 1,000 nonlinear in GAMBA); "
            "prior tools measure simplification to linear GT; we formally prove `obf == gt (mod 2^64)`."
        ),
    },
    "simplifier_poly_perm_bools": {
        "published_numbers": (
            "CoBRA DATASETS.md reports 1,000/1,000 (100%) on `univariate64`, 1,000/1,000 (100%) on `multivariate64`, "
            "and 13/13 (100%) on `permutation64`; `bools-with-consts` (5 rows): 无 (no published table in Simplifier/CoBRA)."
        ),
        "citations": "Mazeworks Simplifier repo (2025); Trail of Bits CoBRA DATASETS.md (2026).",
        "metric_difference": (
            "CoBRA measures candidate simplification verified by random 64-bit spot-checks; "
            "we directly prove `obf == gt (mod 2^64)` with falling-factorial / minterm / carry-automaton certificates."
        ),
    },
    "samba_results_gamba": {
        "published_numbers": (
            "SaMBA ASIA CCS'26 reports DAG-size recovery rate on 1,000 e-graph-obfuscated expressions: "
            "GAMBA 41.80% size recovery (avg 56.19 -> 36.97 vs GT 10.21), ProMBA 26.99%, Syntia 10.5% valid (37.15% of valid semantically wrong). "
            "Direct `obf == gt` proof rate: 无."
        ),
        "citations": "König, Schmidt, König, Felbauer, & Schrittwieser, ACM ASIA CCS 2026 (`SaMBA`, Table 3 & §4.2).",
        "metric_difference": (
            "SaMBA evaluates syntactic size/depth/alternation recovery of deobfuscators rather than equivalence proving; "
            "we formally prove `obf == gt (mod 2^64)`."
        ),
    },
    "qsynth_ea": {
        "published_numbers": (
            "QSynth 69.0% (354/500, 1 min timeout), SiMBA 9.0% (45/500), GAMBA 98.4% (492/500, self-checked via `S(S(e)-S(e*))=0` without Z3), "
            "CoBRA 93.2% (466/500 simplified, 34 unsupported; spot-check verified)."
        ),
        "citations": "David et al., BAR 2020 (QSynth); GAMBA arXiv:2305.06763v2 Table 7; CoBRA DATASETS.md (2026).",
        "metric_difference": (
            "Prior tools report simplification success (GAMBA self-algebraic check; CoBRA random spot-check; note GAMBA produces 1 unsound output on row 232 caught in §3); "
            "we formally prove `obf == gt (mod 2^64)`."
        ),
    },
    "syntia": {
        "published_numbers": (
            "SSPAM 66.4%, Syntia 73.8%, QSynth 100.0%, MBA-Blast 83.2%, MBA-Solver 90.8%, "
            "MBA-Flatten 100.0%, SiMBA 63.4%, GAMBA 100.0% (500/500), CoBRA 100.0% (500/500)."
        ),
        "citations": "Blazytko et al., USENIX Security 2017; GAMBA arXiv:2305.06763v2 Table 5; CoBRA DATASETS.md (2026).",
        "metric_difference": "Prior tools measure synthesis/simplification rate; we formally prove `obf == gt (mod 2^64)`.",
    },
    "obfuscatorx": {
        "published_numbers": "CoBRA 100.0% (7/7 simplified, spot-check verified).",
        "citations": "Trail of Bits CoBRA DATASETS.md (2026).",
        "metric_difference": "CoBRA spot-checks simplified output on random 64-bit inputs (1/7 proven under 10s 7-verifier Gate M); we prove `obf == gt (mod 2^64)`.",
    },
    "cobra_oses_all_with_tgt": {
        "published_numbers": (
            "CoBRA DATASETS.md reports 396/465 (85.2%) simplified across all parsed `oses` rows (`oses_fast` 390/458, `oses_slow` 6/7; "
            "disabled in CI due to OOM/runtime). Separate rate on the 140 rows with ground-truth `tgt`: 无."
        ),
        "citations": "Favaro & Blazytko (OSES, 2022); Trail of Bits CoBRA DATASETS.md (2026).",
        "metric_difference": (
            "326 of 466 parsed `oses_all` rows lack ground truth (`-` placeholder); here we evaluate formal equivalence `obf == tgt (mod 2^64)` "
            "on all 140 rows that supply a ground-truth target."
        ),
    },
}


def _dataset_to_family(ds_id: str) -> str:
    if ds_id == "gamba__loki_tiny":
        return "loki_tiny"
    if ds_id == "gamba__neureduce":
        return "neureduce"
    if ds_id.startswith("cobra__simba_e"):
        return "simba_eseries"
    if ds_id.startswith("msimba__"):
        return "msimba_semilinear"
    if ds_id == "gamba__mba_flatten":
        return "mba_flatten"
    if ds_id.startswith("pldi__"):
        return "pldi_mba_solver"
    if ds_id in ("cobra__blast_dataset1", "mba_blast__dataset2_64bit"):
        return "mba_blast"
    if ds_id in (
        "mba_obfuscator__ground.linear.nonpoly",
        "mba_obfuscator__ground.linear.poly",
        "gamba__mba_obf_linear",
        "gamba__mba_obf_nonlinear",
    ):
        return "mba_obfuscator"
    if ds_id.startswith("simplifier__"):
        return "simplifier_poly_perm_bools"
    if ds_id == "samba__results_gamba":
        return "samba_results_gamba"
    if ds_id == "gamba__qsynth_ea":
        return "qsynth_ea"
    if ds_id == "gamba__syntia":
        return "syntia"
    if ds_id == "cobra__obfuscatorx":
        return "obfuscatorx"
    raise ValueError(f"Unmapped dataset_id: {ds_id}")


HARDSET_TO_FAMILY: Dict[str, str] = {
    "real_cobra_obfuscatorx": "obfuscatorx",
    "simplifier_bools_with_consts": "simplifier_poly_perm_bools",
    "simplifier_permutation64": "simplifier_poly_perm_bools",
    "cobra_oses_all": "cobra_oses_all_with_tgt",
    "qsynth_ea_full": "qsynth_ea",
    "simplifier_msimba": "msimba_semilinear",
    "simplifier_univariate64": "simplifier_poly_perm_bools",
    "simplifier_multivariate64": "simplifier_poly_perm_bools",
}


# ---------------------------------------------------------------------------
# Single-Threaded Gate-M-Compatible Solver Arms (`j1`, `bitwuzla`, `z3`)
# ---------------------------------------------------------------------------
def _run_bitwuzla_10s(obf: str, tgt: str, w: int, timeout_s: float) -> dict:
    t0 = time.perf_counter()
    timeout_ms = timeout_s * 1000.0
    try:
        d1, d2, names = parse_pair(obf, tgt)
    except ParseError as exc:
        return {"verdict": "UNKNOWN", "reason": f"parse_error:{str(exc)[:60]}", "ms": round((time.perf_counter() - t0) * 1000.0, 3)}
    rem_ms = timeout_ms - (time.perf_counter() - t0) * 1000.0
    if rem_ms <= 5.0:
        return {"verdict": "UNKNOWN", "reason": "timeout_parse", "ms": round((time.perf_counter() - t0) * 1000.0, 3)}
    mask = (1 << w) - 1
    try:
        opts = bitwuzla.Options()
        opts.set(bitwuzla.Option.PRODUCE_MODELS, True)
        opts.set(bitwuzla.Option.TIME_LIMIT_PER, max(1, int(rem_ms)))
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

        slv = bitwuzla.Bitwuzla(tm, opts)
        slv.assert_formula(tm.mk_term(bitwuzla.Kind.DISTINCT, [build(d1), build(d2)]))
        r = slv.check_sat()
        ms = round((time.perf_counter() - t0) * 1000.0, 3)
        if r == bitwuzla.Result.UNSAT:
            if ms > timeout_ms + 50.0:
                return {"verdict": "UNKNOWN", "reason": "timeout_exceeded", "ms": ms}
            return {"verdict": "PROVED_EQUAL", "reason": None, "ms": ms}
        if r == bitwuzla.Result.SAT:
            cex = {nm: int(slv.get_value(v).value(10)) & mask for nm, v in zip(names, bvars)}
            env = [cex[nm] for nm in names]
            if eval_dag_scalar(d1, env, w) != eval_dag_scalar(d2, env, w):
                return {"verdict": "REFUTED", "reason": None, "ms": ms}
            return {"verdict": "UNKNOWN", "reason": "unverified_sat_model", "ms": ms}
        return {"verdict": "UNKNOWN", "reason": "timeout" if ms >= timeout_ms * 0.9 else "solver_unknown", "ms": ms}
    except Exception as exc:
        return {"verdict": "UNKNOWN", "reason": f"error:{type(exc).__name__}:{str(exc)[:60]}", "ms": round((time.perf_counter() - t0) * 1000.0, 3)}


def _run_z3_10s(obf: str, tgt: str, w: int, timeout_s: float) -> dict:
    t0 = time.perf_counter()
    timeout_ms = timeout_s * 1000.0
    try:
        d1, d2, names = parse_pair(obf, tgt)
    except ParseError as exc:
        return {"verdict": "UNKNOWN", "reason": f"parse_error:{str(exc)[:60]}", "ms": round((time.perf_counter() - t0) * 1000.0, 3)}
    rem_ms = timeout_ms - (time.perf_counter() - t0) * 1000.0
    if rem_ms <= 5.0:
        return {"verdict": "UNKNOWN", "reason": "timeout_parse", "ms": round((time.perf_counter() - t0) * 1000.0, 3)}
    mask = (1 << w) - 1
    ctx = z3.Context()
    timer = threading.Timer(max(0.01, rem_ms / 1000.0), ctx.interrupt)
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

        s = z3.Solver(ctx=ctx)
        s.set("threads", 1)
        s.set("timeout", max(1, int(rem_ms)))
        s.add(build(d1) != build(d2))
        r = s.check()
        ms = round((time.perf_counter() - t0) * 1000.0, 3)
        if r == z3.unsat:
            if ms > timeout_ms + 50.0:
                return {"verdict": "UNKNOWN", "reason": "timeout_exceeded", "ms": ms}
            return {"verdict": "PROVED_EQUAL", "reason": None, "ms": ms}
        if r == z3.sat:
            m = s.model()
            cex = {nm: m.eval(v, model_completion=True).as_long() & mask for nm, v in zip(names, zvars)}
            env = [cex[nm] for nm in names]
            if eval_dag_scalar(d1, env, w) != eval_dag_scalar(d2, env, w):
                return {"verdict": "REFUTED", "reason": None, "ms": ms}
            return {"verdict": "UNKNOWN", "reason": "unverified_sat_model", "ms": ms}
        ru = s.reason_unknown().lower()
        reason = "timeout" if (ms >= timeout_ms * 0.9 or "canceled" in ru or "interrupted" in ru) else "solver_unknown"
        return {"verdict": "UNKNOWN", "reason": reason, "ms": ms}
    except Exception as exc:
        return {"verdict": "UNKNOWN", "reason": f"error:{type(exc).__name__}:{str(exc)[:60]}", "ms": round((time.perf_counter() - t0) * 1000.0, 3)}
    finally:
        timer.cancel()


def _run_j1_10s(obf: str, tgt: str, w: int, timeout_s: float, qid: str) -> dict:
    jr = prove_joint_pair(obf, tgt, w=w, timeout_s=timeout_s, qid=qid, emit_cert=True)
    cert_ok = False
    cert_err = None
    if jr.verdict == "PROVED_EQUAL" and jr.cert_obj is not None and jr.cert_type in CERTIFIED_TYPES:
        vr = verify_certificate(obf, tgt, w, jr.cert_obj)
        cert_ok = bool(vr.ok)
        cert_err = vr.error
    return {
        "verdict": jr.verdict,
        "stage": jr.stage,
        "cert_type": jr.cert_type,
        "certified_ok": cert_ok,
        "cert_err": cert_err,
        "reason": jr.reason,
        "ms": round(jr.elapsed_ms, 3),
    }


def _eval_arm(arm: str, obf: str, tgt: str, w: int, timeout_s: float, qid: str) -> dict:
    if arm == "j1":
        return _run_j1_10s(obf, tgt, w, timeout_s, qid)
    if arm == "bitwuzla":
        return _run_bitwuzla_10s(obf, tgt, w, timeout_s)
    if arm == "z3":
        return _run_z3_10s(obf, tgt, w, timeout_s)
    raise ValueError(f"Unknown arm: {arm}")


# ---------------------------------------------------------------------------
# Process-Group Hard-Kill Worker Pool (`j2-harness-v2` architecture)
# ---------------------------------------------------------------------------
def _run_worker_loop(slot_id: int, ipc_dir: Path) -> int:
    resource.setrlimit(resource.RLIMIT_AS, (WORKER_RLIMIT_AS_BYTES, WORKER_RLIMIT_AS_BYTES))
    emergency_reserve: Optional[bytearray] = bytearray(8 * 1024 * 1024)
    from src.a4x_wrapper import _load_snapshot

    _load_snapshot()
    req_file = ipc_dir / f"slot_{slot_id}.req.json"
    done_cnt = 0
    _write_stdout_line({"ready": True, "pid": os.getpid(), "slot": slot_id})

    while True:
        raw_ln = sys.stdin.buffer.readline()
        if not raw_ln:
            break
        ctrl = json.loads(raw_ln.decode("utf-8"))
        req_id = int(ctrl["id"])
        try:
            req = json.loads(req_file.read_text(encoding="utf-8"))
            res = _eval_arm(
                str(req["arm"]),
                str(req["obf"]),
                str(req["tgt"]),
                int(req["w"]),
                float(req["timeout_s"]),
                str(req["qid"]),
            )
            done_cnt += 1
            recycle = (done_cnt >= WORKER_RECYCLE_MAX_TASKS) or (_current_rss_bytes() > WORKER_RECYCLE_MAX_RSS_BYTES)
            _write_stdout_line({"id": req_id, "phase": "DONE", "recycle": recycle, "res": res})
            if recycle:
                break
        except MemoryError:
            emergency_reserve = None
            _write_stdout_line({"id": req_id, "phase": "OOM"})
            os._exit(0)
    return 0


class HardsetWorkerSlot:
    def __init__(self, slot_id: int, ipc_dir: Path) -> None:
        self.slot_id = slot_id
        self.ipc_dir = ipc_dir
        self.req_file = ipc_dir / f"slot_{slot_id}.req.json"
        self.proc: Optional[subprocess.Popen] = None
        self._rx_buf = bytearray()
        self._seq = 0
        self.hard_kills = 0
        self.oom_kills = 0
        self.recycles = 0
        self._spawn()

    def _spawn(self) -> None:
        self.close()
        env = dict(os.environ)
        for k in ("RAYON_NUM_THREADS", "OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "NUMEXPR_NUM_THREADS"):
            env[k] = "1"
        env["PYTHONUNBUFFERED"] = "1"
        p = subprocess.Popen(
            [sys.executable, str(Path(__file__).resolve()), "--worker-slot", str(self.slot_id), "--ipc-dir", str(self.ipc_dir)],
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.DEVNULL,
            bufsize=0,
            env=env,
            start_new_session=True,
        )
        self.proc = p
        self._rx_buf.clear()
        ln = self._readline(time.perf_counter() + 30.0)
        if not ln:
            self.close()
            raise RuntimeError(f"Slot {self.slot_id} failed startup")
        meta = json.loads(ln.decode("utf-8"))
        if not meta.get("ready"):
            self.close()
            raise RuntimeError(f"Slot {self.slot_id} bad handshake: {meta}")

    def close(self) -> None:
        if self.proc is not None:
            pid = self.proc.pid
            try:
                os.killpg(pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            except Exception:
                try:
                    self.proc.kill()
                except Exception:
                    pass
            try:
                self.proc.wait(timeout=5.0)
            except Exception:
                pass
            self.proc = None
        self._rx_buf.clear()

    def _readline(self, deadline: float) -> Optional[bytes]:
        assert self.proc is not None and self.proc.stdout is not None
        fd = self.proc.stdout.fileno()
        while True:
            nl = self._rx_buf.find(b"\n")
            if nl != -1:
                line = bytes(self._rx_buf[:nl])
                del self._rx_buf[: nl + 1]
                return line
            rem = deadline - time.perf_counter()
            if rem <= 0.0:
                return None
            rlist, _, _ = select.select([fd], [], [], rem)
            if not rlist:
                return None
            chunk = os.read(fd, 65536)
            if not chunk:
                return b""
            self._rx_buf.extend(chunk)

    def run_task(self, qid: str, arm: str, obf: str, tgt: str, w: int, timeout_s: float) -> dict:
        if self.proc is None or self.proc.poll() is not None:
            self._spawn()
        assert self.proc is not None and self.proc.stdin is not None
        self._seq += 1
        req_id = self._seq
        payload = json.dumps({"qid": qid, "arm": arm, "obf": obf, "tgt": tgt, "w": w, "timeout_s": timeout_s}, ensure_ascii=False)
        self.req_file.write_text(payload, encoding="utf-8")
        raw = (json.dumps({"id": req_id}) + "\n").encode("utf-8")
        t0 = time.perf_counter()
        try:
            self.proc.stdin.write(raw)
            self.proc.stdin.flush()
        except (BrokenPipeError, OSError):
            self._spawn()
            self.req_file.write_text(payload, encoding="utf-8")
            assert self.proc is not None and self.proc.stdin is not None
            self.proc.stdin.write(raw)
            self.proc.stdin.flush()

        # Give J1 extra headroom only during post-proof cert verification if needed (`timeout_s + 2.0` vs `timeout_s + 0.25`)
        grace = 2.0 if arm == "j1" else HARDKILL_GRACE_S
        ln = self._readline(t0 + timeout_s + grace)
        wall_ms = round((time.perf_counter() - t0) * 1000.0, 3)
        self.req_file.unlink(missing_ok=True)
        if ln is None:
            self.close()
            self.hard_kills += 1
            return {"verdict": "UNKNOWN", "reason": "parent_hard_killed", "ms": wall_ms, "certified_ok": False}
        if ln == b"":
            self.close()
            self.oom_kills += 1
            return {"verdict": "UNKNOWN", "reason": "child_oom_killed", "ms": wall_ms, "certified_ok": False}
        msg = json.loads(ln.decode("utf-8"))
        if msg.get("phase") == "OOM":
            self.close()
            self.oom_kills += 1
            return {"verdict": "UNKNOWN", "reason": "child_oom_killed", "ms": wall_ms, "certified_ok": False}
        res = dict(msg["res"])
        if msg.get("recycle"):
            self.close()
            self.recycles += 1
        return res


class HardsetWorkerPool:
    def __init__(self, workers: int, label: str) -> None:
        self.workers = workers
        self.ipc_dir = Path(tempfile.mkdtemp(prefix=f"d06_s24_{label}_"))
        self.slots: List[HardsetWorkerSlot] = []
        self._q: "queue.Queue[HardsetWorkerSlot]" = queue.Queue()
        try:
            for i in range(workers):
                sl = HardsetWorkerSlot(i, self.ipc_dir)
                self.slots.append(sl)
                self._q.put(sl)
        except Exception:
            self.close()
            raise

    def __enter__(self) -> "HardsetWorkerPool":
        return self

    def __exit__(self, exc_type, exc, tb) -> None:
        self.close()

    def close(self) -> None:
        for s in self.slots:
            s.close()
        shutil.rmtree(self.ipc_dir, ignore_errors=True)

    def stats(self) -> dict:
        return {
            "workers": self.workers,
            "parent_hard_killed_tasks": sum(s.hard_kills for s in self.slots),
            "child_oom_killed_tasks": sum(s.oom_kills for s in self.slots),
            "proactive_worker_recycles": sum(s.recycles for s in self.slots),
        }

    def _exec(self, task: Tuple[str, str, str, str, int, float]) -> Tuple[str, str, dict]:
        qid, arm, obf, tgt, w, timeout_s = task
        sl = self._q.get()
        try:
            res = sl.run_task(qid, arm, obf, tgt, w, timeout_s)
            return qid, arm, res
        finally:
            self._q.put(sl)

    def imap_tasks(self, tasks: Sequence[Tuple[str, str, str, str, int, float]]) -> Iterator[Tuple[str, str, dict]]:
        window = max(self.workers * 4, 8)
        it = iter(tasks)
        with ThreadPoolExecutor(max_workers=self.workers) as ex:
            pending: Deque[Any] = collections.deque()
            for _ in range(window):
                try:
                    t = next(it)
                except StopIteration:
                    break
                pending.append(ex.submit(self._exec, t))
            while pending:
                fut = pending.popleft()
                res = fut.result()
                try:
                    nt = next(it)
                    pending.append(ex.submit(self._exec, nt))
                except StopIteration:
                    pass
                yield res


# ---------------------------------------------------------------------------
# Part 1: Aggregate All 55 `MANIFEST.json` Datasets (`87,525` `obf == gt` pairs)
# ---------------------------------------------------------------------------
def _aggregate_manifest_55_datasets() -> dict:
    manifest = json.loads((ROOT / "data" / "third_party" / "MANIFEST.json").read_text(encoding="utf-8"))
    ds_order = [d["dataset_id"] for d in manifest["datasets"]]
    ds_expected = {d["dataset_id"]: int(d["data_rows"]) for d in manifest["datasets"]}

    # Frozen S2 sampled SMT results (`2,098` test rows)
    s2_smt_by_ds: Dict[str, Dict[str, int]] = defaultdict(lambda: {"n": 0, "bz": 0, "z3": 0, "cvc5": 0, "vbs": 0})
    with (ROOT / "results" / "s2_test_sampled_competitors.jsonl").open(encoding="utf-8") as f:
        for ln in f:
            r = json.loads(ln)
            d = s2_smt_by_ds[r["dataset_id"]]
            d["n"] += 1
            arms = r["arms"]
            if arms["A0_default"]["verdict"] == "PROVED_EQUAL":
                d["bz"] += 1
            if arms["A1_default"]["verdict"] == "PROVED_EQUAL":
                d["z3"] += 1
            if arms["A2_default"]["verdict"] == "PROVED_EQUAL":
                d["cvc5"] += 1
            if any(
                arms[k]["verdict"] == "PROVED_EQUAL"
                for k in ("A0_default", "A0_no_abstr", "A1_default", "A1_intblast", "A2_default", "A2_intblast")
            ):
                d["vbs"] += 1

    acc: Dict[str, Dict[str, int]] = defaultdict(
        lambda: {
            "n_dev": 0,
            "dev_cert": 0,
            "dev_tot": 0,
            "dev_refuted": 0,
            "n_test": 0,
            "test_cert": 0,
            "test_tot": 0,
            "test_refuted": 0,
            "cert_fail": 0,
        }
    )
    with (ROOT / "results" / "j1" / "j1_dev_repo_17653.jsonl").open(encoding="utf-8") as f:
        for ln in f:
            r = json.loads(ln)
            ds = r["dataset"]
            d = acc[ds]
            d["n_dev"] += 1
            if r["verdict"] == "PROVED_EQUAL":
                d["dev_tot"] += 1
                if r.get("cert_type") in CERTIFIED_TYPES:
                    if r.get("cert_verified") is True:
                        d["dev_cert"] += 1
                    else:
                        d["cert_fail"] += 1
            elif r["verdict"] == "REFUTED":
                d["dev_refuted"] += 1

    with (ROOT / "results" / "j2" / "j2_suite_c.jsonl").open(encoding="utf-8") as f:
        for ln in f:
            r = json.loads(ln)
            ds = r["dataset_id"]
            d = acc[ds]
            d["n_test"] += 1
            if r["j1_total_nosmt"]:
                d["test_tot"] += 1
            if r["j1_certified_nosmt"]:
                d["test_cert"] += 1
            if r["verdict"] == "REFUTED":
                d["test_refuted"] += 1
            if r.get("cert_verified_ok") is False:
                d["cert_fail"] += 1

    per_dataset: List[dict] = []
    fam_acc: Dict[str, Dict[str, int]] = defaultdict(
        lambda: {
            "datasets": 0,
            "n_dev": 0,
            "dev_cert": 0,
            "dev_tot": 0,
            "n_test": 0,
            "test_cert": 0,
            "test_tot": 0,
            "n_total": 0,
            "cert": 0,
            "tot": 0,
            "s2_n": 0,
            "s2_bz": 0,
            "s2_z3": 0,
            "s2_vbs": 0,
        }
    )
    total_n_dev = total_dev_cert = total_dev_tot = 0
    total_n_test = total_test_cert = total_test_tot = 0
    total_n = total_cert = total_tot = total_fail = 0

    for ds_id in ds_order:
        d = acc[ds_id]
        n_tot = d["n_dev"] + d["n_test"]
        ds_cert = d["dev_cert"] + d["test_cert"]
        ds_tot = d["dev_tot"] + d["test_tot"]
        ds_ref = d["dev_refuted"] + d["test_refuted"]
        assert n_tot == ds_expected[ds_id], f"Row count mismatch on {ds_id}: {n_tot} != {ds_expected[ds_id]}"
        assert d["cert_fail"] == 0, f"Certificate failure on {ds_id}!"
        fam = _dataset_to_family(ds_id)
        s2d = s2_smt_by_ds[ds_id]
        per_dataset.append(
            {
                "dataset_id": ds_id,
                "family": fam,
                "n_total": n_tot,
                "n_dev": d["n_dev"],
                "dev_j1_certified_proved": d["dev_cert"],
                "dev_j1_certified_pct": _rate_pct(d["dev_cert"], d["n_dev"]),
                "dev_j1_total_nosmt_proved": d["dev_tot"],
                "dev_j1_total_nosmt_pct": _rate_pct(d["dev_tot"], d["n_dev"]),
                "n_test": d["n_test"],
                "test_j1_certified_proved": d["test_cert"],
                "test_j1_certified_pct": _rate_pct(d["test_cert"], d["n_test"]),
                "test_j1_total_nosmt_proved": d["test_tot"],
                "test_j1_total_nosmt_pct": _rate_pct(d["test_tot"], d["n_test"]),
                "j1_certified_proved": ds_cert,
                "j1_certified_pct": _rate_pct(ds_cert, n_tot),
                "j1_total_nosmt_proved": ds_tot,
                "j1_total_nosmt_pct": _rate_pct(ds_tot, n_tot),
                "j1_refuted": ds_ref,
                "s2_frozen_smt_sample_10s": {
                    "sampled_n": s2d["n"],
                    "bitwuzla_proved": s2d["bz"],
                    "bitwuzla_pct": _rate_pct(s2d["bz"], s2d["n"]),
                    "z3_proved": s2d["z3"],
                    "z3_pct": _rate_pct(s2d["z3"], s2d["n"]),
                    "cvc5_proved": s2d["cvc5"],
                    "cvc5_pct": _rate_pct(s2d["cvc5"], s2d["n"]),
                    "vbs_6smt_proved": s2d["vbs"],
                    "vbs_6smt_pct": _rate_pct(s2d["vbs"], s2d["n"]),
                },
                "published_baseline_ref": fam,
            }
        )
        fa = fam_acc[fam]
        fa["datasets"] += 1
        fa["n_dev"] += d["n_dev"]
        fa["dev_cert"] += d["dev_cert"]
        fa["dev_tot"] += d["dev_tot"]
        fa["n_test"] += d["n_test"]
        fa["test_cert"] += d["test_cert"]
        fa["test_tot"] += d["test_tot"]
        fa["n_total"] += n_tot
        fa["cert"] += ds_cert
        fa["tot"] += ds_tot
        fa["s2_n"] += s2d["n"]
        fa["s2_bz"] += s2d["bz"]
        fa["s2_z3"] += s2d["z3"]
        fa["s2_vbs"] += s2d["vbs"]
        total_n_dev += d["n_dev"]
        total_dev_cert += d["dev_cert"]
        total_dev_tot += d["dev_tot"]
        total_n_test += d["n_test"]
        total_test_cert += d["test_cert"]
        total_test_tot += d["test_tot"]
        total_n += n_tot
        total_cert += ds_cert
        total_tot += ds_tot
        total_fail += d["cert_fail"]

    assert total_n_dev == 17653 and total_n_test == 69872 and total_n == 87525 and total_fail == 0
    by_family: List[dict] = []
    for fam, fa in fam_acc.items():
        by_family.append(
            {
                "family": fam,
                "datasets_count": fa["datasets"],
                "n_dev": fa["n_dev"],
                "dev_j1_certified_proved": fa["dev_cert"],
                "dev_j1_certified_pct": _rate_pct(fa["dev_cert"], fa["n_dev"]),
                "dev_j1_total_nosmt_proved": fa["dev_tot"],
                "dev_j1_total_nosmt_pct": _rate_pct(fa["dev_tot"], fa["n_dev"]),
                "n_test": fa["n_test"],
                "test_j1_certified_proved": fa["test_cert"],
                "test_j1_certified_pct": _rate_pct(fa["test_cert"], fa["n_test"]),
                "test_j1_total_nosmt_proved": fa["test_tot"],
                "test_j1_total_nosmt_pct": _rate_pct(fa["test_tot"], fa["n_test"]),
                "n_total": fa["n_total"],
                "j1_certified_proved": fa["cert"],
                "j1_certified_pct": _rate_pct(fa["cert"], fa["n_total"]),
                "j1_total_nosmt_proved": fa["tot"],
                "j1_total_nosmt_pct": _rate_pct(fa["tot"], fa["n_total"]),
                "s2_frozen_smt_sample_10s": {
                    "sampled_n": fa["s2_n"],
                    "bitwuzla_proved": fa["s2_bz"],
                    "bitwuzla_pct": _rate_pct(fa["s2_bz"], fa["s2_n"]),
                    "z3_proved": fa["s2_z3"],
                    "z3_pct": _rate_pct(fa["s2_z3"], fa["s2_n"]),
                    "vbs_6smt_proved": fa["s2_vbs"],
                    "vbs_6smt_pct": _rate_pct(fa["s2_vbs"], fa["s2_n"]),
                },
                "published": PUBLISHED_FAMILY_BASELINES[fam],
            }
        )

    return {
        "split_disclosure_note": (
            "Per DIRECTIVE_06B §1.6, the 55-dataset `MANIFEST.json` corpus (87,525 rows) is the union of the "
            "development split (`results/j1/j1_dev_repo_17653.jsonl`, 17,653 rows, used during prover development) "
            "and the held-out test split (`results/j2/j2_suite_c.jsonl`, 69,872 rows, which is identical to J2 Suite C). "
            "Both splits are reported separately below."
        ),
        "total_datasets": len(per_dataset),
        "dev_split_17653": {
            "source_file": "results/j1/j1_dev_repo_17653.jsonl",
            "note": "Development split (prover calibrated on dev; not held-out test evidence)",
            "n_rows": total_n_dev,
            "j1_certified_proved": total_dev_cert,
            "j1_certified_pct": _rate_pct(total_dev_cert, total_n_dev),
            "j1_total_nosmt_proved": total_dev_tot,
            "j1_total_nosmt_pct": _rate_pct(total_dev_tot, total_n_dev),
        },
        "test_split_69872_suite_c": {
            "source_file": "results/j2/j2_suite_c.jsonl",
            "note": "Held-out test split (identical to J2 Suite C)",
            "n_rows": total_n_test,
            "j1_certified_proved": total_test_cert,
            "j1_certified_pct": _rate_pct(total_test_cert, total_n_test),
            "j1_total_nosmt_proved": total_test_tot,
            "j1_total_nosmt_pct": _rate_pct(total_test_tot, total_n_test),
        },
        "total_rows": total_n,
        "j1_certified_proved": total_cert,
        "j1_certified_pct": _rate_pct(total_cert, total_n),
        "j1_total_nosmt_proved": total_tot,
        "j1_total_nosmt_pct": _rate_pct(total_tot, total_n),
        "cert_verification_failures": total_fail,
        "by_family": by_family,
        "per_dataset_55": per_dataset,
    }


def main() -> int:
    ap = argparse.ArgumentParser(description="DIRECTIVE_06 §2.4 ground-truth evaluation & 10s SMT on hardsets_v1.")
    ap.add_argument("--worker-slot", type=int, default=None, help=argparse.SUPPRESS)
    ap.add_argument("--ipc-dir", type=Path, default=None, help=argparse.SUPPRESS)
    default_t2 = Path(os.environ.get("MBA_TRACK2_ROOT", str(ROOT.parent / "mba_neurosym_lab")))
    ap.add_argument("--track2-root", type=Path, default=default_t2)
    ap.add_argument("--workers", type=int, default=8)
    ap.add_argument("--timeout-s", type=float, default=10.0)
    ap.add_argument("--out-dir", type=Path, default=ROOT / "results" / "d06")
    ap.add_argument("--recompute-from-jsonl", action="store_true", help="Recompute summary from existing sec2_4_hardsets_gt_rows.jsonl without running solvers.")
    ap.add_argument("--allow-dirty", action="store_true")
    args = ap.parse_args()

    if args.worker_slot is not None:
        assert args.ipc_dir is not None
        return _run_worker_loop(args.worker_slot, args.ipc_dir)

    assert 1 <= args.workers <= 10
    t_all = time.perf_counter()
    prov = _git_provenance(allow_dirty=args.allow_dirty)
    args.out_dir.mkdir(parents=True, exist_ok=True)
    out_json = args.out_dir / "sec2_4_gt_eval_summary.json"

    # Part 1: All 55 third-party datasets in MANIFEST.json (`87,525` rows, split into dev 17,653 + test 69,872)
    manifest_part = _aggregate_manifest_55_datasets()

    # Part 2: All 8 `hardsets_v1` datasets with reference answers (`3,990` total rows, `3,664` with non-null `tgt`)
    t2_inputs = args.track2_root / "results" / "hardsets_v1" / "inputs"
    hs_rows: List[dict] = []
    hs_file_meta: Dict[str, dict] = {}
    for ds_name in HARDSET_GT_DATASETS:
        p = t2_inputs / f"{ds_name}.jsonl"
        raw_bytes = p.read_bytes()
        sha = hashlib.sha256(raw_bytes).hexdigest()
        all_r = [json.loads(ln) for ln in raw_bytes.decode("utf-8").splitlines() if ln.strip()]
        with_tgt = [r for r in all_r if r.get("tgt") not in (None, "", "-")]
        hs_file_meta[ds_name] = {
            "total_rows_in_file": len(all_r),
            "rows_with_tgt": len(with_tgt),
            "rows_without_tgt": len(all_r) - len(with_tgt),
            "input_jsonl_sha256": sha,
        }
        hs_rows.extend(with_tgt)

    assert sum(m["total_rows_in_file"] for m in hs_file_meta.values()) == 3990
    assert len(hs_rows) == 3664

    if args.recompute_from_jsonl:
        prev_doc = json.loads(out_json.read_text(encoding="utf-8")) if out_json.exists() else {}
        per_hs_ds_acc: Dict[str, List[dict]] = defaultdict(list)
        contradictions = 0
        j1_cert_failures = 0
        rows_loaded = 0
        with (args.out_dir / "sec2_4_hardsets_gt_rows.jsonl").open(encoding="utf-8") as fin:
            for ln in fin:
                if not ln.strip():
                    continue
                rec = json.loads(ln)
                rows_loaded += 1
                verdicts = {rec["j1"]["verdict"], rec["bitwuzla_10s"]["verdict"], rec["z3_10s"]["verdict"]}
                if "PROVED_EQUAL" in verdicts and "REFUTED" in verdicts:
                    contradictions += 1
                j1r = rec["j1"]
                if j1r["verdict"] == "PROVED_EQUAL" and j1r.get("cert_type") in CERTIFIED_TYPES and not j1r.get("certified_ok"):
                    j1_cert_failures += 1
                per_hs_ds_acc[rec["dataset"]].append(rec)
        assert rows_loaded == 3664 and contradictions == 0 and j1_cert_failures == 0
        iso_stats = {
            k: v
            for k, v in prev_doc.get("isolation_and_soundness", {}).items()
            if k not in ("solver_contradictions", "j1_honest_cert_failures")
        }
        elapsed_val = prev_doc.get("elapsed_s", 0.0)
        prov["recomputed_from_jsonl"] = True
        if "provenance" in prev_doc:
            prov["original_hardsets_run_git_head"] = prev_doc["provenance"].get(
                "original_hardsets_run_git_head", prev_doc["provenance"].get("git_head")
            )
    else:
        # Build per-(qid, arm) task list (`3,664 * 3 = 10,992` tasks)
        tasks: List[Tuple[str, str, str, str, int, float]] = []
        for r in hs_rows:
            qid = str(r["qid"])
            w = int(r.get("width", 64))
            for arm in ("j1", "bitwuzla", "z3"):
                tasks.append((qid, arm, str(r["obf"]), str(r["tgt"]), w, args.timeout_s))

        res_by_qid: Dict[str, Dict[str, dict]] = defaultdict(dict)
        t0 = time.perf_counter()
        with HardsetWorkerPool(args.workers, "hardset_gt") as pool:
            for idx, (qid, arm, res) in enumerate(pool.imap_tasks(tasks), 1):
                res_by_qid[qid][arm] = res
                if idx % 1000 == 0 or idx == len(tasks):
                    print(
                        f"  [Sec2.4 Hardsets GT] {idx}/{len(tasks)} tasks ({round(time.perf_counter() - t0, 1)}s)",
                        flush=True,
                    )
            iso_stats = pool.stats()

        # Write row-level JSONL (gitignored in `results/d06/*.jsonl`, without raw GPL expressions!)
        contradictions = 0
        j1_cert_failures = 0
        per_hs_ds_acc = defaultdict(list)

        with (args.out_dir / "sec2_4_hardsets_gt_rows.jsonl").open("w", encoding="utf-8") as fout:
            for r in hs_rows:
                qid = str(r["qid"])
                arms = res_by_qid[qid]
                verdicts = {arms[a]["verdict"] for a in ("j1", "bitwuzla", "z3")}
                if "PROVED_EQUAL" in verdicts and "REFUTED" in verdicts:
                    contradictions += 1
                j1r = arms["j1"]
                if j1r["verdict"] == "PROVED_EQUAL" and j1r.get("cert_type") in CERTIFIED_TYPES and not j1r.get("certified_ok"):
                    j1_cert_failures += 1
                rec = {
                    "qid": qid,
                    "dataset": r["dataset"],
                    "row_idx": r["row_idx"],
                    "obf_sha256": hashlib.sha256(str(r["obf"]).encode("utf-8")).hexdigest(),
                    "tgt_sha256": hashlib.sha256(str(r["tgt"]).encode("utf-8")).hexdigest(),
                    "track4_bucket_obf": r.get("track4_bucket_obf"),
                    "j1": j1r,
                    "bitwuzla_10s": arms["bitwuzla"],
                    "z3_10s": arms["z3"],
                }
                fout.write(json.dumps(rec, separators=(",", ":")) + "\n")
                per_hs_ds_acc[r["dataset"]].append(rec)
        elapsed_val = round(time.perf_counter() - t_all, 2)

    assert contradictions == 0, f"CRITICAL: {contradictions} solver contradictions in §2.4!"
    assert j1_cert_failures == 0, f"CRITICAL: {j1_cert_failures} honest cert failures in §2.4!"

    def _summarize_hs_rows(rows_slice: Sequence[dict]) -> dict:
        n = len(rows_slice)
        j1_cert = sum(1 for x in rows_slice if x["j1"]["verdict"] == "PROVED_EQUAL" and x["j1"]["certified_ok"])
        j1_tot = sum(1 for x in rows_slice if x["j1"]["verdict"] == "PROVED_EQUAL")
        bz_p = sum(1 for x in rows_slice if x["bitwuzla_10s"]["verdict"] == "PROVED_EQUAL")
        z3_p = sum(1 for x in rows_slice if x["z3_10s"]["verdict"] == "PROVED_EQUAL")
        vbs_2 = sum(
            1
            for x in rows_slice
            if x["bitwuzla_10s"]["verdict"] == "PROVED_EQUAL" or x["z3_10s"]["verdict"] == "PROVED_EQUAL"
        )
        return {
            "n_with_tgt": n,
            "j1_certified_proved": j1_cert,
            "j1_certified_pct": _rate_pct(j1_cert, n),
            "j1_total_nosmt_proved": j1_tot,
            "j1_total_nosmt_pct": _rate_pct(j1_tot, n),
            "bitwuzla_10s_proved": bz_p,
            "bitwuzla_10s_pct": _rate_pct(bz_p, n),
            "z3_10s_proved": z3_p,
            "z3_10s_pct": _rate_pct(z3_p, n),
            "vbs_2smt_10s_proved": vbs_2,
            "vbs_2smt_10s_pct": _rate_pct(vbs_2, n),
            "refuted_counts": {
                "j1": sum(1 for x in rows_slice if x["j1"]["verdict"] == "REFUTED"),
                "bitwuzla_10s": sum(1 for x in rows_slice if x["bitwuzla_10s"]["verdict"] == "REFUTED"),
                "z3_10s": sum(1 for x in rows_slice if x["z3_10s"]["verdict"] == "REFUTED"),
            },
        }

    hs_per_dataset: List[dict] = []
    all_hs_recs: List[dict] = []
    for ds_name in HARDSET_GT_DATASETS:
        sl = per_hs_ds_acc[ds_name]
        all_hs_recs.extend(sl)
        fam = HARDSET_TO_FAMILY[ds_name]
        hs_per_dataset.append(
            {
                "dataset": ds_name,
                **hs_file_meta[ds_name],
                **_summarize_hs_rows(sl),
                "published": PUBLISHED_FAMILY_BASELINES[fam],
            }
        )

    summary = {
        "section": "DIRECTIVE_06_Section_2_4_Ground_Truth_Evaluation_and_Published_Baselines",
        "provenance": prov,
        "elapsed_s": elapsed_val,
        "smt_configs_evaluated": {
            "bitwuzla_10s": "Bitwuzla 0.11.0 default QF_BV64 (Gate M Suite A strongest SMT), 10.0s single-threaded incl. parse",
            "z3_10s": "Z3 5.4.1.0 default QF_BV64 threads=1 (Gate M Suite B strongest SMT), 10.0s single-threaded incl. parse",
        },
        "hardsets_v1_denominator_note": (
            "Across the 10 `hardsets_v1` datasets (4,667 rows), 2 datasets (`real_samba_tigress_c` 43, "
            "`greysynth_xyntia_b2_combined` 634) provide no ground truth (`tgt = null`), leaving 8 datasets "
            "totaling 3,990 rows (`466 + 500 + 7 + 4 + 1000 + 1000 + 13 + 1000`). Within `cobra_oses_all` (466 rows), "
            "326 rows use upstream `-` placeholder (`tgt = null`) and 140 rows supply a ground-truth `tgt`, giving "
            "3,664 `(obf, tgt)` pairs evaluated live here."
        ),
        "isolation_and_soundness": {
            **iso_stats,
            "solver_contradictions": contradictions,
            "j1_honest_cert_failures": j1_cert_failures,
        },
        "hardsets_v1_with_tgt_3664": {
            "aggregate": _summarize_hs_rows(all_hs_recs),
            "per_dataset_8": hs_per_dataset,
        },
        "manifest_55_datasets_87525": manifest_part,
        "published_family_baselines": PUBLISHED_FAMILY_BASELINES,
    }

    out_json = args.out_dir / "sec2_4_gt_eval_summary.json"
    out_json.write_text(json.dumps(summary, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(f"SEC2.4 GT EVAL COMPLETE in {summary['elapsed_s']}s -> {out_json}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
