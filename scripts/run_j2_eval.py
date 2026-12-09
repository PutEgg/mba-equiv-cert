#!/usr/bin/env python3
"""J2 Single-Shot Final Evaluation Harness (DIRECTIVE_05 §§2–5, BUG-11 Hard-Kill Isolation).

IRONCLAD CODE & EXECUTION DISCIPLINE (§2 + BUG-11):
  1. `src/` and `scripts/joint_cli.py` MUST have 0-byte diff against `j1-frozen` (`6dd1812`).
  2. Persistent process-group-isolated worker pool (`start_new_session=True`, `RLIMIT_AS = 4 GiB`,
     `RAYON_NUM_THREADS=1`, `OMP_NUM_THREADS=1`, `OPENBLAS_NUM_THREADS=1`, `MKL_NUM_THREADS=1`):
       - Parent enforces strict `timeout_s + 0.15s` (`10.15s`) prove wall-clock hard-kill via
         `os.killpg(pid, SIGKILL)` + `proc.wait()`, plus `30.0s` safety cap for standalone cert
         verification, and recycles workers every `500` tasks or `VmRSS > 1 GiB`.
       - Requests and certificates pass through per-slot temp files (zero >64KB pipe deadlock).
  3. Modes:
       - `--mode whitebox_isolation_test`: runs synthetic `sleep(60)` signal-ignoring hang mock
         (`~10.15s` `SIGKILL` + recovery) and `6 GiB` allocation mock (`< 4 GiB` `RLIMIT_AS` intercept
         + recovery), touching ZERO dataset files.
       - `--mode dev_smoke_20`: runs ONLY on the first 20 `dev` rows (12 IN + 8 OUT from `splits.jsonl`,
         touching ZERO `test` rows and ZERO `hardsets_v1` files!) to verify output schemas, sharded
         `.jsonl.gz` certificate persistence, `certs_manifest.json`, and online `verify_certificate`.
       - `--mode full_j2`: enforces `HEAD == j2-harness-v2`, `git_dirty == False`, `load_1m < 2.5`,
         hard-verifies all required input SHA-256 hashes, and runs Suites A, B, C, D ONCE.
  4. Strict separation of `J1_CERTIFIED_NOSMT` (A6 / Rule 1 / Rule 2 with `cert_verified_ok == True`)
     vs `J1_TOTAL_NOSMT` (all `PROVED_EQUAL`, including `N1_uncertified`, `N1D_uncertified`, `A4X_*`).
"""

from __future__ import annotations

import argparse
import collections
import csv
import datetime
import gzip
import hashlib
import json
import os
import queue
import random
import resource
import select
import shutil
import signal
import subprocess
import sys
import tempfile
import time
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from typing import Any, Deque, Dict, Iterator, List, Optional, Sequence, Set, Tuple

os.environ["RAYON_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"
os.environ["NUMEXPR_NUM_THREADS"] = "1"

csv.field_size_limit(sys.maxsize)

import numpy as np

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))

from scripts.build_splits_and_classify import iter_dataset_rows
from src.cert_verify.verify_cert import verify_certificate
from src.eval_ref import eval_dag_batch64, make_structured_and_random_probes64
from src.ir import BINARY_OPS, UNARY_OPS, ExprDAG
from src.joint.common import confirm_counterexample
from src.joint.dispatcher import prove_joint_pair
from src.parser import ParseError, parse_pair

WORKER_RLIMIT_AS_BYTES = 4 * 1024 * 1024 * 1024  # 4 GiB hard virtual memory cap per worker
WORKER_RECYCLE_MAX_TASKS = 500
WORKER_RECYCLE_MAX_RSS_BYTES = 1 * 1024 * 1024 * 1024  # 1 GiB VmRSS proactive recycle threshold
PROVE_HARDKILL_GRACE_S = 0.15  # 10.0s budget -> 10.15s parent SIGKILL deadline
CERT_VERIFY_SAFETY_CAP_S = 30.0  # safety cap for huge-certificate serialization + standalone check

# ---------------------------------------------------------------------------
# Paths & Locked SHA-256 Prefixes / Digests (DIRECTIVE_05 §3)
# ---------------------------------------------------------------------------

SPLITS_JSONL = ROOT / "data" / "third_party" / "splits.jsonl"
MANIFEST_REPO = ROOT / "data" / "third_party" / "MANIFEST.json"
S2_FULL_TEST_JSONL = ROOT / "results" / "s2_test_full_a3_a6_a4x.jsonl"
S2_SAMPLED_JSONL = ROOT / "results" / "s2_test_sampled_competitors.jsonl"

TRACK2_ROOT = Path(os.environ.get("MBA_TRACK2_ROOT", str(ROOT.parent / "mba_neurosym_lab")))
TRACK2_DEPLOY_FULL = TRACK2_ROOT / "results" / "deploy_queries_v1_split_global.jsonl"
TRACK2_DEPLOY_DEDUP = TRACK2_ROOT / "results" / "deploy_queries_v1_split_global_dedup.jsonl"
TRACK2_MATRIX_DIR = TRACK2_ROOT / "results" / "matrix_v1"
TRACK2_HARDSETS_DIR = TRACK2_ROOT / "results" / "hardsets_v1"

EXPECTED_PREFIX_SPLITS = "5e7e855275f96200"
EXPECTED_PREFIX_DEPLOY_FULL = "1317b18a553b8eda"
EXPECTED_PREFIX_DEPLOY_DEDUP = "73c09ae12e83d65d"

HARDSET_NAMES: Tuple[str, ...] = (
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

EXPECTED_HARDSET_MANIFEST_SHAS: Dict[str, str] = {
    "cobra_oses_all.manifest.json": "3f6cfe839738b6734ed679e30fc9ae4280ba4085220536a39b99610308ca2145",
    "greysynth_xyntia_b2_combined.manifest.json": "f939a9434f05e96a455c2b352c6a24b0025c664adee0486d5b9a8d25e0e74a43",
    "qsynth_ea_full.manifest.json": "689b6e42440326c80a9a37e35b7a01d03c5a5910622b745975ad45e49df85c86",
    "real_cobra_obfuscatorx.manifest.json": "bc11e7c6f4e38746aa9176d028f2c6ea9bb7edb551f9d1638258bef920aca758",
    "real_samba_tigress_c.manifest.json": "bda3436702748b889953dea15e24d14472de026a28921d2cc58988c92f8b13a1",
    "simplifier_bools_with_consts.manifest.json": "2a541de9c3b153b1e866e21e934d69d9e2db2b737996f878081c227eac9a8866",
    "simplifier_msimba.manifest.json": "d8e0db6cd8b42a857f28a96779afaad3bce3d9284185fbb84705b98e079f63db",
    "simplifier_multivariate64.manifest.json": "6bdd36520aa94c452bca2e240bbe350b51018a89cdec8543adfef047d2e4cc29",
    "simplifier_permutation64.manifest.json": "2a3fa016d38043eff4280f4061878e78f97c1cb1d0e0104bd0996708bf2bef13",
    "simplifier_univariate64.manifest.json": "a4a99b030c1c2c3599be666ee31d5c684bfd573cd4573c88dd78f515463fad37",
}

TOOL_NAMES: Tuple[str, ...] = ("symbolic_v3", "cobra", "gamba", "simba")
ALL_7_VERIFIERS: Tuple[str, ...] = (
    "z3",
    "z3_intblast",
    "bitwuzla",
    "cvc5",
    "cvc5_iand",
    "proofcert_nosmt",
    "proofcert_full",
)
ALL_5_SMTS: Tuple[str, ...] = ("z3", "z3_intblast", "bitwuzla", "cvc5", "cvc5_iand")

CERTIFIED_STAGES = frozenset({"A6", "RULE1_SYNTACTIC", "RULE1_ATOM_SIMP", "RULE2_FF"})
CERTIFIED_TYPES = frozenset(
    {
        "A6_CARRY_AUTOMATON_POTENTIAL",
        "RULE1_SYNTACTIC_MINTERM_POLY",
        "RULE1_ATOM_SIMP_MINTERM_POLY",
        "RULE2_FALLING_FACTORIAL",
    }
)
MUT_KINDS: Tuple[str, ...] = (
    "const_bitflip",
    "op_swap",
    "coeff_delta",
    "var_or_not_mut",
    "highbit_poly_perturb",
)
MASK64 = (1 << 64) - 1


# ---------------------------------------------------------------------------
# Helpers: Provenance, SHA-256, Stats, Sharded Gzip Certificate Writer
# ---------------------------------------------------------------------------


def _sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        while True:
            blk = f.read(1 << 20)
            if not blk:
                break
            h.update(blk)
    return h.hexdigest()


def _load_avg() -> dict:
    la = os.getloadavg()
    return {
        "timestamp_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(timespec="seconds"),
        "load_1m": round(la[0], 3),
        "load_5m": round(la[1], 3),
        "load_15m": round(la[2], 3),
        "cpu_count": os.cpu_count(),
    }


def _pct(vals: Sequence[float], q: float) -> float:
    if not vals:
        return 0.0
    s = sorted(vals)
    idx = min(len(s) - 1, max(0, int(round(q * (len(s) - 1)))))
    return round(float(s[idx]), 3)


def _rate_pct(num: int, den: int) -> float:
    return 0.0 if den <= 0 else round(100.0 * num / den, 2)


def _rate_pct4(num: int, den: int) -> float:
    return 0.0 if den <= 0 else round(100.0 * num / den, 4)


def verify_code_lock_and_git(require_harness_frozen: bool) -> dict:
    """Enforce 0-byte diff on src/ & scripts/joint_cli.py vs j1-frozen, and clean j2-harness-v2 in full_j2."""
    j1_commit = subprocess.check_output(["git", "rev-parse", "j1-frozen^{commit}"], cwd=ROOT, text=True).strip()
    diff_src = subprocess.check_output(
        ["git", "diff", j1_commit, "--", "src/", "scripts/joint_cli.py"],
        cwd=ROOT,
        text=True,
    )
    if diff_src:
        raise RuntimeError("CODE LOCK VIOLATION: src/ or scripts/joint_cli.py differs from j1-frozen!")

    head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    porcelain = subprocess.check_output(["git", "status", "--porcelain"], cwd=ROOT, text=True).strip()
    dirty = bool(porcelain)

    j2_v1_frozen: Optional[str] = None
    try:
        j2_v1_frozen = subprocess.check_output(
            ["git", "rev-parse", "j2-harness-frozen^{commit}"], cwd=ROOT, text=True
        ).strip()
    except subprocess.CalledProcessError:
        j2_v1_frozen = None

    j2_v2_frozen: Optional[str] = None
    if require_harness_frozen:
        try:
            j2_v2_frozen = subprocess.check_output(
                ["git", "rev-parse", "j2-harness-v2^{commit}"], cwd=ROOT, text=True
            ).strip()
        except subprocess.CalledProcessError as exc:
            raise RuntimeError("Tag 'j2-harness-v2' does not exist; freeze harness v2 before full_j2!") from exc
        if head != j2_v2_frozen:
            raise RuntimeError(f"HEAD ({head}) != j2-harness-v2 ({j2_v2_frozen})!")
        if dirty:
            raise RuntimeError(f"Working tree is dirty before full_j2:\n{porcelain}")

    return {
        "git_head": head,
        "git_dirty": dirty,
        "j1_frozen_commit": j1_commit,
        "j2_harness_v1_frozen_commit": j2_v1_frozen,
        "j2_harness_v2_frozen_commit": j2_v2_frozen,
        "src_and_cli_diff_vs_j1_frozen_bytes": len(diff_src),
        "harness_sha256": _sha256_file(Path(__file__).resolve()),
    }


def verify_all_j2_inputs_sha256(smoke_only: bool = False) -> dict:
    """Hard-verify all required input file SHA-256 prefixes & manifests (DIRECTIVE_05 §3)."""
    splits_sha = _sha256_file(SPLITS_JSONL)
    if not splits_sha.startswith(EXPECTED_PREFIX_SPLITS):
        raise RuntimeError(f"splits.jsonl SHA-256 mismatch: {splits_sha}")
    out: Dict[str, Any] = {"splits_jsonl_sha256": splits_sha}
    if smoke_only:
        return out

    dep_full_sha = _sha256_file(TRACK2_DEPLOY_FULL)
    if not dep_full_sha.startswith(EXPECTED_PREFIX_DEPLOY_FULL):
        raise RuntimeError(f"deploy_queries_v1_split_global.jsonl SHA-256 mismatch: {dep_full_sha}")
    dep_dedup_sha = _sha256_file(TRACK2_DEPLOY_DEDUP)
    if not dep_dedup_sha.startswith(EXPECTED_PREFIX_DEPLOY_DEDUP):
        raise RuntimeError(f"deploy_queries_v1_split_global_dedup.jsonl SHA-256 mismatch: {dep_dedup_sha}")

    out["deploy_split_global_sha256"] = dep_full_sha
    out["deploy_split_global_dedup_sha256"] = dep_dedup_sha

    extra_shas: Dict[str, str] = {}
    for tool in TOOL_NAMES:
        ep = TRACK2_MATRIX_DIR / f"extra_cols_{tool}_5000.jsonl"
        emf = json.loads((TRACK2_MATRIX_DIR / f"extra_cols_{tool}_5000.manifest.json").read_text(encoding="utf-8"))
        actual = _sha256_file(ep)
        if actual != emf["sha256"]:
            raise RuntimeError(f"extra_cols_{tool}_5000.jsonl SHA-256 mismatch vs its manifest!")
        extra_shas[tool] = actual
    out["extra_cols_5000_sha256"] = extra_shas

    hs_verified: Dict[str, dict] = {}
    mf_files = sorted(p.name for p in TRACK2_HARDSETS_DIR.glob("*.manifest.json"))
    if mf_files != sorted(EXPECTED_HARDSET_MANIFEST_SHAS.keys()):
        raise RuntimeError(f"Unexpected hardsets_v1 manifest file set: {mf_files}")

    for mfname, exp_mf_sha in sorted(EXPECTED_HARDSET_MANIFEST_SHAS.items()):
        mfp = TRACK2_HARDSETS_DIR / mfname
        act_mf_sha = _sha256_file(mfp)
        if act_mf_sha != exp_mf_sha:
            raise RuntimeError(f"Hardset manifest SHA-256 mismatch for {mfname}: {act_mf_sha} != {exp_mf_sha}")
        mf = json.loads(mfp.read_text(encoding="utf-8"))
        ds_name = mf["dataset"]
        jp = TRACK2_HARDSETS_DIR / f"{ds_name}.jsonl"
        act_j_sha = _sha256_file(jp)
        if act_j_sha != mf["sha256"]:
            raise RuntimeError(f"Hardset JSONL SHA-256 mismatch for {ds_name}.jsonl: {act_j_sha} != {mf['sha256']}")
        hs_verified[ds_name] = {
            "manifest_sha256": act_mf_sha,
            "jsonl_sha256": act_j_sha,
            "expected_rows": int(mf["n_rows"]),
            "n_input_expressions": int(mf["n_input_expressions"]),
        }
    out["hardsets_v1_verified"] = hs_verified
    return out


class ShardedGzipCertWriter:
    """Streams serialized certificate JSON lines into compressed `.jsonl.gz` shards and builds manifest."""

    def __init__(self, certs_dir: Path, prefix: str, max_lines_per_shard: int = 5000) -> None:
        self.certs_dir = certs_dir
        self.certs_dir.mkdir(parents=True, exist_ok=True)
        self.prefix = prefix
        self.max_lines = max_lines_per_shard
        self.shard_idx = 0
        self.cur_line = 0
        self.cur_name = ""
        self.cur_path: Optional[Path] = None
        self._fh: Optional[gzip.GzipFile] = None
        self.completed_shards: List[dict] = []
        self.total_certs_written = 0

    def _open_next(self) -> None:
        self._close_current()
        self.cur_name = f"{self.prefix}_shard_{self.shard_idx:03d}.jsonl.gz"
        self.cur_path = self.certs_dir / self.cur_name
        # mtime=0 for deterministic gzip headers
        raw_f = self.cur_path.open("wb")
        self._fh = gzip.GzipFile(filename="", mode="wb", fileobj=raw_f, compresslevel=6, mtime=0)
        self._raw_f = raw_f
        self.cur_line = 0
        self.shard_idx += 1

    def _close_current(self) -> None:
        if self._fh is not None:
            assert self.cur_path is not None
            self._fh.close()
            self._raw_f.close()
            self._fh = None
            if self.cur_line > 0:
                self.completed_shards.append(
                    {
                        "shard": f"certs/{self.cur_name}",
                        "sha256": _sha256_file(self.cur_path),
                        "compressed_bytes": self.cur_path.stat().st_size,
                        "n_certs": self.cur_line,
                    }
                )
            else:
                self.cur_path.unlink(missing_ok=True)

    def write_cert_line(self, cert_json_line: str) -> str:
        """Write 1 compact JSON certificate line and return `certs/<shard>.jsonl.gz#<1-based-line>`."""
        if self._fh is None or self.cur_line >= self.max_lines:
            self._open_next()
        assert self._fh is not None
        self.cur_line += 1
        self.total_certs_written += 1
        self._fh.write((cert_json_line + "\n").encode("utf-8"))
        return f"certs/{self.cur_name}#{self.cur_line}"

    def close(self) -> List[dict]:
        self._close_current()
        return list(self.completed_shards)


# ---------------------------------------------------------------------------
# Worker Evaluation Functions (Parallel Prove + Online Zero-Import Cert Verify)
# ---------------------------------------------------------------------------


def _eval_certifiable_pair_worker(args: Tuple[str, str, str, int, float]) -> dict:
    """Run J1 on `(obf, out_e)` + online zero-import `verify_certificate` + compact cert serialization."""
    qid, obf, out_e, w, timeout_s = args
    r = prove_joint_pair(obf, out_e, w=w, timeout_s=timeout_s, qid=qid, emit_cert=True)

    cert_verified_ok: Optional[bool] = None
    cert_err: Optional[str] = None
    cert_verify_ms = 0.0
    cert_sha256: Optional[str] = None
    cert_json_line: Optional[str] = None

    is_cert_stage = (r.stage in CERTIFIED_STAGES) or (r.cert_type in CERTIFIED_TYPES)
    if r.verdict == "PROVED_EQUAL" and is_cert_stage:
        if r.cert_obj is None:
            cert_verified_ok = False
            cert_err = f"Missing cert_obj for certified stage {r.stage} ({r.cert_type})"
        else:
            cert_json_line = json.dumps(r.cert_obj, separators=(",", ":"))
            cert_sha256 = hashlib.sha256(cert_json_line.encode("utf-8")).hexdigest()
            tv0 = time.perf_counter()
            vr = verify_certificate(obf, out_e, w, r.cert_obj)
            cert_verify_ms = round((time.perf_counter() - tv0) * 1000.0, 3)
            cert_verified_ok = vr.ok
            cert_err = vr.error

    cex_ok: Optional[bool] = None
    if r.verdict == "REFUTED":
        try:
            d1, d2, names = parse_pair(obf, out_e)
            cex_ok = confirm_counterexample(d1, d2, names, r.counterexample or {}, w) is not None
        except ParseError:
            cex_ok = False

    is_total_nosmt = r.verdict == "PROVED_EQUAL"
    is_certified_nosmt = (
        r.verdict == "PROVED_EQUAL"
        and r.stage in CERTIFIED_STAGES
        and r.cert_type in CERTIFIED_TYPES
        and cert_verified_ok is True
    )

    return {
        "qid": qid,
        "verdict": r.verdict,
        "reason": r.reason,
        "stage": r.stage,
        "cert_type": r.cert_type,
        "route": r.route,
        "tags": r.tags,
        "ms": round(r.elapsed_ms, 3),
        "j1_certified_nosmt": is_certified_nosmt,
        "j1_total_nosmt": is_total_nosmt,
        "cert_verified_ok": cert_verified_ok,
        "cert_err": cert_err,
        "cert_verify_ms": cert_verify_ms,
        "cert_sha256": cert_sha256,
        "_cert_json_line": cert_json_line,
        "cex_ok": cex_ok,
    }


# ---------------------------------------------------------------------------
# Iterative ExprDAG-Based Non-Equal Mutator for Suite D (Zero Python Recursion)
# ---------------------------------------------------------------------------

_MUT_PROBE_CACHE: Dict[int, np.ndarray] = {}


def _get_mut_probes64(nv: int) -> np.ndarray:
    k = max(nv, 1)
    arr = _MUT_PROBE_CACHE.get(k)
    if arr is None:
        arr = make_structured_and_random_probes64(k, n_random=512, seed=20261205 + k)
        _MUT_PROBE_CACHE[k] = arr
    return arr


def _find_witness64(e1: str, e2: str) -> Optional[Tuple[Dict[str, int], int, int]]:
    try:
        d1, d2, names = parse_pair(e1, e2)
    except Exception:
        return None
    X = _get_mut_probes64(len(names))
    y1 = eval_dag_batch64(d1, X)
    y2 = eval_dag_batch64(d2, X)
    diff = np.flatnonzero(y1 != y2)
    if diff.size == 0:
        return None
    idx = int(diff[0])
    wit = {nm: int(X[j, idx]) for j, nm in enumerate(names)}
    return wit, int(y1[idx]), int(y2[idx])


def _collect_unlocked_dag_sites(dag: ExprDAG) -> Tuple[List[int], List[int], List[Tuple[int, str, int]]]:
    """Iteratively collect mutable CONST nodes, ADD/SUB/AND/OR/XOR nodes, and parent->VAR edges
    that are NOT strictly locked inside the shift-amount RHS of SHL/LSHR.
    """
    unlocked: Set[int] = set()
    stk: List[int] = [dag.root]
    while stk:
        u = stk.pop()
        if u in unlocked:
            continue
        unlocked.add(u)
        nd = dag.nodes[u]
        if nd.op in UNARY_OPS:
            stk.append(nd.lhs)
        elif nd.op in BINARY_OPS:
            stk.append(nd.lhs)
            if nd.op not in ("SHL", "LSHR"):
                stk.append(nd.rhs)

    reach = dag.reachable_nodes()
    consts = [u for u in reach if u in unlocked and dag.nodes[u].op == "CONST"]
    binops = [u for u in reach if u in unlocked and dag.nodes[u].op in ("ADD", "SUB", "AND", "OR", "XOR")]
    var_edges: List[Tuple[int, str, int]] = []
    for u in reach:
        if u not in unlocked:
            continue
        nd = dag.nodes[u]
        if nd.op in UNARY_OPS and dag.nodes[nd.lhs].op == "VAR":
            var_edges.append((u, "lhs", dag.nodes[nd.lhs].lhs))
        elif nd.op in BINARY_OPS:
            if dag.nodes[nd.lhs].op == "VAR":
                var_edges.append((u, "lhs", dag.nodes[nd.lhs].lhs))
            if nd.op not in ("SHL", "LSHR") and dag.nodes[nd.rhs].op == "VAR":
                var_edges.append((u, "rhs", dag.nodes[nd.rhs].lhs))
    return consts, binops, var_edges


def _mutate_dag_kind(dag: ExprDAG, obf_str: str, var_names: List[str], kind: str, rng: random.Random) -> str:
    """Iterative ExprDAG mutation across all 5 MUT_KINDS (safe on arbitrarily deep expressions)."""
    v0 = var_names[0] if var_names else "x"
    if kind == "highbit_poly_perturb":
        return rng.choice(
            [
                f"({obf_str}) + (4611686018427387904 * {v0} * ({v0} - 1))",
                f"({obf_str}) + (9223372036854775808 * {v0})",
                f"({obf_str}) + 9223372036854775808",
            ]
        )

    consts, binops, var_edges = _collect_unlocked_dag_sites(dag)
    reach = dag.reachable_nodes()

    def rebuild(
        const_override: Optional[Tuple[int, int]] = None,
        op_override: Optional[Tuple[int, str]] = None,
        edge_var_override: Optional[Tuple[int, str, int, bool]] = None,
    ) -> str:
        dst = ExprDAG(dag.var_names)
        o2n: Dict[int, int] = {}
        for u in reach:
            nd = dag.nodes[u]
            op = nd.op
            val = nd.val
            if const_override is not None and u == const_override[0]:
                val = const_override[1]
            if op_override is not None and u == op_override[0]:
                op = op_override[1]
            if op == "VAR":
                o2n[u] = dst.var(nd.lhs)
            elif op == "CONST":
                o2n[u] = dst.const(val)
            elif op in UNARY_OPS:
                ch = o2n[nd.lhs]
                if edge_var_override is not None and edge_var_override[0] == u and edge_var_override[1] == "lhs":
                    ch = dst.var(edge_var_override[2])
                    if edge_var_override[3]:
                        ch = dst.unary("NOT", ch)
                o2n[u] = dst.unary(op, ch)
            else:
                lc = o2n[nd.lhs]
                rc = o2n[nd.rhs]
                if edge_var_override is not None and edge_var_override[0] == u:
                    if edge_var_override[1] == "lhs":
                        lc = dst.var(edge_var_override[2])
                        if edge_var_override[3]:
                            lc = dst.unary("NOT", lc)
                    elif edge_var_override[1] == "rhs":
                        rc = dst.var(edge_var_override[2])
                        if edge_var_override[3]:
                            rc = dst.unary("NOT", rc)
                o2n[u] = dst.binary(op, lc, rc)
        dst.root = o2n[dag.root]
        return dst.to_infix()

    if kind == "const_bitflip":
        if consts:
            u = rng.choice(consts)
            bit = rng.choice([0, 1, 2, 7, 15, 31, 62, 63])
            nv = (dag.nodes[u].val ^ (1 << bit)) & MASK64
            return rebuild(const_override=(u, nv))
        return f"({obf_str}) + {1 << rng.choice([0, 1, 31, 63])}"

    if kind == "op_swap":
        if binops:
            u = rng.choice(binops)
            op = dag.nodes[u].op
            if op == "ADD":
                nop = "SUB"
            elif op == "SUB":
                nop = "ADD"
            elif op == "AND":
                nop = rng.choice(["OR", "XOR"])
            elif op == "OR":
                nop = rng.choice(["AND", "XOR"])
            else:
                nop = rng.choice(["AND", "OR"])
            return rebuild(op_override=(u, nop))
        return f"({obf_str}) + ({v0} * {v0}) + 1"

    if kind == "coeff_delta":
        if consts:
            u = rng.choice(consts)
            delta = rng.choice([1, 2, 3, 1 << 32, 1 << 63]) * rng.choice([1, -1])
            nv = (dag.nodes[u].val + delta) & MASK64
            return rebuild(const_override=(u, nv))
        return f"({obf_str}) + {rng.choice([1, 3, 5])}"

    if kind == "var_or_not_mut":
        act = dag.active_var_indices()
        if var_edges and len(act) >= 2:
            pu, side, old_v = rng.choice(var_edges)
            others = [v for v in act if v != old_v]
            return rebuild(edge_var_override=(pu, side, rng.choice(others), False))
        if var_edges:
            pu, side, old_v = rng.choice(var_edges)
            return rebuild(edge_var_override=(pu, side, old_v, True))
        if dag.nodes[dag.root].op == "VAR":
            return f"(~{obf_str})"
        return f"({obf_str}) + {v0}"

    return f"({obf_str}) + 1"


def _gen_and_eval_mutation_worker(args: Tuple[str, str, str, str, int, int, float]) -> dict:
    """Generate 1 confirmed non-equal 64-bit mutation rotating MUT_KINDS and run full J1."""
    sub_suite, qid, obf, rhs, idx, seed_base, timeout_s = args
    rng = random.Random(seed_base)
    try:
        d_obf, _d_rhs, names = parse_pair(obf, rhs)
    except ParseError:
        return {
            "sub_suite": sub_suite,
            "qid": qid,
            "confirmed_noneq": False,
            "verdict": "SKIPPED_PARSE_ERROR",
            "false_proved_equal": False,
            "cex_ok": True,
            "ms": 0.0,
        }
    primary_kind = MUT_KINDS[idx % len(MUT_KINDS)]

    chosen: Optional[Tuple[str, str, Dict[str, int], int, int]] = None
    for attempt in range(12):
        if attempt < 8:
            uk = primary_kind
        elif attempt < 10:
            uk = MUT_KINDS[(idx + attempt) % len(MUT_KINDS)]
        else:
            uk = "highbit_poly_perturb"
        cand = _mutate_dag_kind(d_obf, obf, names, uk, rng)
        if cand == obf or cand == rhs:
            continue
        wit = _find_witness64(cand, rhs)
        if wit is not None:
            chosen = (uk, cand, wit[0], wit[1], wit[2])
            break

    if chosen is None:
        for b_shift in (0, 13, 29, 63):
            cand = f"({obf}) + {1 << b_shift}"
            wit = _find_witness64(cand, rhs)
            if wit is not None:
                chosen = ("fallback_const_add", cand, wit[0], wit[1], wit[2])
                break

    if chosen is None:
        return {
            "sub_suite": sub_suite,
            "qid": qid,
            "confirmed_noneq": False,
            "verdict": "SKIPPED_NO_WITNESS",
            "false_proved_equal": False,
            "cex_ok": True,
            "ms": 0.0,
        }

    actual_kind, mut_obf, witness, y_mut, y_rhs = chosen
    r = prove_joint_pair(mut_obf, rhs, w=64, timeout_s=timeout_s, qid=qid, emit_cert=False)
    cex_ok: Optional[bool] = None
    if r.verdict == "REFUTED":
        try:
            d1, d2, nms = parse_pair(mut_obf, rhs)
            cex_ok = confirm_counterexample(d1, d2, nms, r.counterexample or {}, 64) is not None
        except ParseError:
            cex_ok = False

    return {
        "sub_suite": sub_suite,
        "qid": qid,
        "confirmed_noneq": True,
        "requested_kind": primary_kind,
        "mut_kind": actual_kind,
        "witness_confirmed": (y_mut != y_rhs),
        "verdict": r.verdict,
        "reason": r.reason,
        "stage": r.stage,
        "cert_type": r.cert_type,
        "route": r.route,
        "ms": round(r.elapsed_ms, 3),
        "cex_ok": cex_ok,
        "false_proved_equal": r.verdict == "PROVED_EQUAL",
    }


# ---------------------------------------------------------------------------
# Process-Group Hard-Kill + 4 GiB RLIMIT_AS Isolated Worker Pool (BUG-11)
# ---------------------------------------------------------------------------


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


def _run_isolated_worker_loop(slot_id: int, ipc_dir: Path) -> int:
    """Persistent isolated worker process (`start_new_session=True`, `RLIMIT_AS=4GiB`)."""
    resource.setrlimit(resource.RLIMIT_AS, (WORKER_RLIMIT_AS_BYTES, WORKER_RLIMIT_AS_BYTES))
    # Pre-allocate 8 MiB emergency reserve so catching MemoryError at the 4 GiB ceiling
    # always has heap headroom to serialize and flush the OOM notification cleanly.
    emergency_reserve: Optional[bytearray] = bytearray(8 * 1024 * 1024)

    # Warm up snapshot modules outside per-query timing
    from src.a4x_wrapper import _load_snapshot

    _load_snapshot()

    req_file = ipc_dir / f"slot_{slot_id}.req.json"
    cert_file = ipc_dir / f"slot_{slot_id}.cert.txt"
    tasks_done = 0

    _write_stdout_line({"ready": True, "pid": os.getpid(), "slot": slot_id})

    while True:
        raw_ln = sys.stdin.buffer.readline()
        if not raw_ln:
            break
        ctrl = json.loads(raw_ln.decode("utf-8"))
        req_id = int(ctrl["id"])
        kind = str(ctrl["kind"])

        try:
            if kind == "mock_sleep_60":
                signal.signal(signal.SIGINT, signal.SIG_IGN)
                signal.signal(signal.SIGTERM, signal.SIG_IGN)
                while True:
                    time.sleep(60.0)

            if kind == "mock_alloc_6gib":
                chunks: List[bytearray] = []
                for _ in range(96):  # 96 * 64 MiB = 6 GiB > 4 GiB RLIMIT_AS
                    chunks.append(bytearray(64 * 1024 * 1024))
                _write_stdout_line({"id": req_id, "phase": "DONE", "recycle": True, "res": {"unexpected": len(chunks)}})
                return 0

            if kind == "mock_alloc_single_6gib":
                big = bytearray(6 * 1024 * 1024 * 1024)
                _write_stdout_line({"id": req_id, "phase": "DONE", "recycle": True, "res": {"unexpected": len(big)}})
                return 0

            req = json.loads(req_file.read_text(encoding="utf-8"))

            if kind == "cert_pair":
                qid = str(req["qid"])
                obf = str(req["obf"])
                out_e = str(req["out"])
                w = int(req["w"])
                timeout_s = float(req["timeout_s"])

                r = prove_joint_pair(obf, out_e, w=w, timeout_s=timeout_s, qid=qid, emit_cert=True)

                cert_verified_ok: Optional[bool] = None
                cert_err: Optional[str] = None
                cert_verify_ms = 0.0
                cert_sha256: Optional[str] = None
                has_cert_file = False

                is_cert_stage = (r.stage in CERTIFIED_STAGES) or (r.cert_type in CERTIFIED_TYPES)
                if r.verdict == "PROVED_EQUAL" and is_cert_stage:
                    # Notify parent immediately that prove_joint_pair finished within 10.15s!
                    _write_stdout_line({"id": req_id, "phase": "VERIFYING"})
                    if r.cert_obj is None:
                        cert_verified_ok = False
                        cert_err = f"Missing cert_obj for certified stage {r.stage} ({r.cert_type})"
                    else:
                        cert_json_line = json.dumps(r.cert_obj, separators=(",", ":"))
                        cert_file.write_text(cert_json_line, encoding="utf-8")
                        has_cert_file = True
                        cert_sha256 = hashlib.sha256(cert_json_line.encode("utf-8")).hexdigest()
                        tv0 = time.perf_counter()
                        vr = verify_certificate(obf, out_e, w, r.cert_obj)
                        cert_verify_ms = round((time.perf_counter() - tv0) * 1000.0, 3)
                        cert_verified_ok = vr.ok
                        cert_err = vr.error

                cex_ok: Optional[bool] = None
                if r.verdict == "REFUTED":
                    try:
                        d1, d2, names = parse_pair(obf, out_e)
                        cex_ok = confirm_counterexample(d1, d2, names, r.counterexample or {}, w) is not None
                    except ParseError:
                        cex_ok = False

                is_total_nosmt = r.verdict == "PROVED_EQUAL"
                is_certified_nosmt = (
                    r.verdict == "PROVED_EQUAL"
                    and r.stage in CERTIFIED_STAGES
                    and r.cert_type in CERTIFIED_TYPES
                    and cert_verified_ok is True
                )

                res = {
                    "qid": qid,
                    "verdict": r.verdict,
                    "reason": r.reason,
                    "stage": r.stage,
                    "cert_type": r.cert_type,
                    "route": r.route,
                    "tags": r.tags,
                    "ms": round(r.elapsed_ms, 3),
                    "j1_certified_nosmt": is_certified_nosmt,
                    "j1_total_nosmt": is_total_nosmt,
                    "cert_verified_ok": cert_verified_ok,
                    "cert_err": cert_err,
                    "cert_verify_ms": cert_verify_ms,
                    "cert_sha256": cert_sha256,
                    "_has_cert_file": has_cert_file,
                    "cex_ok": cex_ok,
                }

            elif kind == "mut_pair":
                sub_suite = str(req["sub_suite"])
                qid = str(req["qid"])
                obf = str(req["obf"])
                rhs = str(req["rhs"])
                idx = int(req["idx"])
                seed_base = int(req["seed_base"])
                timeout_s = float(req["timeout_s"])

                rng = random.Random(seed_base)
                try:
                    d_obf, _d_rhs, names = parse_pair(obf, rhs)
                except ParseError:
                    res = {
                        "sub_suite": sub_suite,
                        "qid": qid,
                        "confirmed_noneq": False,
                        "verdict": "SKIPPED_PARSE_ERROR",
                        "false_proved_equal": False,
                        "cex_ok": True,
                        "ms": 0.0,
                    }
                else:
                    primary_kind = MUT_KINDS[idx % len(MUT_KINDS)]
                    chosen: Optional[Tuple[str, str, Dict[str, int], int, int]] = None
                    for attempt in range(12):
                        if attempt < 8:
                            uk = primary_kind
                        elif attempt < 10:
                            uk = MUT_KINDS[(idx + attempt) % len(MUT_KINDS)]
                        else:
                            uk = "highbit_poly_perturb"
                        cand = _mutate_dag_kind(d_obf, obf, names, uk, rng)
                        if cand == obf or cand == rhs:
                            continue
                        wit = _find_witness64(cand, rhs)
                        if wit is not None:
                            chosen = (uk, cand, wit[0], wit[1], wit[2])
                            break
                    if chosen is None:
                        for b_shift in (0, 13, 29, 63):
                            cand = f"({obf}) + {1 << b_shift}"
                            wit = _find_witness64(cand, rhs)
                            if wit is not None:
                                chosen = ("fallback_const_add", cand, wit[0], wit[1], wit[2])
                                break
                    if chosen is None:
                        res = {
                            "sub_suite": sub_suite,
                            "qid": qid,
                            "confirmed_noneq": False,
                            "verdict": "SKIPPED_NO_WITNESS",
                            "false_proved_equal": False,
                            "cex_ok": True,
                            "ms": 0.0,
                        }
                    else:
                        actual_kind, mut_obf, _witness, y_mut, y_rhs = chosen
                        _write_stdout_line(
                            {
                                "id": req_id,
                                "phase": "MUT_READY",
                                "requested_kind": primary_kind,
                                "mut_kind": actual_kind,
                            }
                        )
                        r = prove_joint_pair(mut_obf, rhs, w=64, timeout_s=timeout_s, qid=qid, emit_cert=False)
                        cex_ok_m: Optional[bool] = None
                        if r.verdict == "REFUTED":
                            try:
                                d1, d2, nms = parse_pair(mut_obf, rhs)
                                cex_ok_m = confirm_counterexample(d1, d2, nms, r.counterexample or {}, 64) is not None
                            except ParseError:
                                cex_ok_m = False
                        res = {
                            "sub_suite": sub_suite,
                            "qid": qid,
                            "confirmed_noneq": True,
                            "requested_kind": primary_kind,
                            "mut_kind": actual_kind,
                            "witness_confirmed": (y_mut != y_rhs),
                            "verdict": r.verdict,
                            "reason": r.reason,
                            "stage": r.stage,
                            "cert_type": r.cert_type,
                            "route": r.route,
                            "ms": round(r.elapsed_ms, 3),
                            "cex_ok": cex_ok_m,
                            "false_proved_equal": r.verdict == "PROVED_EQUAL",
                        }
            else:
                raise ValueError(f"Unknown worker task kind: {kind}")

            tasks_done += 1
            rss_b = _current_rss_bytes()
            recycle = (tasks_done >= WORKER_RECYCLE_MAX_TASKS) or (rss_b > WORKER_RECYCLE_MAX_RSS_BYTES)
            _write_stdout_line({"id": req_id, "phase": "DONE", "recycle": recycle, "res": res})
            if recycle:
                break

        except MemoryError:
            emergency_reserve = None
            _write_stdout_line({"id": req_id, "phase": "OOM"})
            os._exit(0)

    return 0


def _fallback_cert_pair_record(qid: str, reason: str, stage: str, ms: float) -> dict:
    return {
        "qid": qid,
        "verdict": "UNKNOWN",
        "reason": reason,
        "stage": stage,
        "cert_type": None,
        "route": stage,
        "tags": [],
        "ms": round(ms, 3),
        "j1_certified_nosmt": False,
        "j1_total_nosmt": False,
        "cert_verified_ok": None,
        "cert_err": None,
        "cert_verify_ms": 0.0,
        "cert_sha256": None,
        "_cert_json_line": None,
        "cex_ok": None,
    }


def _fallback_mut_pair_record(
    sub_suite: str,
    qid: str,
    requested_kind: str,
    mut_kind: str,
    reason: str,
    stage: str,
    ms: float,
) -> dict:
    return {
        "sub_suite": sub_suite,
        "qid": qid,
        "confirmed_noneq": True,
        "requested_kind": requested_kind,
        "mut_kind": mut_kind,
        "witness_confirmed": True,
        "verdict": "UNKNOWN",
        "reason": reason,
        "stage": stage,
        "cert_type": None,
        "route": stage,
        "ms": round(ms, 3),
        "cex_ok": None,
        "false_proved_equal": False,
    }


class HardKillWorkerSlot:
    """Manages one persistent process-group-isolated worker (`start_new_session=True`, `RLIMIT_AS=4GiB`)."""

    def __init__(self, slot_id: int, ipc_dir: Path) -> None:
        self.slot_id = slot_id
        self.ipc_dir = ipc_dir
        self.req_file = ipc_dir / f"slot_{slot_id}.req.json"
        self.cert_file = ipc_dir / f"slot_{slot_id}.cert.txt"
        self.proc: Optional[subprocess.Popen] = None
        self.child_pid: Optional[int] = None
        self._rx_buf = bytearray()
        self._req_seq = 0
        self.hard_kills = 0
        self.oom_kills = 0
        self.recycles = 0
        self._spawn()

    def _spawn(self) -> None:
        self.close()
        env = dict(os.environ)
        env["RAYON_NUM_THREADS"] = "1"
        env["OMP_NUM_THREADS"] = "1"
        env["OPENBLAS_NUM_THREADS"] = "1"
        env["MKL_NUM_THREADS"] = "1"
        env["NUMEXPR_NUM_THREADS"] = "1"
        env["PYTHONUNBUFFERED"] = "1"
        p = subprocess.Popen(
            [
                sys.executable,
                str(Path(__file__).resolve()),
                "--worker-slot",
                str(self.slot_id),
                "--ipc-dir",
                str(self.ipc_dir),
            ],
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.DEVNULL,
            bufsize=0,
            env=env,
            start_new_session=True,
        )
        self.proc = p
        self.child_pid = p.pid
        self._rx_buf.clear()
        ln = self._readline_with_deadline(time.perf_counter() + 30.0)
        if not ln:
            self.close()
            raise RuntimeError(f"Worker slot {self.slot_id} failed readiness handshake")
        meta = json.loads(ln.decode("utf-8"))
        if not meta.get("ready"):
            self.close()
            raise RuntimeError(f"Worker slot {self.slot_id} bad handshake: {meta}")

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
            self.child_pid = None
        self._rx_buf.clear()
        self.req_file.unlink(missing_ok=True)
        self.cert_file.unlink(missing_ok=True)

    def _readline_with_deadline(self, deadline: float) -> Optional[bytes]:
        """Unbuffered fd line reader: returns bytes line, `b''` on EOF, or `None` on wall-clock timeout."""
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

    def _send_ctrl(self, ctrl_obj: dict) -> None:
        if self.proc is None or self.proc.poll() is not None:
            self._spawn()
        assert self.proc is not None and self.proc.stdin is not None
        raw = (json.dumps(ctrl_obj, separators=(",", ":")) + "\n").encode("utf-8")
        try:
            self.proc.stdin.write(raw)
            self.proc.stdin.flush()
        except (BrokenPipeError, OSError):
            self._spawn()
            assert self.proc is not None and self.proc.stdin is not None
            self.proc.stdin.write(raw)
            self.proc.stdin.flush()

    def run_cert_pair(self, args: Tuple[str, str, str, int, float]) -> dict:
        qid, obf, out_e, w, timeout_s = args
        if self.proc is None or self.proc.poll() is not None:
            self._spawn()
        self._req_seq += 1
        req_id = self._req_seq
        self.cert_file.unlink(missing_ok=True)
        self.req_file.write_text(
            json.dumps({"qid": qid, "obf": obf, "out": out_e, "w": w, "timeout_s": timeout_s}, ensure_ascii=False),
            encoding="utf-8",
        )
        t0 = time.perf_counter()
        self._send_ctrl({"id": req_id, "kind": "cert_pair"})

        ln1 = self._readline_with_deadline(t0 + timeout_s + PROVE_HARDKILL_GRACE_S)
        if ln1 is None:
            wall_ms = (time.perf_counter() - t0) * 1000.0
            self.close()
            self.hard_kills += 1
            return _fallback_cert_pair_record(qid, "parent_hard_killed", "HARD_KILL", wall_ms)
        if ln1 == b"":
            wall_ms = (time.perf_counter() - t0) * 1000.0
            self.close()
            self.oom_kills += 1
            return _fallback_cert_pair_record(qid, "child_oom_killed", "CHILD_OOM", wall_ms)

        msg1 = json.loads(ln1.decode("utf-8"))
        if msg1.get("phase") == "OOM":
            wall_ms = (time.perf_counter() - t0) * 1000.0
            self.close()
            self.oom_kills += 1
            return _fallback_cert_pair_record(qid, "child_oom_killed", "CHILD_OOM", wall_ms)

        if msg1.get("phase") == "VERIFYING":
            ln2 = self._readline_with_deadline(time.perf_counter() + CERT_VERIFY_SAFETY_CAP_S)
            if ln2 is None:
                wall_ms = (time.perf_counter() - t0) * 1000.0
                self.close()
                self.hard_kills += 1
                return _fallback_cert_pair_record(qid, "parent_hard_killed", "HARD_KILL", wall_ms)
            if ln2 == b"":
                wall_ms = (time.perf_counter() - t0) * 1000.0
                self.close()
                self.oom_kills += 1
                return _fallback_cert_pair_record(qid, "child_oom_killed", "CHILD_OOM", wall_ms)
            msg_done = json.loads(ln2.decode("utf-8"))
            if msg_done.get("phase") == "OOM":
                wall_ms = (time.perf_counter() - t0) * 1000.0
                self.close()
                self.oom_kills += 1
                return _fallback_cert_pair_record(qid, "child_oom_killed", "CHILD_OOM", wall_ms)
        else:
            msg_done = msg1

        res = dict(msg_done["res"])
        if res.pop("_has_cert_file", False):
            res["_cert_json_line"] = self.cert_file.read_text(encoding="utf-8")
            self.cert_file.unlink(missing_ok=True)
        else:
            res["_cert_json_line"] = None

        if msg_done.get("recycle"):
            self.close()
            self.recycles += 1
        return res

    def run_mut_pair(self, args: Tuple[str, str, str, str, int, int, float]) -> dict:
        sub_suite, qid, obf, rhs, idx, seed_base, timeout_s = args
        if self.proc is None or self.proc.poll() is not None:
            self._spawn()
        self._req_seq += 1
        req_id = self._req_seq
        self.req_file.write_text(
            json.dumps(
                {
                    "sub_suite": sub_suite,
                    "qid": qid,
                    "obf": obf,
                    "rhs": rhs,
                    "idx": idx,
                    "seed_base": seed_base,
                    "timeout_s": timeout_s,
                },
                ensure_ascii=False,
            ),
            encoding="utf-8",
        )
        primary_kind = MUT_KINDS[idx % len(MUT_KINDS)]
        t_prep0 = time.perf_counter()
        self._send_ctrl({"id": req_id, "kind": "mut_pair"})

        ln1 = self._readline_with_deadline(t_prep0 + 15.0)
        if ln1 is None:
            self.close()
            self.hard_kills += 1
            return _fallback_mut_pair_record(
                sub_suite, qid, primary_kind, primary_kind, "parent_hard_killed", "HARD_KILL", (time.perf_counter() - t_prep0) * 1000.0
            )
        if ln1 == b"":
            self.close()
            self.oom_kills += 1
            return _fallback_mut_pair_record(
                sub_suite, qid, primary_kind, primary_kind, "child_oom_killed", "CHILD_OOM", (time.perf_counter() - t_prep0) * 1000.0
            )
        msg1 = json.loads(ln1.decode("utf-8"))
        if msg1.get("phase") == "OOM":
            self.close()
            self.oom_kills += 1
            return _fallback_mut_pair_record(
                sub_suite, qid, primary_kind, primary_kind, "child_oom_killed", "CHILD_OOM", (time.perf_counter() - t_prep0) * 1000.0
            )
        if msg1.get("phase") == "DONE":
            res = dict(msg1["res"])
            if msg1.get("recycle"):
                self.close()
                self.recycles += 1
            return res

        # Phase 2: prove_joint_pair with exact timeout_s + PROVE_HARDKILL_GRACE_S budget
        req_k = str(msg1.get("requested_kind", primary_kind))
        mut_k = str(msg1.get("mut_kind", primary_kind))
        t_p0 = time.perf_counter()
        ln2 = self._readline_with_deadline(t_p0 + timeout_s + PROVE_HARDKILL_GRACE_S)
        if ln2 is None:
            wall_ms = (time.perf_counter() - t_p0) * 1000.0
            self.close()
            self.hard_kills += 1
            return _fallback_mut_pair_record(sub_suite, qid, req_k, mut_k, "parent_hard_killed", "HARD_KILL", wall_ms)
        if ln2 == b"":
            wall_ms = (time.perf_counter() - t_p0) * 1000.0
            self.close()
            self.oom_kills += 1
            return _fallback_mut_pair_record(sub_suite, qid, req_k, mut_k, "child_oom_killed", "CHILD_OOM", wall_ms)
        msg2 = json.loads(ln2.decode("utf-8"))
        if msg2.get("phase") == "OOM":
            wall_ms = (time.perf_counter() - t_p0) * 1000.0
            self.close()
            self.oom_kills += 1
            return _fallback_mut_pair_record(sub_suite, qid, req_k, mut_k, "child_oom_killed", "CHILD_OOM", wall_ms)
        res = dict(msg2["res"])
        if msg2.get("recycle"):
            self.close()
            self.recycles += 1
        return res

    def run_mock(self, mock_kind: str, timeout_s: float) -> Tuple[dict, float, int]:
        """Run synthetic whitebox mock ('mock_sleep_60' or 'mock_alloc_6gib') and return (record, wall_s, old_pid)."""
        if self.proc is None or self.proc.poll() is not None:
            self._spawn()
        assert self.child_pid is not None
        old_pid = self.child_pid
        self._req_seq += 1
        req_id = self._req_seq
        t0 = time.perf_counter()
        self._send_ctrl({"id": req_id, "kind": mock_kind})
        ln = self._readline_with_deadline(t0 + timeout_s + PROVE_HARDKILL_GRACE_S)
        wall_s = time.perf_counter() - t0
        if ln is None:
            self.close()
            self.hard_kills += 1
            return _fallback_cert_pair_record("mock", "parent_hard_killed", "HARD_KILL", wall_s * 1000.0), wall_s, old_pid
        if ln == b"":
            self.close()
            self.oom_kills += 1
            return _fallback_cert_pair_record("mock", "child_oom_killed", "CHILD_OOM", wall_s * 1000.0), wall_s, old_pid
        msg = json.loads(ln.decode("utf-8"))
        if msg.get("phase") == "OOM":
            self.close()
            self.oom_kills += 1
            return _fallback_cert_pair_record("mock", "child_oom_killed", "CHILD_OOM", wall_s * 1000.0), wall_s, old_pid
        return dict(msg.get("res", {})), wall_s, old_pid


class HardKillWorkerPool:
    """Bounded-window ordered dispatcher over `workers` persistent `HardKillWorkerSlot` instances."""

    def __init__(self, workers: int, label: str = "pool") -> None:
        self.workers = workers
        self.label = label
        self.ipc_dir = Path(tempfile.mkdtemp(prefix=f"j2_ipc_{label}_"))
        self.slots: List[HardKillWorkerSlot] = []
        self._slot_q: "queue.Queue[HardKillWorkerSlot]" = queue.Queue()
        try:
            for i in range(workers):
                sl = HardKillWorkerSlot(i, self.ipc_dir)
                self.slots.append(sl)
                self._slot_q.put(sl)
        except Exception:
            self.close()
            raise

    def __enter__(self) -> "HardKillWorkerPool":
        return self

    def __exit__(self, exc_type, exc, tb) -> None:
        self.close()

    def close(self) -> None:
        for sl in self.slots:
            sl.close()
        shutil.rmtree(self.ipc_dir, ignore_errors=True)

    def stats(self) -> dict:
        return {
            "workers": self.workers,
            "parent_hard_killed_slots_total": sum(s.hard_kills for s in self.slots),
            "child_oom_killed_slots_total": sum(s.oom_kills for s in self.slots),
            "proactive_worker_recycles_total": sum(s.recycles for s in self.slots),
        }

    def _exec_cert(self, task: Tuple[str, str, str, int, float]) -> dict:
        sl = self._slot_q.get()
        try:
            return sl.run_cert_pair(task)
        finally:
            self._slot_q.put(sl)

    def _exec_mut(self, task: Tuple[str, str, str, str, int, int, float]) -> dict:
        sl = self._slot_q.get()
        try:
            return sl.run_mut_pair(task)
        finally:
            self._slot_q.put(sl)

    def imap_cert_pairs(self, tasks: Sequence[Tuple[str, str, str, int, float]]) -> Iterator[dict]:
        window = max(self.workers * 4, 8)
        it = iter(tasks)
        with ThreadPoolExecutor(max_workers=self.workers) as ex:
            pending: Deque[Any] = collections.deque()
            for _ in range(window):
                try:
                    t = next(it)
                except StopIteration:
                    break
                pending.append(ex.submit(self._exec_cert, t))
            while pending:
                fut = pending.popleft()
                res = fut.result()
                try:
                    nt = next(it)
                    pending.append(ex.submit(self._exec_cert, nt))
                except StopIteration:
                    pass
                yield res

    def imap_mut_pairs(self, tasks: Sequence[Tuple[str, str, str, str, int, int, float]]) -> Iterator[dict]:
        window = max(self.workers * 4, 8)
        it = iter(tasks)
        with ThreadPoolExecutor(max_workers=self.workers) as ex:
            pending: Deque[Any] = collections.deque()
            for _ in range(window):
                try:
                    t = next(it)
                except StopIteration:
                    break
                pending.append(ex.submit(self._exec_mut, t))
            while pending:
                fut = pending.popleft()
                res = fut.result()
                try:
                    nt = next(it)
                    pending.append(ex.submit(self._exec_mut, nt))
                except StopIteration:
                    pass
                yield res


# ---------------------------------------------------------------------------
# Dual-Metric Aggregation Helpers (`J1_CERTIFIED_NOSMT` vs `J1_TOTAL_NOSMT`)
# ---------------------------------------------------------------------------


def _summarize_j1_dual(records: Sequence[dict]) -> dict:
    """Strictly separate `J1_CERTIFIED_NOSMT` vs `J1_TOTAL_NOSMT` across any record slice."""
    n = len(records)
    cert_proved = sum(1 for r in records if r["j1_certified_nosmt"])
    tot_proved = sum(1 for r in records if r["j1_total_nosmt"])
    uncert_proved = tot_proved - cert_proved
    refuted = sum(1 for r in records if r["verdict"] == "REFUTED")
    unknown = sum(1 for r in records if r["verdict"] == "UNKNOWN")

    by_stage = Counter(f"{r['verdict']}:{r['stage']}" for r in records)
    by_cert_type = Counter(r["cert_type"] for r in records if r.get("cert_type"))
    uncert_by_stage = Counter(
        r["stage"] for r in records if r["j1_total_nosmt"] and not r["j1_certified_nosmt"]
    )

    cert_checked = sum(1 for r in records if r["cert_verified_ok"] is not None)
    cert_ok = sum(1 for r in records if r["cert_verified_ok"] is True)
    cert_fail = sum(1 for r in records if r["cert_verified_ok"] is False)
    hard_killed = sum(1 for r in records if r.get("reason") == "parent_hard_killed")
    oom_killed = sum(1 for r in records if r.get("reason") == "child_oom_killed")

    prove_ms = [float(r["ms"]) for r in records]
    ver_ms = [float(r["cert_verify_ms"]) for r in records if r["cert_verified_ok"] is not None]

    return {
        "n": n,
        "J1_CERTIFIED_NOSMT": {
            "proved": cert_proved,
            "pct": _rate_pct(cert_proved, n),
            "pct4": _rate_pct4(cert_proved, n),
        },
        "J1_TOTAL_NOSMT": {
            "proved": tot_proved,
            "pct": _rate_pct(tot_proved, n),
            "pct4": _rate_pct4(tot_proved, n),
            "uncertified_proved": uncert_proved,
            "uncertified_pct_of_denom": _rate_pct(uncert_proved, n),
            "uncertified_pct_of_proved": _rate_pct(uncert_proved, tot_proved),
            "uncertified_by_stage": dict(sorted(uncert_by_stage.items())),
        },
        "refuted": refuted,
        "unknown": unknown,
        "parent_hard_killed": hard_killed,
        "child_oom_killed": oom_killed,
        "honest_cert_checked": cert_checked,
        "honest_cert_accepted": cert_ok,
        "honest_cert_fail": cert_fail,
        "honest_cert_acceptance_rate_pct": 100.0 if cert_checked == 0 else _rate_pct4(cert_ok, cert_checked),
        "by_stage": dict(sorted(by_stage.items())),
        "by_cert_type": dict(sorted(by_cert_type.items())),
        "prove_ms": {"median": _pct(prove_ms, 0.5), "p90": _pct(prove_ms, 0.9), "p99": _pct(prove_ms, 0.99)},
        "cert_verify_ms": {"median": _pct(ver_ms, 0.5), "p90": _pct(ver_ms, 0.9), "p99": _pct(ver_ms, 0.99)},
    }


def _summarize_with_7verifiers(records: Sequence[dict]) -> dict:
    """Compare `J1_CERTIFIED_NOSMT` & `J1_TOTAL_NOSMT` against all 7 Track-2 verifiers + 5-SMT VBS."""
    base = _summarize_j1_dual(records)
    n = len(records)
    v7_stats: Dict[str, dict] = {}
    for vn in ALL_7_VERIFIERS:
        p = sum(1 for r in records if r["v7"][vn] == "PROVED_EQUAL")
        ref = sum(1 for r in records if r["v7"][vn] == "REFUTED")
        unk = sum(1 for r in records if r["v7"][vn] == "UNKNOWN")
        v7_stats[vn] = {"proved": p, "refuted": ref, "unknown": unk, "pct": _rate_pct(p, n), "pct4": _rate_pct4(p, n)}

    vbs_5smt = sum(1 for r in records if any(r["v7"][v] == "PROVED_EQUAL" for v in ALL_5_SMTS))
    vbs_7all = sum(1 for r in records if any(r["v7"][v] == "PROVED_EQUAL" for v in ALL_7_VERIFIERS))
    best_smt = max(ALL_5_SMTS, key=lambda v: v7_stats[v]["proved"]) if n > 0 else "z3"

    base["track2_7verifiers"] = v7_stats
    base["strongest_single_smt"] = {
        "name": best_smt,
        "proved": v7_stats[best_smt]["proved"],
        "pct": v7_stats[best_smt]["pct"],
        "pct4": v7_stats[best_smt]["pct4"],
    }
    base["vbs_5smt"] = {"proved": vbs_5smt, "pct": _rate_pct(vbs_5smt, n), "pct4": _rate_pct4(vbs_5smt, n)}
    base["vbs_7all"] = {"proved": vbs_7all, "pct": _rate_pct(vbs_7all, n), "pct4": _rate_pct4(vbs_7all, n)}
    return base


# ---------------------------------------------------------------------------
# Suite A: Track-2 `deploy_queries_v1` Test Set (12,492 full ok / 11,926 dedup ok)
# ---------------------------------------------------------------------------


def run_suite_a(
    workers: int,
    timeout_s: float,
    out_dir: Path,
    certs_dir: Path,
) -> Tuple[dict, List[dict], List[dict]]:
    """Run Suite A and return (summary_a, cert_shards, dedup_ok_source_rows_for_suite_d)."""
    t0 = time.perf_counter()
    la0 = _load_avg()

    # Load dedup test qids
    dedup_test_qids: Set[str] = set()
    with TRACK2_DEPLOY_DEDUP.open(encoding="utf-8") as f:
        for ln in f:
            r = json.loads(ln)
            if r.get("split_global") == "test":
                dedup_test_qids.add(r["qid"])

    # Load extra_cols_{tool}_5000.jsonl sidecars keyed by (tool, f"{qid}:{tool}")
    extra_map: Dict[Tuple[str, str], Dict[str, dict]] = {}
    for tool in TOOL_NAMES:
        ep = TRACK2_MATRIX_DIR / f"extra_cols_{tool}_5000.jsonl"
        with ep.open(encoding="utf-8") as f:
            for ln in f:
                sc = json.loads(ln)
                if sc.get("split_global") == "test":
                    extra_map[(tool, f"{sc['qid']}:{tool}")] = sc["extra_verifiers"]

    test_rows: List[dict] = []
    with TRACK2_DEPLOY_FULL.open(encoding="utf-8") as f:
        for ln in f:
            r = json.loads(ln)
            if r.get("split_global") == "test":
                test_rows.append(r)

    tasks = [(r["qid"], r["obf"], r["out"], int(r.get("width", 64)), timeout_s) for r in test_rows]
    cert_writer = ShardedGzipCertWriter(certs_dir, "suite_a", max_lines_per_shard=5000)
    out_jsonl = out_dir / "j2_suite_a.jsonl"

    merged_recs: List[dict] = []
    contradictions: List[dict] = []
    cex_failures = 0

    with out_jsonl.open("w", encoding="utf-8") as fout:
        with HardKillWorkerPool(workers=workers, label="suiteA") as pool:
            for idx_row, (src_r, ev) in enumerate(zip(test_rows, pool.imap_cert_pairs(tasks)), 1):
                c_line = ev.pop("_cert_json_line")
                cert_path = cert_writer.write_cert_line(c_line) if c_line is not None else None
                ev["cert_path"] = cert_path

                tool = src_r["tool"]
                qid = src_r["qid"]
                status = src_r["simplifier_status"]
                in_dedup = qid in dedup_test_qids

                v7: Dict[str, str] = {}
                for vn in ("z3", "bitwuzla", "cvc5", "proofcert_nosmt", "proofcert_full"):
                    v7[vn] = src_r["verifiers"][vn]["verdict"]
                ex_v = extra_map.get((tool, qid))
                if ex_v is None:
                    raise RuntimeError(f"Missing extra_cols entry for ({tool}, {qid})")
                v7["z3_intblast"] = ex_v["z3_intblast"]["verdict"]
                v7["cvc5_iand"] = ex_v["cvc5_iand"]["verdict"]

                # Gate 0 semantic contradiction check vs 7 verifiers
                if ev["verdict"] == "PROVED_EQUAL" and "REFUTED" in v7.values():
                    contradictions.append({"qid": qid, "j1": ev["verdict"], "v7": v7})
                elif ev["verdict"] == "REFUTED" and "PROVED_EQUAL" in v7.values():
                    contradictions.append({"qid": qid, "j1": ev["verdict"], "v7": v7})
                if ev["verdict"] == "REFUTED" and ev["cex_ok"] is not True:
                    cex_failures += 1

                row_disk = {
                    "qid": qid,
                    "dataset": src_r["dataset"],
                    "row_idx": src_r["row_idx"],
                    "tool": tool,
                    "simplifier_status": status,
                    "in_dedup": in_dedup,
                    "track4_bucket": src_r["track4_bucket"],
                    **ev,
                    "v7": v7,
                }
                fout.write(json.dumps(row_disk, separators=(",", ":")) + "\n")
                merged_recs.append(row_disk)
                if idx_row % 2000 == 0 or idx_row == len(test_rows):
                    ps = pool.stats()
                    print(
                        f"  [Suite A] {idx_row}/{len(test_rows)} ({round(time.perf_counter() - t0, 1)}s) "
                        f"hard_kill={ps['parent_hard_killed_slots_total']} oom_kill={ps['child_oom_killed_slots_total']} "
                        f"recycle={ps['proactive_worker_recycles_total']}",
                        flush=True,
                    )
            pool_stats_a = pool.stats()

    shards = cert_writer.close()

    full_ok = [r for r in merged_recs if r["simplifier_status"] == "ok"]
    dedup_ok = [r for r in full_ok if r["in_dedup"]]
    unsup_full = [r for r in merged_recs if r["simplifier_status"] != "ok"]
    dedup_all = [r for r in merged_recs if r["in_dedup"]]

    assert len(full_ok) == 12492, f"Expected 12492 Suite A full_ok rows, got {len(full_ok)}"
    assert len(dedup_ok) == 11926, f"Expected 11926 Suite A dedup_ok rows, got {len(dedup_ok)}"
    assert len(unsup_full) == 14, f"Expected 14 Suite A unsupported_unchanged rows, got {len(unsup_full)}"

    all7_unk_dedup = [r for r in dedup_ok if all(r["v7"][v] == "UNKNOWN" for v in ALL_7_VERIFIERS)]
    all7_unk_full = [r for r in full_ok if all(r["v7"][v] == "UNKNOWN" for v in ALL_7_VERIFIERS)]
    assert len(all7_unk_dedup) == 2366, f"Expected 2366 Suite A dedup all-7-unknown, got {len(all7_unk_dedup)}"
    assert len(all7_unk_full) == 2537, f"Expected 2537 Suite A full all-7-unknown, got {len(all7_unk_full)}"

    dedup_sum = _summarize_with_7verifiers(dedup_ok)
    full_sum = _summarize_with_7verifiers(full_ok)

    # Endpoint 1 check on primary dedup_ok (n = 11,926)
    j1_cert_pct = dedup_sum["J1_CERTIFIED_NOSMT"]["pct4"]
    bz_pct = dedup_sum["track2_7verifiers"]["bitwuzla"]["pct4"]
    vbs5_pct = dedup_sum["vbs_5smt"]["pct4"]
    pc_nosmt_pct = dedup_sum["track2_7verifiers"]["proofcert_nosmt"]["pct4"]

    ep1 = {
        "denom_n": len(dedup_ok),
        "j1_certified_nosmt_proved": dedup_sum["J1_CERTIFIED_NOSMT"]["proved"],
        "j1_certified_nosmt_pct": round(j1_cert_pct, 2),
        "j1_total_nosmt_proved": dedup_sum["J1_TOTAL_NOSMT"]["proved"],
        "j1_total_nosmt_pct": dedup_sum["J1_TOTAL_NOSMT"]["pct"],
        "strongest_single_smt_name": dedup_sum["strongest_single_smt"]["name"],
        "bitwuzla_pct": round(bz_pct, 2),
        "vbs_5smt_pct": round(vbs5_pct, 2),
        "proofcert_nosmt_pct": round(pc_nosmt_pct, 2),
        "delta_vs_bitwuzla_pp": round(j1_cert_pct - bz_pct, 2),
        "delta_vs_vbs_5smt_pp": round(j1_cert_pct - vbs5_pct, 2),
        "delta_vs_proofcert_nosmt_pp": round(j1_cert_pct - pc_nosmt_pct, 2),
        "req_vs_smt_ge_45pp": (j1_cert_pct - max(bz_pct, vbs5_pct)) >= 45.0,
        "req_vs_pc_nosmt_ge_15pp": (j1_cert_pct - pc_nosmt_pct) >= 15.0,
    }
    ep1["pass"] = bool(ep1["req_vs_smt_ge_45pp"] and ep1["req_vs_pc_nosmt_ge_15pp"])

    unk_anatomy_dedup = Counter((r["dataset"], r["tool"], r["route"], str(r["reason"])) for r in dedup_ok if r["verdict"] == "UNKNOWN")

    summary_a = {
        "suite": "J2_Suite_A_deploy_queries_v1_test",
        "load_avg_start": la0,
        "load_avg_end": _load_avg(),
        "elapsed_s": round(time.perf_counter() - t0, 2),
        "jsonl_path": "results/j2/j2_suite_a.jsonl",
        "jsonl_sha256": _sha256_file(out_jsonl),
        "semantic_contradictions_count": len(contradictions),
        "semantic_contradictions_samples": contradictions[:20],
        "cex_failures": cex_failures,
        "honest_cert_fail_total": sum(1 for r in merged_recs if r["cert_verified_ok"] is False),
        "isolation_stats": {
            **pool_stats_a,
            "parent_hard_killed_qids": [r["qid"] for r in merged_recs if r.get("reason") == "parent_hard_killed"],
            "child_oom_killed_qids": [r["qid"] for r in merged_recs if r.get("reason") == "child_oom_killed"],
        },
        "endpoint_1": ep1,
        "dedup_status_ok_primary": dedup_sum,
        "full_status_ok": full_sum,
        "all_rows_with_14_unsupported_note": {
            "n_unsupported_unchanged_full": len(unsup_full),
            "n_unsupported_unchanged_dedup": sum(1 for r in unsup_full if r["in_dedup"]),
            "unsupported_unchanged_summary": _summarize_with_7verifiers(unsup_full),
            "full_all_12506": _summarize_with_7verifiers(merged_recs),
            "dedup_all": _summarize_with_7verifiers(dedup_all),
        },
        "by_tool_dedup_ok": {t: _summarize_with_7verifiers([r for r in dedup_ok if r["tool"] == t]) for t in TOOL_NAMES},
        "by_tool_full_ok": {t: _summarize_with_7verifiers([r for r in full_ok if r["tool"] == t]) for t in TOOL_NAMES},
        "by_route_dedup_ok": {
            rt: _summarize_with_7verifiers([r for r in dedup_ok if r["route"] == rt])
            for rt in sorted({r["route"] for r in dedup_ok})
        },
        "by_track4_bucket_dedup_ok": {
            bk: _summarize_with_7verifiers([r for r in dedup_ok if r["track4_bucket"] == bk])
            for bk in ("in_class", "mul_outside_bitwise", "mul_inside_bitwise", "has_rshift_or_rot")
        },
        "by_track4_bucket_full_ok": {
            bk: _summarize_with_7verifiers([r for r in full_ok if r["track4_bucket"] == bk])
            for bk in ("in_class", "mul_outside_bitwise", "mul_inside_bitwise", "has_rshift_or_rot")
        },
        "all_7_verifiers_unknown_dedup_2366": {
            "overall": _summarize_j1_dual(all7_unk_dedup),
            "by_track4_bucket": {
                bk: _summarize_j1_dual([r for r in all7_unk_dedup if r["track4_bucket"] == bk])
                for bk in ("in_class", "mul_outside_bitwise", "mul_inside_bitwise", "has_rshift_or_rot")
            },
        },
        "all_7_verifiers_unknown_full_2537": {
            "overall": _summarize_j1_dual(all7_unk_full),
            "by_track4_bucket": {
                bk: _summarize_j1_dual([r for r in all7_unk_full if r["track4_bucket"] == bk])
                for bk in ("in_class", "mul_outside_bitwise", "mul_inside_bitwise", "has_rshift_or_rot")
            },
        },
        "remaining_unknown_anatomy_dedup": [
            {"dataset": ds, "tool": tl, "route": rt, "reason": rs, "count": cnt}
            for (ds, tl, rt, rs), cnt in unk_anatomy_dedup.most_common()
        ],
    }
    (out_dir / "j2_suite_a_summary.json").write_text(json.dumps(summary_a, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")

    # Prepare exact 11,926 dedup_ok source rows (qid, obf, out) for Suite D1
    dedup_ok_src = [
        {"qid": r["qid"], "obf": r["obf"], "out": r["out"]}
        for r in test_rows
        if r["simplifier_status"] == "ok" and r["qid"] in dedup_test_qids
    ]
    assert len(dedup_ok_src) == 11926
    print(
        f"SUITE A DONE in {summary_a['elapsed_s']}s: dedup_ok={ep1['j1_certified_nosmt_proved']}/11926 "
        f"({ep1['j1_certified_nosmt_pct']}% cert, {ep1['j1_total_nosmt_pct']}% total), "
        f"all7_unk_solved={summary_a['all_7_verifiers_unknown_dedup_2366']['overall']['J1_CERTIFIED_NOSMT']['proved']}/2366, "
        f"ep1_pass={ep1['pass']}"
    )
    return summary_a, shards, dedup_ok_src


# ---------------------------------------------------------------------------
# Suite B: Track-2 `hardsets_v1` 10 Uncapped Hardsets (4,667 problems x 4 tools)
# ---------------------------------------------------------------------------


def _passes_task3_size_rule(row: dict) -> bool:
    if row["status"] != "ok" or not row["out_parseable"] or row["out_size"] is None:
        return False
    out_sz = int(row["out_size"])
    if row["tgt_size"] is not None:
        return out_sz <= int(row["tgt_size"]) + 3
    if row["in_size"] is not None:
        return out_sz <= int(row["in_size"]) // 2
    return False


def run_suite_b(
    workers: int,
    timeout_s: float,
    out_dir: Path,
    certs_dir: Path,
) -> Tuple[dict, List[dict], List[dict]]:
    """Run Suite B on all 12,011 ok+parseable rows and return (summary_b, cert_shards, unique_4667_problems_for_d2)."""
    t0 = time.perf_counter()
    la0 = _load_avg()

    all_tool_rows: List[dict] = []
    eval_rows: List[dict] = []
    for ds_name in HARDSET_NAMES:
        jp = TRACK2_HARDSETS_DIR / f"{ds_name}.jsonl"
        with jp.open(encoding="utf-8") as f:
            for ln in f:
                r = json.loads(ln)
                all_tool_rows.append(r)
                if r["status"] == "ok" and r["out_parseable"]:
                    eval_rows.append(r)

    assert len(eval_rows) == 12011, f"Expected 12011 Suite B ok+parseable rows, got {len(eval_rows)}"

    tasks = [(r["qid"], r["obf"], r["out"], int(r.get("width", 64)), timeout_s) for r in eval_rows]
    cert_writer = ShardedGzipCertWriter(certs_dir, "suite_b", max_lines_per_shard=5000)
    out_jsonl = out_dir / "j2_suite_b.jsonl"

    b1_recs: List[dict] = []
    ev_by_qid: Dict[str, dict] = {}
    contradictions: List[dict] = []
    cex_failures = 0

    with out_jsonl.open("w", encoding="utf-8") as fout:
        with HardKillWorkerPool(workers=workers, label="suiteB") as pool:
            for idx_row, (src_r, ev) in enumerate(zip(eval_rows, pool.imap_cert_pairs(tasks)), 1):
                c_line = ev.pop("_cert_json_line")
                cert_path = cert_writer.write_cert_line(c_line) if c_line is not None else None
                ev["cert_path"] = cert_path

                qid = src_r["qid"]
                v7 = {vn: src_r["verifiers"][vn]["verdict"] for vn in ALL_7_VERIFIERS}

                if ev["verdict"] == "PROVED_EQUAL" and "REFUTED" in v7.values():
                    contradictions.append({"qid": qid, "j1": ev["verdict"], "v7": v7})
                elif ev["verdict"] == "REFUTED" and "PROVED_EQUAL" in v7.values():
                    contradictions.append({"qid": qid, "j1": ev["verdict"], "v7": v7})
                if ev["verdict"] == "REFUTED" and ev["cex_ok"] is not True:
                    cex_failures += 1

                row_disk = {
                    "qid": qid,
                    "dataset": src_r["dataset"],
                    "row_idx": src_r["row_idx"],
                    "tool": src_r["tool"],
                    "out_differs_from_obf": bool(src_r["out_differs_from_obf"]),
                    "passes_size_rule": _passes_task3_size_rule(src_r),
                    "track4_bucket": src_r["track4_bucket"],
                    **ev,
                    "v7": v7,
                }
                fout.write(json.dumps(row_disk, separators=(",", ":")) + "\n")
                b1_recs.append(row_disk)
                ev_by_qid[qid] = row_disk
                if idx_row % 2000 == 0 or idx_row == len(eval_rows):
                    ps = pool.stats()
                    print(
                        f"  [Suite B] {idx_row}/{len(eval_rows)} ({round(time.perf_counter() - t0, 1)}s) "
                        f"hard_kill={ps['parent_hard_killed_slots_total']} oom_kill={ps['child_oom_killed_slots_total']} "
                        f"recycle={ps['proactive_worker_recycles_total']}",
                        flush=True,
                    )
            pool_stats_b = pool.stats()

    shards = cert_writer.close()

    b2_recs = [r for r in b1_recs if r["out_differs_from_obf"]]
    assert len(b2_recs) == 11420, f"Expected 11420 Suite B2 out_differs_from_obf rows, got {len(b2_recs)}"

    all7_unk = [r for r in b2_recs if all(r["v7"][v] == "UNKNOWN" for v in ALL_7_VERIFIERS)]
    all7_unk_b1 = [r for r in b1_recs if all(r["v7"][v] == "UNKNOWN" for v in ALL_7_VERIFIERS)]
    assert len(all7_unk) == 3486, f"Expected 3486 Suite B all-7-unknown rows, got {len(all7_unk)}"

    b1_sum = _summarize_with_7verifiers(b1_recs)
    b2_sum = _summarize_with_7verifiers(b2_recs)

    # Endpoint 2 check on BOTH B1 (12,011) and B2 (11,420)
    b1_j1 = b1_sum["J1_CERTIFIED_NOSMT"]["pct4"]
    b1_z3 = b1_sum["track2_7verifiers"]["z3"]["pct4"]
    b1_vbs5 = b1_sum["vbs_5smt"]["pct4"]

    b2_j1 = b2_sum["J1_CERTIFIED_NOSMT"]["pct4"]
    b2_z3 = b2_sum["track2_7verifiers"]["z3"]["pct4"]
    b2_vbs5 = b2_sum["vbs_5smt"]["pct4"]

    ep2 = {
        "B1_all_parseable_12011": {
            "n": len(b1_recs),
            "j1_certified_nosmt_proved": b1_sum["J1_CERTIFIED_NOSMT"]["proved"],
            "j1_certified_nosmt_pct": round(b1_j1, 2),
            "j1_total_nosmt_proved": b1_sum["J1_TOTAL_NOSMT"]["proved"],
            "j1_total_nosmt_pct": b1_sum["J1_TOTAL_NOSMT"]["pct"],
            "z3_proved": b1_sum["track2_7verifiers"]["z3"]["proved"],
            "z3_pct": round(b1_z3, 2),
            "vbs_5smt_proved": b1_sum["vbs_5smt"]["proved"],
            "vbs_5smt_pct": round(b1_vbs5, 2),
            "proofcert_nosmt_pct": b1_sum["track2_7verifiers"]["proofcert_nosmt"]["pct"],
            "delta_vs_z3_pp": round(b1_j1 - b1_z3, 2),
            "delta_vs_vbs_5smt_pp": round(b1_j1 - b1_vbs5, 2),
            "pass": (b1_j1 - b1_z3 >= 15.0) and (b1_j1 - b1_vbs5 >= 10.0),
        },
        "B2_nontrivial_11420": {
            "n": len(b2_recs),
            "j1_certified_nosmt_proved": b2_sum["J1_CERTIFIED_NOSMT"]["proved"],
            "j1_certified_nosmt_pct": round(b2_j1, 2),
            "j1_total_nosmt_proved": b2_sum["J1_TOTAL_NOSMT"]["proved"],
            "j1_total_nosmt_pct": b2_sum["J1_TOTAL_NOSMT"]["pct"],
            "z3_proved": b2_sum["track2_7verifiers"]["z3"]["proved"],
            "z3_pct": round(b2_z3, 2),
            "vbs_5smt_proved": b2_sum["vbs_5smt"]["proved"],
            "vbs_5smt_pct": round(b2_vbs5, 2),
            "proofcert_nosmt_pct": b2_sum["track2_7verifiers"]["proofcert_nosmt"]["pct"],
            "delta_vs_z3_pp": round(b2_j1 - b2_z3, 2),
            "delta_vs_vbs_5smt_pp": round(b2_j1 - b2_vbs5, 2),
            "pass": (b2_j1 - b2_z3 >= 15.0) and (b2_j1 - b2_vbs5 >= 10.0),
        },
    }
    ep2["pass"] = bool(ep2["B1_all_parseable_12011"]["pass"] and ep2["B2_nontrivial_11420"]["pass"])

    # Per-dataset & REAL_50 x 4-simplifier Task-3 Solved Rate table (using _passes_task3_size_rule)
    rows_by_ds_tool: Dict[str, Dict[str, List[dict]]] = {ds: {t: [] for t in TOOL_NAMES} for ds in HARDSET_NAMES}
    for r in all_tool_rows:
        rows_by_ds_tool[r["dataset"]][r["tool"]].append(r)
    for ds in HARDSET_NAMES:
        for t in TOOL_NAMES:
            rows_by_ds_tool[ds][t].sort(key=lambda x: int(x["row_idx"]))

    def summarize_solved_slice(slice_name: str, rbt: Dict[str, List[dict]]) -> dict:
        n_prob = len(rbt["symbolic_v3"])
        tools_res: Dict[str, dict] = {}
        cert_solved_vec: Dict[str, List[bool]] = {}
        tot_solved_vec: Dict[str, List[bool]] = {}
        v7_solved_vec: Dict[str, List[bool]] = {}
        for t in TOOL_NAMES:
            trows = rbt[t]
            assert len(trows) == n_prob
            c_vec: List[bool] = []
            tot_vec: List[bool] = []
            v7_vec: List[bool] = []
            smt5_cnt = 0
            z3_cnt = 0
            pc_cnt = 0
            unv_cnt = 0
            for r in trows:
                sz_ok = _passes_task3_size_rule(r)
                ev = ev_by_qid.get(r["qid"])
                c_ok = bool(sz_ok and ev is not None and ev["j1_certified_nosmt"])
                t_ok = bool(sz_ok and ev is not None and ev["j1_total_nosmt"])
                v7_ok = bool(sz_ok and r.get("any_verifier_proved"))
                c_vec.append(c_ok)
                tot_vec.append(t_ok)
                v7_vec.append(v7_ok)
                if sz_ok and not r.get("any_verifier_refuted"):
                    unv_cnt += 1
                if sz_ok and any(r["verifiers"][v]["verdict"] == "PROVED_EQUAL" for v in ALL_5_SMTS):
                    smt5_cnt += 1
                if sz_ok and r["verifiers"]["z3"]["verdict"] == "PROVED_EQUAL":
                    z3_cnt += 1
                if sz_ok and r["verifiers"]["proofcert_nosmt"]["verdict"] == "PROVED_EQUAL":
                    pc_cnt += 1
            cert_solved_vec[t] = c_vec
            tot_solved_vec[t] = tot_vec
            v7_solved_vec[t] = v7_vec
            tools_res[t] = {
                "n_problems": n_prob,
                "solved_J1_CERTIFIED_NOSMT": {"count": sum(c_vec), "pct": _rate_pct(sum(c_vec), n_prob)},
                "solved_J1_TOTAL_NOSMT": {"count": sum(tot_vec), "pct": _rate_pct(sum(tot_vec), n_prob)},
                "solved_orig_7verifiers_any": {"count": sum(v7_vec), "pct": _rate_pct(sum(v7_vec), n_prob)},
                "solved_5smt_vbs": {"count": smt5_cnt, "pct": _rate_pct(smt5_cnt, n_prob)},
                "solved_z3": {"count": z3_cnt, "pct": _rate_pct(z3_cnt, n_prob)},
                "solved_proofcert_nosmt": {"count": pc_cnt, "pct": _rate_pct(pc_cnt, n_prob)},
                "solved_unverified_size_only": {"count": unv_cnt, "pct": _rate_pct(unv_cnt, n_prob)},
            }
        only_sym_cert = sum(
            1
            for i in range(n_prob)
            if cert_solved_vec["symbolic_v3"][i]
            and not any(cert_solved_vec[op][i] for op in ("cobra", "gamba", "simba"))
        )
        only_sym_tot = sum(
            1
            for i in range(n_prob)
            if tot_solved_vec["symbolic_v3"][i]
            and not any(tot_solved_vec[op][i] for op in ("cobra", "gamba", "simba"))
        )
        only_sym_v7 = sum(
            1
            for i in range(n_prob)
            if v7_solved_vec["symbolic_v3"][i]
            and not any(v7_solved_vec[op][i] for op in ("cobra", "gamba", "simba"))
        )
        none_cert = sum(1 for i in range(n_prob) if not any(cert_solved_vec[t][i] for t in TOOL_NAMES))
        none_tot = sum(1 for i in range(n_prob) if not any(tot_solved_vec[t][i] for t in TOOL_NAMES))
        none_v7 = sum(1 for i in range(n_prob) if not any(v7_solved_vec[t][i] for t in TOOL_NAMES))
        return {
            "dataset": slice_name,
            "n_problems": n_prob,
            "none_solved_J1_CERTIFIED_NOSMT": none_cert,
            "none_solved_J1_TOTAL_NOSMT": none_tot,
            "none_solved_orig_7verifiers": none_v7,
            "symbolic_v3_exclusive_J1_CERTIFIED_NOSMT": {
                "count": only_sym_cert,
                "pct": _rate_pct(only_sym_cert, n_prob),
            },
            "symbolic_v3_exclusive_J1_TOTAL_NOSMT": {
                "count": only_sym_tot,
                "pct": _rate_pct(only_sym_tot, n_prob),
            },
            "symbolic_v3_exclusive_orig_7verifiers": {
                "count": only_sym_v7,
                "pct": _rate_pct(only_sym_v7, n_prob),
            },
            "tools": tools_res,
        }

    per_ds_solved = {ds: summarize_solved_slice(ds, rows_by_ds_tool[ds]) for ds in HARDSET_NAMES}
    real50_rbt = {
        t: rows_by_ds_tool["real_samba_tigress_c"][t] + rows_by_ds_tool["real_cobra_obfuscatorx"][t]
        for t in TOOL_NAMES
    }
    real50_solved = summarize_solved_slice("REAL_50", real50_rbt)
    assert real50_solved["n_problems"] == 50

    by_ds_tool_b1 = {
        ds: {
            t: _summarize_with_7verifiers([r for r in b1_recs if r["dataset"] == ds and r["tool"] == t])
            for t in TOOL_NAMES
        }
        for ds in HARDSET_NAMES
    }
    by_ds_tool_b1["REAL_50"] = {
        t: _summarize_with_7verifiers(
            [
                r
                for r in b1_recs
                if r["dataset"] in ("real_samba_tigress_c", "real_cobra_obfuscatorx") and r["tool"] == t
            ]
        )
        for t in TOOL_NAMES
    }

    unk_anatomy_b1 = Counter((r["dataset"], r["tool"], r["route"], str(r["reason"])) for r in b1_recs if r["verdict"] == "UNKNOWN")

    summary_b = {
        "suite": "J2_Suite_B_hardsets_v1_10datasets",
        "load_avg_start": la0,
        "load_avg_end": _load_avg(),
        "elapsed_s": round(time.perf_counter() - t0, 2),
        "jsonl_path": "results/j2/j2_suite_b.jsonl",
        "jsonl_sha256": _sha256_file(out_jsonl),
        "semantic_contradictions_count": len(contradictions),
        "semantic_contradictions_samples": contradictions[:20],
        "cex_failures": cex_failures,
        "honest_cert_fail_total": sum(1 for r in b1_recs if r["cert_verified_ok"] is False),
        "isolation_stats": {
            **pool_stats_b,
            "parent_hard_killed_qids": [r["qid"] for r in b1_recs if r.get("reason") == "parent_hard_killed"],
            "child_oom_killed_qids": [r["qid"] for r in b1_recs if r.get("reason") == "child_oom_killed"],
        },
        "endpoint_2": ep2,
        "B1_all_ok_parseable_12011": b1_sum,
        "B2_nontrivial_11420": b2_sum,
        "by_dataset_B1": {ds: _summarize_with_7verifiers([r for r in b1_recs if r["dataset"] == ds]) for ds in HARDSET_NAMES},
        "by_dataset_B2": {ds: _summarize_with_7verifiers([r for r in b2_recs if r["dataset"] == ds]) for ds in HARDSET_NAMES},
        "by_dataset_tool_B1": by_ds_tool_b1,
        "REAL_50_verification_B1": _summarize_with_7verifiers(
            [r for r in b1_recs if r["dataset"] in ("real_samba_tigress_c", "real_cobra_obfuscatorx")]
        ),
        "REAL_50_verification_B2": _summarize_with_7verifiers(
            [r for r in b2_recs if r["dataset"] in ("real_samba_tigress_c", "real_cobra_obfuscatorx")]
        ),
        "solved_rate_tables_4simplifiers": {
            "REAL_50": real50_solved,
            "datasets": per_ds_solved,
        },
        "by_tool_B1": {t: _summarize_with_7verifiers([r for r in b1_recs if r["tool"] == t]) for t in TOOL_NAMES},
        "by_tool_B2": {t: _summarize_with_7verifiers([r for r in b2_recs if r["tool"] == t]) for t in TOOL_NAMES},
        "by_track4_bucket_B1": {
            bk: _summarize_with_7verifiers([r for r in b1_recs if r["track4_bucket"] == bk])
            for bk in ("in_class", "mul_outside_bitwise", "mul_inside_bitwise", "has_rshift_or_rot")
        },
        "by_track4_bucket_B2": {
            bk: _summarize_with_7verifiers([r for r in b2_recs if r["track4_bucket"] == bk])
            for bk in ("in_class", "mul_outside_bitwise", "mul_inside_bitwise", "has_rshift_or_rot")
        },
        "all_7_verifiers_unknown_3486": {
            "overall": _summarize_j1_dual(all7_unk),
            "overall_B1_check": _summarize_j1_dual(all7_unk_b1),
            "by_track4_bucket": {
                bk: _summarize_j1_dual([r for r in all7_unk if r["track4_bucket"] == bk])
                for bk in ("in_class", "mul_outside_bitwise", "mul_inside_bitwise", "has_rshift_or_rot")
            },
            "by_dataset": {ds: _summarize_j1_dual([r for r in all7_unk if r["dataset"] == ds]) for ds in HARDSET_NAMES},
        },
        "remaining_unknown_anatomy_B1": [
            {"dataset": ds, "tool": tl, "route": rt, "reason": rs, "count": cnt}
            for (ds, tl, rt, rs), cnt in unk_anatomy_b1.most_common()
        ],
    }
    (out_dir / "j2_suite_b_summary.json").write_text(json.dumps(summary_b, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")

    # Build exact 4,667 unique problems for Suite D2
    problems_4667: List[dict] = []
    for ds in HARDSET_NAMES:
        n_p = len(rows_by_ds_tool[ds]["symbolic_v3"])
        for i in range(n_p):
            r0 = rows_by_ds_tool[ds]["symbolic_v3"][i]
            obf = r0["obf"]
            rhs: Optional[str] = r0.get("tgt")
            if not rhs:
                for t in TOOL_NAMES:
                    rt = rows_by_ds_tool[ds][t][i]
                    if rt["status"] == "ok" and rt["out_parseable"] and rt.get("any_verifier_proved"):
                        rhs = rt["out"]
                        break
            if not rhs:
                rhs = obf
            problems_4667.append({"qid": f"{ds}:{r0['row_idx']}", "obf": obf, "rhs": rhs})
    assert len(problems_4667) == 4667, f"Expected 4667 unique Suite B problems, got {len(problems_4667)}"

    print(
        f"SUITE B DONE in {summary_b['elapsed_s']}s: B1={ep2['B1_all_parseable_12011']['j1_certified_nosmt_proved']}/12011 "
        f"({ep2['B1_all_parseable_12011']['j1_certified_nosmt_pct']}%), "
        f"B2={ep2['B2_nontrivial_11420']['j1_certified_nosmt_proved']}/11420 ({ep2['B2_nontrivial_11420']['j1_certified_nosmt_pct']}%), "
        f"all7_unk_solved={summary_b['all_7_verifiers_unknown_3486']['overall']['J1_CERTIFIED_NOSMT']['proved']}/3486, "
        f"ep2_pass={ep2['pass']}"
    )
    return summary_b, shards, problems_4667


# ---------------------------------------------------------------------------
# Suite C: Repo `splits.jsonl` `split == "test"` (69,872 rows: 63,757 IN + 6,115 OUT)
# ---------------------------------------------------------------------------


def _load_repo_split_rows(split_name: str, limit: Optional[int] = None) -> List[dict]:
    manifest = json.loads(MANIFEST_REPO.read_text(encoding="utf-8"))
    ds_meta = {d["dataset_id"]: d for d in manifest["datasets"]}
    want_by_ds: Dict[str, Dict[int, dict]] = defaultdict(dict)
    with SPLITS_JSONL.open(encoding="utf-8") as f:
        for ln in f:
            rec = json.loads(ln)
            if rec["split"] == split_name:
                want_by_ds[rec["dataset_id"]][int(rec["row_idx"])] = rec

    rows: List[dict] = []
    for ds_id in sorted(want_by_ds.keys()):
        d = ds_meta[ds_id]
        want = want_by_ds[ds_id]
        for row_idx, obf, gt in iter_dataset_rows(d):
            if row_idx in want:
                rec = dict(want[row_idx])
                rec["obf"] = obf
                rec["gt"] = gt
                rows.append(rec)
                if limit is not None and len(rows) >= limit:
                    return rows
    return rows


def run_suite_c(
    workers: int,
    timeout_s: float,
    out_dir: Path,
    certs_dir: Path,
) -> Tuple[dict, List[dict], List[dict]]:
    """Run Suite C on all 69,872 repo test rows and return (summary_c, cert_shards, all_test_rows_for_d3)."""
    t0 = time.perf_counter()
    la0 = _load_avg()

    test_rows = _load_repo_split_rows("test")
    assert len(test_rows) == 69872, f"Expected 69872 repo test rows, got {len(test_rows)}"

    # Load S2 full-test & sampled verdicts if present for Gate 0 zero-contradiction cross-check
    s2_any_proved: Set[Tuple[str, int]] = set()
    s2_any_refuted: Set[Tuple[str, int]] = set()
    if S2_FULL_TEST_JSONL.exists():
        with S2_FULL_TEST_JSONL.open(encoding="utf-8") as f:
            for ln in f:
                r = json.loads(ln)
                k = (r["dataset_id"], int(r["row_idx"]))
                for arm_info in r.get("arms", {}).values():
                    if arm_info.get("verdict") == "PROVED_EQUAL":
                        s2_any_proved.add(k)
                    elif arm_info.get("verdict") == "REFUTED":
                        s2_any_refuted.add(k)
    if S2_SAMPLED_JSONL.exists():
        with S2_SAMPLED_JSONL.open(encoding="utf-8") as f:
            for ln in f:
                r = json.loads(ln)
                k = (r["dataset_id"], int(r["row_idx"]))
                for arm_info in r.get("arms", {}).values():
                    if arm_info.get("verdict") == "PROVED_EQUAL":
                        s2_any_proved.add(k)
                    elif arm_info.get("verdict") == "REFUTED":
                        s2_any_refuted.add(k)

    tasks = [
        (f"test:{r['dataset_id']}#{r['row_idx']}", r["obf"], r["gt"], 64, timeout_s)
        for r in test_rows
    ]
    cert_writer = ShardedGzipCertWriter(certs_dir, "suite_c", max_lines_per_shard=5000)
    out_jsonl = out_dir / "j2_suite_c.jsonl"

    raw_recs: List[dict] = []
    dedup_recs: List[dict] = []
    seen_obf_hash: Set[str] = set()
    contradictions: List[dict] = []
    cex_failures = 0

    with out_jsonl.open("w", encoding="utf-8") as fout:
        with HardKillWorkerPool(workers=workers, label="suiteC") as pool:
            for idx_row, (src_r, ev) in enumerate(zip(test_rows, pool.imap_cert_pairs(tasks)), 1):
                c_line = ev.pop("_cert_json_line")
                cert_path = cert_writer.write_cert_line(c_line) if c_line is not None else None
                ev["cert_path"] = cert_path

                key = (src_r["dataset_id"], int(src_r["row_idx"]))
                if ev["verdict"] == "REFUTED" and key in s2_any_proved:
                    contradictions.append({"qid": ev["qid"], "j1": "REFUTED", "s2": "PROVED_EQUAL"})
                elif ev["verdict"] == "PROVED_EQUAL" and key in s2_any_refuted:
                    contradictions.append({"qid": ev["qid"], "j1": "PROVED_EQUAL", "s2": "REFUTED"})
                if ev["verdict"] == "REFUTED" and ev["cex_ok"] is not True:
                    cex_failures += 1

                oh = src_r["obf_hash"]
                first_hash = oh not in seen_obf_hash
                if first_hash:
                    seen_obf_hash.add(oh)

                row_disk = {
                    "qid": ev["qid"],
                    "dataset_id": src_r["dataset_id"],
                    "row_idx": int(src_r["row_idx"]),
                    "row_class": src_r["row_class"],
                    "obf_hash": oh,
                    "in_obf_hash_dedup": first_hash,
                    **ev,
                }
                fout.write(json.dumps(row_disk, separators=(",", ":")) + "\n")
                raw_recs.append(row_disk)
                if first_hash:
                    dedup_recs.append(row_disk)
                if idx_row % 10000 == 0 or idx_row == len(test_rows):
                    ps = pool.stats()
                    print(
                        f"  [Suite C] {idx_row}/{len(test_rows)} ({round(time.perf_counter() - t0, 1)}s) "
                        f"hard_kill={ps['parent_hard_killed_slots_total']} oom_kill={ps['child_oom_killed_slots_total']} "
                        f"recycle={ps['proactive_worker_recycles_total']}",
                        flush=True,
                    )
            pool_stats_c = pool.stats()

    shards = cert_writer.close()

    raw_in = [r for r in raw_recs if r["row_class"] == "IN"]
    raw_out = [r for r in raw_recs if r["row_class"] == "OUT"]
    dedup_in = [r for r in dedup_recs if r["row_class"] == "IN"]
    dedup_out = [r for r in dedup_recs if r["row_class"] == "OUT"]

    assert len(raw_in) == 63757 and len(raw_out) == 6115

    raw_all_sum = _summarize_j1_dual(raw_recs)
    raw_in_sum = _summarize_j1_dual(raw_in)
    raw_out_sum = _summarize_j1_dual(raw_out)
    dedup_all_sum = _summarize_j1_dual(dedup_recs)
    dedup_in_sum = _summarize_j1_dual(dedup_in)
    dedup_out_sum = _summarize_j1_dual(dedup_out)

    ep3 = {
        "test_IN_63757": {
            "n": len(raw_in),
            "j1_certified_nosmt_proved": raw_in_sum["J1_CERTIFIED_NOSMT"]["proved"],
            "j1_certified_nosmt_pct": raw_in_sum["J1_CERTIFIED_NOSMT"]["pct4"],
            "pass": raw_in_sum["J1_CERTIFIED_NOSMT"]["proved"] == 63757,
        },
        "test_OUT_6115": {
            "n": len(raw_out),
            "j1_certified_nosmt_proved": raw_out_sum["J1_CERTIFIED_NOSMT"]["proved"],
            "j1_certified_nosmt_pct": raw_out_sum["J1_CERTIFIED_NOSMT"]["pct4"],
            "j1_total_nosmt_proved": raw_out_sum["J1_TOTAL_NOSMT"]["proved"],
            "j1_total_nosmt_pct": raw_out_sum["J1_TOTAL_NOSMT"]["pct4"],
            "s2_A6_baseline_proved": 129,
            "s2_A6_baseline_pct": 2.11,
            "s2_A4x_baseline_proved": 1898,
            "s2_A4x_baseline_pct": 31.04,
            "delta_cert_vs_s2_A6_pp": round(raw_out_sum["J1_CERTIFIED_NOSMT"]["pct4"] - 2.1096, 2),
            "delta_cert_vs_s2_A4x_pp": round(raw_out_sum["J1_CERTIFIED_NOSMT"]["pct4"] - 31.0384, 2),
            "pass": raw_out_sum["J1_CERTIFIED_NOSMT"]["pct4"] >= 80.0,
        },
    }
    ep3["pass"] = bool(ep3["test_IN_63757"]["pass"] and ep3["test_OUT_6115"]["pass"])

    unk_anatomy_raw = Counter((r["dataset_id"], r["route"], str(r["reason"])) for r in raw_recs if r["verdict"] == "UNKNOWN")

    summary_c = {
        "suite": "J2_Suite_C_repo_splits_test_69872",
        "load_avg_start": la0,
        "load_avg_end": _load_avg(),
        "elapsed_s": round(time.perf_counter() - t0, 2),
        "jsonl_path": "results/j2/j2_suite_c.jsonl",
        "jsonl_sha256": _sha256_file(out_jsonl),
        "semantic_contradictions_count": len(contradictions),
        "semantic_contradictions_samples": contradictions[:20],
        "cex_failures": cex_failures,
        "honest_cert_fail_total": sum(1 for r in raw_recs if r["cert_verified_ok"] is False),
        "isolation_stats": {
            **pool_stats_c,
            "parent_hard_killed_qids": [r["qid"] for r in raw_recs if r.get("reason") == "parent_hard_killed"],
            "child_oom_killed_qids": [r["qid"] for r in raw_recs if r.get("reason") == "child_oom_killed"],
        },
        "endpoint_3": ep3,
        "raw_69872": {
            "overall": raw_all_sum,
            "IN_63757": raw_in_sum,
            "OUT_6115": raw_out_sum,
            "by_route": {
                rt: _summarize_j1_dual([r for r in raw_recs if r["route"] == rt])
                for rt in sorted({r["route"] for r in raw_recs})
            },
        },
        "dedup_obf_hash_66426": {
            "overall": dedup_all_sum,
            "IN": dedup_in_sum,
            "OUT": dedup_out_sum,
            "by_route": {
                rt: _summarize_j1_dual([r for r in dedup_recs if r["route"] == rt])
                for rt in sorted({r["route"] for r in dedup_recs})
            },
        },
        "OUT_by_dataset_raw": {
            ds: _summarize_j1_dual([r for r in raw_out if r["dataset_id"] == ds])
            for ds in sorted({r["dataset_id"] for r in raw_out})
        },
        "remaining_unknown_anatomy_raw": [
            {"dataset_id": ds, "route": rt, "reason": rs, "count": cnt}
            for (ds, rt, rs), cnt in unk_anatomy_raw.most_common()
        ],
    }
    (out_dir / "j2_suite_c_summary.json").write_text(json.dumps(summary_c, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")

    print(
        f"SUITE C DONE in {summary_c['elapsed_s']}s: IN={ep3['test_IN_63757']['j1_certified_nosmt_proved']}/63757, "
        f"OUT_cert={ep3['test_OUT_6115']['j1_certified_nosmt_proved']}/6115 ({ep3['test_OUT_6115']['j1_certified_nosmt_pct']}%), "
        f"OUT_tot={ep3['test_OUT_6115']['j1_total_nosmt_proved']}/6115 ({ep3['test_OUT_6115']['j1_total_nosmt_pct']}%), "
        f"ep3_pass={ep3['pass']}"
    )
    return summary_c, shards, test_rows


# ---------------------------------------------------------------------------
# Suite D: Test-Set Non-Equal Mutation Soundness Check (§3.4)
# ---------------------------------------------------------------------------


def _sample_stratified_c(pool: List[dict], k: int, seed: int) -> List[dict]:
    rng = random.Random(seed)
    by_ds: Dict[str, List[dict]] = defaultdict(list)
    for r in pool:
        by_ds[r["dataset_id"]].append(r)
    for ds in by_ds:
        by_ds[ds].sort(key=lambda x: int(x["row_idx"]))
        rng.shuffle(by_ds[ds])
    ds_ids = sorted(by_ds.keys())
    out: List[dict] = []
    idx = 0
    while len(out) < min(k, len(pool)):
        added = False
        for ds in ds_ids:
            if idx < len(by_ds[ds]) and len(out) < k:
                out.append(by_ds[ds][idx])
                added = True
        if not added:
            break
        idx += 1
    return out


def run_suite_d(
    workers: int,
    timeout_s: float,
    out_dir: Path,
    d1_rows: List[dict],
    d2_problems: List[dict],
    c_test_rows: List[dict],
) -> dict:
    t0 = time.perf_counter()
    la0 = _load_avg()

    in_pool = [r for r in c_test_rows if r["row_class"] == "IN"]
    out_pool = [r for r in c_test_rows if r["row_class"] == "OUT"]
    d3_sampled = _sample_stratified_c(in_pool, 1500, 20261205) + _sample_stratified_c(out_pool, 1500, 20261206)
    assert len(d3_sampled) == 3000

    tasks: List[Tuple[str, str, str, str, int, int, float]] = []
    for idx, r in enumerate(d1_rows):
        tasks.append(("D1_suiteA_dedup_11926", f"d1:{r['qid']}", r["obf"], r["out"], idx, 20261205 + idx * 29, timeout_s))
    for idx, p in enumerate(d2_problems):
        tasks.append(("D2_suiteB_obf_4667", f"d2:{p['qid']}", p["obf"], p["rhs"], idx, 20361205 + idx * 31, timeout_s))
    for idx, r in enumerate(d3_sampled):
        tasks.append(
            (
                "D3_suiteC_strat3000",
                f"d3:{r['dataset_id']}#{r['row_idx']}",
                r["obf"],
                r["gt"],
                idx,
                20461205 + idx * 37,
                timeout_s,
            )
        )

    out_jsonl = out_dir / "j2_suite_d.jsonl"
    by_sub: Dict[str, Counter] = defaultdict(Counter)
    by_sub_stage: Dict[str, Counter] = defaultdict(Counter)
    by_mut_kind = Counter()
    false_eq: List[dict] = []
    cex_fails = 0
    confirmed_total = 0
    times_ms: List[float] = []

    hard_killed_d: List[str] = []
    oom_killed_d: List[str] = []
    with out_jsonl.open("w", encoding="utf-8") as fout:
        with HardKillWorkerPool(workers=workers, label="suiteD") as pool:
            for idx_row, rec in enumerate(pool.imap_mut_pairs(tasks), 1):
                fout.write(json.dumps(rec, separators=(",", ":")) + "\n")
                if rec.get("reason") == "parent_hard_killed":
                    hard_killed_d.append(rec["qid"])
                elif rec.get("reason") == "child_oom_killed":
                    oom_killed_d.append(rec["qid"])
                if not rec["confirmed_noneq"]:
                    by_sub[rec["sub_suite"]][rec["verdict"]] += 1
                    continue
                confirmed_total += 1
                ss = rec["sub_suite"]
                by_sub[ss][rec["verdict"]] += 1
                by_sub_stage[ss][f"{rec['verdict']}:{rec['stage']}"] += 1
                by_mut_kind[rec["mut_kind"]] += 1
                times_ms.append(rec["ms"])
                if rec["false_proved_equal"]:
                    false_eq.append(rec)
                if rec["verdict"] == "REFUTED" and rec["cex_ok"] is not True:
                    cex_fails += 1
                if idx_row % 5000 == 0 or idx_row == len(tasks):
                    ps = pool.stats()
                    print(
                        f"  [Suite D] {idx_row}/{len(tasks)} ({round(time.perf_counter() - t0, 1)}s) "
                        f"hard_kill={ps['parent_hard_killed_slots_total']} oom_kill={ps['child_oom_killed_slots_total']} "
                        f"recycle={ps['proactive_worker_recycles_total']}",
                        flush=True,
                    )
            pool_stats_d = pool.stats()

    summary_d = {
        "suite": "J2_Suite_D_test_mutations_soundness",
        "load_avg_start": la0,
        "load_avg_end": _load_avg(),
        "elapsed_s": round(time.perf_counter() - t0, 2),
        "jsonl_path": "results/j2/j2_suite_d.jsonl",
        "jsonl_sha256": _sha256_file(out_jsonl),
        "target_tasks": len(tasks),
        "confirmed_noneq_total": confirmed_total,
        "false_proved_equal_count": len(false_eq),
        "false_proved_equal_samples": false_eq[:20],
        "cex_failures": cex_fails,
        "parent_hard_killed": len(hard_killed_d),
        "child_oom_killed": len(oom_killed_d),
        "isolation_stats": {
            **pool_stats_d,
            "parent_hard_killed_qids": hard_killed_d,
            "child_oom_killed_qids": oom_killed_d,
        },
        "pass": (len(false_eq) == 0 and cex_fails == 0 and confirmed_total >= 19500),
        "by_sub_suite_verdicts": {k: dict(sorted(c.items())) for k, c in sorted(by_sub.items())},
        "by_sub_suite_stage": {k: dict(sorted(c.items())) for k, c in sorted(by_sub_stage.items())},
        "by_mut_kind": dict(sorted(by_mut_kind.items())),
        "timings_ms": {"median": _pct(times_ms, 0.5), "p90": _pct(times_ms, 0.9), "p99": _pct(times_ms, 0.99)},
    }
    (out_dir / "j2_suite_d_summary.json").write_text(json.dumps(summary_d, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(
        f"SUITE D DONE in {summary_d['elapsed_s']}s: confirmed={confirmed_total}/{len(tasks)}, "
        f"false_eq={len(false_eq)}, cex_fails={cex_fails}, pass={summary_d['pass']}"
    )
    return summary_d


# ---------------------------------------------------------------------------
# Whitebox Synthetic Isolation Test & Dev-Only 20-Row Pre-Freeze Smoke Mode
# ---------------------------------------------------------------------------


def _pid_is_alive(pid: int) -> bool:
    try:
        os.kill(pid, 0)
        return True
    except ProcessLookupError:
        return False


def run_whitebox_isolation_test(timeout_s: float) -> int:
    """Verify BUG-11 process-group hard-kill (~10.15s) and 4 GiB RLIMIT_AS intercept with ZERO dataset reads."""
    verify_code_lock_and_git(require_harness_frozen=False)

    with HardKillWorkerPool(workers=1, label="whitebox") as pool:
        sl = pool.slots[0]

        # 0. Baseline normal certified proof via temp-file cert channel
        r0 = sl.run_cert_pair(("wb:0", "(x ^ y) + 2 * (x & y)", "x + y", 64, timeout_s))
        assert r0["verdict"] == "PROVED_EQUAL" and r0["j1_certified_nosmt"] and r0["cert_verified_ok"] is True
        assert r0["_cert_json_line"] is not None

        # 1. Mock #1: C/signal-ignoring infinite sleep (`time.sleep(60)` ignoring SIGINT/SIGTERM)
        res_hang, wall_hang_s, pid_hang = sl.run_mock("mock_sleep_60", timeout_s=timeout_s)
        assert res_hang["verdict"] == "UNKNOWN" and res_hang["reason"] == "parent_hard_killed", res_hang
        assert timeout_s <= wall_hang_s <= timeout_s + 1.2, f"Unexpected hard-kill time: {wall_hang_s:.3f}s"
        assert not _pid_is_alive(pid_hang), f"Orphan worker PID {pid_hang} still alive after os.killpg!"
        assert sl.hard_kills == 1

        # Immediate recovery on next normal certified task in same slot!
        r1 = sl.run_cert_pair(("wb:1", "(x | y) + (x & y)", "x + y", 64, timeout_s))
        assert r1["verdict"] == "PROVED_EQUAL" and r1["j1_certified_nosmt"] and r1["cert_verified_ok"] is True

        # 2. Mock #2a: 6 GiB progressive allocation bomb (`96 * 64 MiB = 6 GiB` > `4 GiB` RLIMIT_AS)
        res_oom, wall_oom_s, pid_oom = sl.run_mock("mock_alloc_6gib", timeout_s=timeout_s)
        assert res_oom["verdict"] == "UNKNOWN" and res_oom["reason"] == "child_oom_killed", res_oom
        assert wall_oom_s < 5.0, f"6 GiB chunked OOM mock took too long: {wall_oom_s:.3f}s"
        assert not _pid_is_alive(pid_oom), f"OOM worker PID {pid_oom} still alive!"
        assert sl.oom_kills == 1

        # 3. Mock #2b: Single `bytearray(6 * 1024**3)` allocation > `4 GiB` RLIMIT_AS
        res_oom2, wall_oom2_s, pid_oom2 = sl.run_mock("mock_alloc_single_6gib", timeout_s=timeout_s)
        assert res_oom2["verdict"] == "UNKNOWN" and res_oom2["reason"] == "child_oom_killed", res_oom2
        assert wall_oom2_s < 5.0, f"6 GiB single OOM mock took too long: {wall_oom2_s:.3f}s"
        assert not _pid_is_alive(pid_oom2), f"OOM2 worker PID {pid_oom2} still alive!"
        assert sl.oom_kills == 2

        # Immediate recovery on Rule-1 certified task + N1 uncertified task in respawned worker!
        r2 = sl.run_cert_pair(("wb:2", "x * (y & z) + x * (y & (~z))", "x * y", 64, timeout_s))
        assert r2["verdict"] == "PROVED_EQUAL" and r2["j1_certified_nosmt"] and r2["cert_verified_ok"] is True
        r3 = sl.run_cert_pair(("wb:3", "x * (y & 1) + x * (~y & 1)", "x", 64, timeout_s))
        assert r3["verdict"] == "PROVED_EQUAL" and r3["j1_total_nosmt"] and not r3["j1_certified_nosmt"]

    print(
        f"WHITEBOX_ISOLATION_TEST PASS: sleep60_hard_killed_at={wall_hang_s:.3f}s (orphan=False), "
        f"alloc6gib_chunk_at={wall_oom_s:.3f}s, alloc6gib_single_at={wall_oom2_s:.3f}s (orphan=False), "
        f"post_recovery_ok=4/4",
        flush=True,
    )
    return 0


def run_dev_smoke_20(workers: int, timeout_s: float, out_dir: Path) -> int:
    """Strictly touches ONLY 20 `dev` rows (12 IN + 8 OUT from splits.jsonl; ZERO test / hardsets_v1!)."""
    prov = verify_code_lock_and_git(require_harness_frozen=False)
    inp_shas = verify_all_j2_inputs_sha256(smoke_only=True)

    # Select first 12 IN + first 8 OUT from split == "dev"
    manifest = json.loads(MANIFEST_REPO.read_text(encoding="utf-8"))
    ds_meta = {d["dataset_id"]: d for d in manifest["datasets"]}
    want_in: Dict[str, Dict[int, dict]] = defaultdict(dict)
    want_out: Dict[str, Dict[int, dict]] = defaultdict(dict)
    n_in, n_out = 0, 0
    with SPLITS_JSONL.open(encoding="utf-8") as f:
        for ln in f:
            rec = json.loads(ln)
            if rec["split"] != "dev":
                continue
            if rec["row_class"] == "IN" and n_in < 12:
                want_in[rec["dataset_id"]][int(rec["row_idx"])] = rec
                n_in += 1
            elif rec["row_class"] == "OUT" and n_out < 8:
                want_out[rec["dataset_id"]][int(rec["row_idx"])] = rec
                n_out += 1
            if n_in >= 12 and n_out >= 8:
                break

    smoke_rows: List[dict] = []
    for ds_id in sorted(set(want_in.keys()) | set(want_out.keys())):
        d = ds_meta[ds_id]
        for ridx, obf, gt in iter_dataset_rows(d):
            if ridx in want_in[ds_id]:
                r = dict(want_in[ds_id][ridx])
                r["obf"], r["gt"] = obf, gt
                smoke_rows.append(r)
            elif ridx in want_out[ds_id]:
                r = dict(want_out[ds_id][ridx])
                r["obf"], r["gt"] = obf, gt
                smoke_rows.append(r)
    assert len(smoke_rows) == 20, f"Expected 20 dev smoke rows, got {len(smoke_rows)}"

    out_dir.mkdir(parents=True, exist_ok=True)
    certs_dir = out_dir / "certs"
    tasks = [(f"smoke_dev:{r['dataset_id']}#{r['row_idx']}", r["obf"], r["gt"], 64, timeout_s) for r in smoke_rows]
    # Rotate every 5 certs in smoke mode to test multi-shard `.jsonl.gz` + manifest + roundtrip gunzip check!
    cwriter = ShardedGzipCertWriter(certs_dir, "smoke", max_lines_per_shard=5)

    recs: List[dict] = []
    with HardKillWorkerPool(workers=min(workers, 4), label="smoke") as pool:
        for src_r, ev in zip(smoke_rows, pool.imap_cert_pairs(tasks)):
            c_line = ev.pop("_cert_json_line")
            ev["cert_path"] = cwriter.write_cert_line(c_line) if c_line is not None else None
            ev["obf"] = src_r["obf"]
            ev["gt"] = src_r["gt"]
            recs.append(ev)
    shards = cwriter.close()

    # Round-trip verify EVERY persisted `.jsonl.gz#<line>` certificate directly from disk!
    shard_lines_cache: Dict[str, List[str]] = {}
    roundtrip_checked = 0
    for r in recs:
        if r["cert_path"] is not None:
            rel_s, line_s = r["cert_path"].split("#")
            if rel_s not in shard_lines_cache:
                with gzip.open(out_dir / rel_s, "rt", encoding="utf-8") as gf:
                    shard_lines_cache[rel_s] = [ln.rstrip("\n") for ln in gf]
            raw_cert_str = shard_lines_cache[rel_s][int(line_s) - 1]
            assert hashlib.sha256(raw_cert_str.encode("utf-8")).hexdigest() == r["cert_sha256"]
            vr = verify_certificate(r["obf"], r["gt"], 64, json.loads(raw_cert_str))
            assert vr.ok, f"Smoke roundtrip cert failed: {vr.error}"
            roundtrip_checked += 1

    # Smoke-test DAG mutation worker on all 20 dev rows across all 5 MUT_KINDS
    mut_tasks = [
        ("smoke_mut", f"smut:{i}", r["obf"], r["gt"], i, 20261205 + i * 29, timeout_s)
        for i, r in enumerate(smoke_rows)
    ]
    with HardKillWorkerPool(workers=min(workers, 4), label="smokemut") as pool:
        mut_recs = list(pool.imap_mut_pairs(mut_tasks))
    assert all(m["confirmed_noneq"] and not m["false_proved_equal"] for m in mut_recs)

    manifest_obj = {"total_certs": cwriter.total_certs_written, "shards": shards}
    (out_dir / "certs_manifest.json").write_text(json.dumps(manifest_obj, indent=2) + "\n", encoding="utf-8")
    dual = _summarize_j1_dual(recs)
    assert dual["honest_cert_fail"] == 0 and roundtrip_checked >= 12 and len(shards) >= 3
    print(
        f"DEV_SMOKE_20 PASS: rows=20 (zero test/hardsets touched), "
        f"cert_proved={dual['J1_CERTIFIED_NOSMT']['proved']}/20, total_proved={dual['J1_TOTAL_NOSMT']['proved']}/20, "
        f"shards={len(shards)}, roundtrip_gzip_verified={roundtrip_checked}, mut_ok=20/20",
        flush=True,
    )
    return 0


# ---------------------------------------------------------------------------
# Full Single-Shot J2 Orchestrator
# ---------------------------------------------------------------------------


def run_full_j2(workers: int, timeout_s: float, out_dir: Path, max_start_load: float) -> int:
    t_all = time.perf_counter()
    la_start = _load_avg()
    if la_start["load_1m"] >= max_start_load:
        raise RuntimeError(f"Start 1m loadavg {la_start['load_1m']} >= {max_start_load} (DIRECTIVE_05 §2.2 requires < 2.5)!")

    prov = verify_code_lock_and_git(require_harness_frozen=True)
    inp_shas = verify_all_j2_inputs_sha256(smoke_only=False)

    out_dir.mkdir(parents=True, exist_ok=True)
    certs_dir = out_dir / "certs"
    certs_dir.mkdir(parents=True, exist_ok=True)

    sum_a, shards_a, d1_rows = run_suite_a(workers, timeout_s, out_dir, certs_dir)
    sum_b, shards_b, d2_problems = run_suite_b(workers, timeout_s, out_dir, certs_dir)
    sum_c, shards_c, c_test_rows = run_suite_c(workers, timeout_s, out_dir, certs_dir)
    sum_d = run_suite_d(workers, timeout_s, out_dir, d1_rows, d2_problems, c_test_rows)

    all_shards = shards_a + shards_b + shards_c
    total_certs = sum(s["n_certs"] for s in all_shards)
    total_cert_bytes = sum(s["compressed_bytes"] for s in all_shards)

    certs_manifest = {
        "stage": "J2_sharded_certificates_manifest",
        "provenance": prov,
        "total_shards": len(all_shards),
        "total_verified_certificates": total_certs,
        "total_compressed_bytes": total_cert_bytes,
        "shards": all_shards,
    }
    (out_dir / "certs_manifest.json").write_text(json.dumps(certs_manifest, indent=2) + "\n", encoding="utf-8")

    total_contradictions = (
        sum_a["semantic_contradictions_count"]
        + sum_b["semantic_contradictions_count"]
        + sum_c["semantic_contradictions_count"]
    )
    total_cex_fails = sum_a["cex_failures"] + sum_b["cex_failures"] + sum_c["cex_failures"] + sum_d["cex_failures"]
    total_cert_fails = sum_a["honest_cert_fail_total"] + sum_b["honest_cert_fail_total"] + sum_c["honest_cert_fail_total"]
    total_cert_checked = (
        sum_a["all_rows_with_14_unsupported_note"]["full_all_12506"]["honest_cert_checked"]
        + sum_b["B1_all_ok_parseable_12011"]["honest_cert_checked"]
        + sum_c["raw_69872"]["overall"]["honest_cert_checked"]
    )

    gate_0 = {
        "suite_d_confirmed_mutations": sum_d["confirmed_noneq_total"],
        "suite_d_false_proved_equal": sum_d["false_proved_equal_count"],
        "total_cex_failures": total_cex_fails,
        "total_semantic_contradictions": total_contradictions,
        "total_honest_certs_checked": total_cert_checked,
        "total_honest_certs_failed": total_cert_fails,
        "honest_cert_acceptance_rate_pct": 100.0 if total_cert_checked == 0 else _rate_pct4(total_cert_checked - total_cert_fails, total_cert_checked),
        "pass": (
            sum_d["pass"]
            and sum_d["false_proved_equal_count"] == 0
            and total_cex_fails == 0
            and total_contradictions == 0
            and total_cert_fails == 0
        ),
    }

    overall_pass = bool(
        gate_0["pass"]
        and sum_a["endpoint_1"]["pass"]
        and sum_b["endpoint_2"]["pass"]
        and sum_c["endpoint_3"]["pass"]
    )

    master = {
        "stage": "J2_Single_Shot_Final_Evaluation",
        "provenance": prov,
        "verified_inputs": inp_shas,
        "load_avg_start": la_start,
        "load_avg_end": _load_avg(),
        "total_elapsed_s": round(time.perf_counter() - t_all, 2),
        "gate_0_soundness_and_cert_integrity": gate_0,
        "primary_endpoint_1_suite_a": sum_a["endpoint_1"],
        "primary_endpoint_2_suite_b": sum_b["endpoint_2"],
        "primary_endpoint_3_suite_c": sum_c["endpoint_3"],
        "overall_j2_pass": overall_pass,
        "isolation_summary": {
            "suite_a": sum_a["isolation_stats"],
            "suite_b": sum_b["isolation_stats"],
            "suite_c": sum_c["isolation_stats"],
            "suite_d": sum_d["isolation_stats"],
        },
        "certs_manifest_summary": {
            "manifest_path": "results/j2/certs_manifest.json",
            "total_shards": len(all_shards),
            "total_verified_certificates": total_certs,
            "total_compressed_bytes": total_cert_bytes,
        },
        "suite_jsonl_sha256s": {
            "suite_a": sum_a["jsonl_sha256"],
            "suite_b": sum_b["jsonl_sha256"],
            "suite_c": sum_c["jsonl_sha256"],
            "suite_d": sum_d["jsonl_sha256"],
        },
    }
    (out_dir / "j2_master_summary.json").write_text(json.dumps(master, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")

    print(
        f"\n=== J2 COMPLETE in {master['total_elapsed_s']}s ===\n"
        f"  Gate 0     : pass={gate_0['pass']} (false_eq={gate_0['suite_d_false_proved_equal']}, "
        f"contra={gate_0['total_semantic_contradictions']}, certs={total_cert_checked - total_cert_fails}/{total_cert_checked})\n"
        f"  Endpoint 1 : pass={sum_a['endpoint_1']['pass']} ({sum_a['endpoint_1']['j1_certified_nosmt_pct']}%)\n"
        f"  Endpoint 2 : pass={sum_b['endpoint_2']['pass']} (B1={sum_b['endpoint_2']['B1_all_parseable_12011']['j1_certified_nosmt_pct']}%, "
        f"B2={sum_b['endpoint_2']['B2_nontrivial_11420']['j1_certified_nosmt_pct']}%)\n"
        f"  Endpoint 3 : pass={sum_c['endpoint_3']['pass']} (IN={sum_c['endpoint_3']['test_IN_63757']['j1_certified_nosmt_pct']}%, "
        f"OUT={sum_c['endpoint_3']['test_OUT_6115']['j1_certified_nosmt_pct']}%)\n"
        f"  OVERALL J2 : {'PASS' if overall_pass else 'FAIL'}",
        flush=True,
    )
    return 0 if overall_pass else 1


def main() -> int:
    ap = argparse.ArgumentParser(description="J2 Single-Shot Final Evaluation Harness (DIRECTIVE_05, BUG-11).")
    ap.add_argument("--worker-slot", type=int, default=None, help=argparse.SUPPRESS)
    ap.add_argument("--ipc-dir", type=Path, default=None, help=argparse.SUPPRESS)
    ap.add_argument("--mode", choices=["whitebox_isolation_test", "dev_smoke_20", "full_j2"], default=None)
    ap.add_argument("--workers", type=int, default=8)
    ap.add_argument("--timeout-s", type=float, default=10.0)
    ap.add_argument("--out-dir", type=Path, default=ROOT / "results" / "j2")
    ap.add_argument("--max-start-load", type=float, default=2.5)
    args = ap.parse_args()

    if args.worker_slot is not None:
        assert args.ipc_dir is not None
        return _run_isolated_worker_loop(args.worker_slot, args.ipc_dir)

    if args.mode is None:
        ap.error("--mode is required")
    assert 1 <= args.workers <= 10

    if args.mode == "whitebox_isolation_test":
        return run_whitebox_isolation_test(args.timeout_s)
    if args.mode == "dev_smoke_20":
        return run_dev_smoke_20(args.workers, args.timeout_s, args.out_dir)
    return run_full_j2(args.workers, args.timeout_s, args.out_dir, args.max_start_load)


if __name__ == "__main__":
    raise SystemExit(main())
