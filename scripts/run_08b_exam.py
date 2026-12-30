#!/usr/bin/env python3
"""Frozen DIRECTIVE_08B Exam Evaluation Harness (`DIRECTIVE_08A` §§5-6 & `DIRECTIVE_08A2` §3).

Capabilities & Hardened Input Contract (end-to-end closed-loop, zero `explore/` imports):
  1. Full-file pre-exam input validation (`validate_and_load_exam_rows`): inspects every line
     before starting any computation and rejects the entire file (listing all invalid line numbers
     and reasons) on malformed JSON, non-object JSON, missing/empty/whitespace/duplicate `qid`,
     missing/empty/whitespace `obf` or `out` (`"out"` strictly overrides `"gt"` whenever key
     `"out"` is present), missing `width` (unless `--default-width` is explicitly passed) or
     non-strict-integer `width` outside `[1, 4096]`, or mismatched `obf_hash` against
     `sha256(normalize_whitespace(obf))`.
  2. Pre-exam freeze manifest verification (`--freeze-manifest`, default
     `results/j3d/FREEZE_MANIFEST.json`) and host 1-minute load gate (`MAX_EXAM_START_LOAD_1M = 2.0`,
     overridable only via `--ignore-load-gate`, recorded in `summary.json`), plus `.git`-less
     directory support (`git_head = null, git_dirty = null`).
  3. Batch execution of our unified CLI (`scripts/mba_equiv_cli.py batch --allow-uncertified`)
     strictly bounded by `--timeout-s` (`+ 0.15s` parent process-group `SIGKILL`), Table C 3-pass
     critical-row stability check, default-mode `A4X` safety gate, 100% triple standalone checker
     replay (`.py`, `python -O`, `.mjs`), and `scripts/zero_import_eval.py` independent evaluation.
  4. Width-parametric (`1 <= w <= 4096`), non-fatal witness-confirmed non-equal mutation generation
     and evaluation with both normal and `--disable-entry-probes` passes enabled by default
     (disableable only via `--skip-mutations-no-probes`).
  5. External process-group hard-killed SMT opponent runner (`--smt-workers`, `RLIMIT_AS = 4 GiB`,
     accurate exit-code/signal reporting on non-OOM child exits) at `10.0s` plus optional `300.0s`
     per-solver unsolved review with merged `10s + 300s` comparison tables.
"""

from __future__ import annotations

import argparse
import ast
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import datetime
import gzip
import hashlib
import json
import math
import os
from pathlib import Path
import queue
import random
import re as _re
import resource
import select
import shutil
import signal
import subprocess
import sys
import tempfile
import time
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

os.environ["RAYON_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"
os.environ["NUMEXPR_NUM_THREADS"] = "1"

ROOT = Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

import numpy as np

from scripts.zero_import_eval import _eval_flat_u64, _parse_flat_nodes, check_pair_independent
from src.eval_ref import make_structured_and_random_probes64
from src.joint.common import (
    analyze_mul_structure,
    confirm_counterexample,
    find_counterexample_probes,
    has_negative_const_shift,
)
from src.parser import ParseError, normalize_whitespace, parse_pair

NODE_BIN = shutil.which("node") or "node"
CLI_SCRIPT = ROOT / "scripts" / "mba_equiv_cli.py"
PY_CHECKER = ROOT / "tools" / "verify_cert_standalone.py"
MJS_CHECKER = ROOT / "tools" / "verify_cert_standalone.mjs"
DEFAULT_FREEZE_MANIFEST = ROOT / "results" / "j3d" / "FREEZE_MANIFEST.json"

MAX_SPEC_WIDTH = 4096
MAX_EXAM_START_LOAD_1M = 2.0
OUT_GT_PRECEDENCE_RULE = "strict_out_key_precedence_else_gt"

WORKER_RLIMIT_AS_BYTES = 4 * 1024 * 1024 * 1024
WORKER_RECYCLE_MAX_TASKS = 500
SMT_HARDKILL_GRACE_S = 0.15

MUT_KINDS = ("const_bitflip", "op_swap", "coeff_delta", "var_or_not_mut", "highbit_poly_perturb")
_MUT_PROBE_CACHE_64: Dict[int, np.ndarray] = {}


class ExamInputValidationError(ValueError):
    """Raised when one or more input JSONL rows violate the exam input contract (§3.1-3.2)."""

    def __init__(self, errors: Sequence[Tuple[int, str]]) -> None:
        self.errors: List[Tuple[int, str]] = list(errors)
        lines = [f"Input validation failed with {len(self.errors)} invalid line(s):"]
        for line_no, reason in self.errors:
            lines.append(f"  line {line_no}: {reason}")
        super().__init__("\n".join(lines))


def compute_obf_hash(obf: str) -> str:
    """SHA-256 of whitespace-stripped `obf` via `src.parser.normalize_whitespace` (§3.2)."""
    return hashlib.sha256(normalize_whitespace(obf).encode("utf-8")).hexdigest()


def load_snapshot_info() -> Dict[str, Any]:
    la = os.getloadavg()
    return {
        "timestamp_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(timespec="seconds"),
        "load_1m": round(la[0], 3),
        "load_5m": round(la[1], 3),
        "load_15m": round(la[2], 3),
        "cpu_count": os.cpu_count(),
    }


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        while True:
            b = fh.read(1 << 20)
            if not b:
                break
            h.update(b)
    return h.hexdigest()


def compute_percentiles(vals: Sequence[float]) -> Dict[str, Any]:
    if not vals:
        return {"count": 0, "p50": 0.0, "p90": 0.0, "max": 0.0}
    s = sorted(float(v) for v in vals)
    n = len(s)

    def _q(p: float) -> float:
        idx = min(n - 1, max(0, int(math.ceil(p * n)) - 1))
        return round(s[idx], 3)

    mid = s[n // 2] if (n % 2 == 1) else 0.5 * (s[n // 2 - 1] + s[n // 2])
    return {
        "count": n,
        "p50": round(mid, 3),
        "p90": _q(0.90),
        "max": round(s[-1], 3),
    }


def _is_strict_int(val: Any) -> bool:
    """Return True iff `val` is a genuine Python `int` and NOT a `bool`."""
    return type(val) is int


def validate_and_load_exam_rows(
    path: Path,
    default_width: Optional[int] = None,
) -> Tuple[List[Dict[str, Any]], Dict[str, Any]]:
    """Validate every line of `path` upfront and reject the entire file if any row is invalid (§3.1-3.2).

    `out` vs `gt` precedence rule (`OUT_GT_PRECEDENCE_RULE`):
      - Whenever key `"out"` is present in the JSON object, `"out"` is the sole authoritative
        target field (even if `"gt"` is also present; an invalid `"out"` such as `null` or `""`
        is rejected rather than silently falling back to `"gt"`).
      - Only when key `"out"` is absent and key `"gt"` is present is `"gt"` used.
    """
    if default_width is not None:
        if not _is_strict_int(default_width) or not (1 <= default_width <= MAX_SPEC_WIDTH):
            raise ValueError(f"--default-width must be a strict integer in [1, {MAX_SPEC_WIDTH}], got {default_width!r}")

    if not path.is_file():
        raise FileNotFoundError(f"Exam input file does not exist: {path}")

    opener = (
        (lambda p: gzip.open(p, "rt", encoding="utf-8"))
        if path.name.endswith(".gz")
        else (lambda p: p.open("r", encoding="utf-8"))
    )

    rows: List[Dict[str, Any]] = []
    errors: List[Tuple[int, str]] = []
    seen_qids: Dict[str, int] = {}
    default_width_filled_rows = 0
    both_out_and_gt_rows = 0
    gt_fallback_rows = 0
    computed_obf_hash_rows = 0
    verified_obf_hash_rows = 0
    width_counts: Counter[int] = Counter()

    with opener(path) as fh:
        for idx, raw in enumerate(fh, start=1):
            if not raw.strip():
                continue
            try:
                obj = json.loads(raw)
            except json.JSONDecodeError as exc:
                errors.append((idx, f"invalid JSON ({exc.msg} at col {exc.colno})"))
                continue

            if not isinstance(obj, dict):
                errors.append((idx, f"top-level JSON value must be an object, got {type(obj).__name__}"))
                continue

            line_errs: List[str] = []

            # 1. `qid`: required, non-whitespace string, unique across the entire file
            qid_val: Optional[str] = None
            if "qid" not in obj:
                line_errs.append("missing required field 'qid'")
            else:
                raw_qid = obj["qid"]
                if not isinstance(raw_qid, str) or not raw_qid.strip():
                    line_errs.append(f"'qid' must be a non-empty non-whitespace string, got {raw_qid!r}")
                elif raw_qid in seen_qids:
                    line_errs.append(f"duplicate 'qid' {raw_qid!r} (first seen at line {seen_qids[raw_qid]})")
                else:
                    seen_qids[raw_qid] = idx
                    qid_val = raw_qid

            # 2. `obf`: required, non-whitespace string
            obf_val: Optional[str] = None
            if "obf" not in obj:
                line_errs.append("missing required field 'obf'")
            else:
                raw_obf = obj["obf"]
                if not isinstance(raw_obf, str) or not raw_obf.strip():
                    line_errs.append(f"'obf' must be a non-empty non-whitespace string, got {raw_obf!r}")
                else:
                    obf_val = raw_obf

            # 3. `out` vs `gt`: strict `"out"` key precedence
            out_val: Optional[str] = None
            if "out" in obj:
                if "gt" in obj:
                    both_out_and_gt_rows += 1
                raw_out = obj["out"]
                if not isinstance(raw_out, str) or not raw_out.strip():
                    line_errs.append(f"'out' must be a non-empty non-whitespace string, got {raw_out!r}")
                else:
                    out_val = raw_out
            elif "gt" in obj:
                gt_fallback_rows += 1
                raw_gt = obj["gt"]
                if not isinstance(raw_gt, str) or not raw_gt.strip():
                    line_errs.append(f"'gt' must be a non-empty non-whitespace string, got {raw_gt!r}")
                else:
                    out_val = raw_gt
            else:
                line_errs.append("missing required field 'out' (or fallback 'gt')")

            # 4. `width`: strict integer in [1, 4096]; missing rejected unless `default_width` is explicitly provided
            w_val: Optional[int] = None
            if "width" not in obj:
                if default_width is None:
                    line_errs.append("missing required field 'width' (pass --default-width to fill missing widths)")
                else:
                    w_val = default_width
                    default_width_filled_rows += 1
            else:
                raw_w = obj["width"]
                if not _is_strict_int(raw_w) or not (1 <= raw_w <= MAX_SPEC_WIDTH):
                    line_errs.append(
                        f"'width' must be a strict integer in [1, {MAX_SPEC_WIDTH}], got {raw_w!r} ({type(raw_w).__name__})"
                    )
                else:
                    w_val = raw_w

            # 5. `obf_hash`: sha256(normalize_whitespace(obf)); compute if absent, reject if mismatched
            obf_h_val: Optional[str] = None
            if obf_val is not None:
                expected_h = compute_obf_hash(obf_val)
                if "obf_hash" not in obj:
                    obf_h_val = expected_h
                    computed_obf_hash_rows += 1
                else:
                    raw_oh = obj["obf_hash"]
                    if not isinstance(raw_oh, str) or raw_oh != expected_h:
                        line_errs.append(
                            f"'obf_hash' mismatch: got {raw_oh!r}, expected {expected_h!r} (sha256 of normalize_whitespace(obf))"
                        )
                    else:
                        obf_h_val = expected_h
                        verified_obf_hash_rows += 1

            if line_errs:
                errors.append((idx, "; ".join(line_errs)))
                continue

            assert qid_val is not None and obf_val is not None and out_val is not None and w_val is not None and obf_h_val is not None
            width_counts[w_val] += 1
            rows.append(
                {
                    "qid": qid_val,
                    "obf": obf_val,
                    "out": out_val,
                    "width": w_val,
                    "obf_hash": obf_h_val,
                    "dataset": obj.get("dataset", obj.get("dataset_id", "exam")),
                    "baseline_stage": obj.get("baseline_stage"),
                    "baseline_route": obj.get("baseline_route"),
                }
            )

    if errors:
        raise ExamInputValidationError(errors)
    if not rows:
        raise ExamInputValidationError([(0, "input file contains 0 non-empty JSONL rows")])

    validation_meta = {
        "valid_rows": len(rows),
        "default_width_arg": default_width,
        "default_width_filled_rows": default_width_filled_rows,
        "out_gt_precedence_rule": OUT_GT_PRECEDENCE_RULE,
        "both_out_and_gt_rows": both_out_and_gt_rows,
        "gt_used_when_out_absent_rows": gt_fallback_rows,
        "computed_obf_hash_rows": computed_obf_hash_rows,
        "verified_obf_hash_rows": verified_obf_hash_rows,
        "rows_by_width": {str(k): int(v) for k, v in sorted(width_counts.items())},
    }
    return rows, validation_meta


def load_exam_rows(path: Path, default_width: Optional[int] = None) -> List[Dict[str, Any]]:
    rows, _ = validate_and_load_exam_rows(path, default_width=default_width)
    return rows


def verify_freeze_manifest(manifest_path: Path, repo_root: Path = ROOT) -> Dict[str, Any]:
    """Verify every file listed in `manifest_path` matches disk SHA-256 before starting the exam (§3.5)."""
    if not manifest_path.is_file():
        raise RuntimeError(f"Refusing to start exam: freeze manifest missing at {manifest_path}")
    try:
        doc = json.loads(manifest_path.read_text(encoding="utf-8"))
    except Exception as exc:
        raise RuntimeError(f"Refusing to start exam: invalid freeze manifest JSON at {manifest_path}: {exc}") from exc

    entries = doc.get("files")
    if not isinstance(entries, list) or not entries:
        raise RuntimeError(f"Refusing to start exam: freeze manifest {manifest_path} has empty or invalid 'files' list")

    mismatches: List[str] = []
    for ent in entries:
        if not isinstance(ent, dict) or "path" not in ent or "sha256" not in ent:
            mismatches.append(f"malformed entry {ent!r}")
            continue
        rel = str(ent["path"])
        exp_sha = str(ent["sha256"])
        fp = repo_root / rel
        if not fp.is_file():
            mismatches.append(f"{rel}: missing on disk (expected sha256={exp_sha})")
            continue
        act_sha = sha256_file(fp)
        if act_sha != exp_sha:
            mismatches.append(f"{rel}: sha256 mismatch (disk={act_sha}, manifest={exp_sha})")

    if mismatches:
        detail = "\n  ".join(mismatches[:25])
        more = f"\n  ... and {len(mismatches) - 25} more" if len(mismatches) > 25 else ""
        raise RuntimeError(
            f"Refusing to start exam: freeze manifest verification failed ({len(mismatches)} file(s)):\n  {detail}{more}"
        )

    return {
        "freeze_manifest_path": str(manifest_path),
        "freeze_manifest_sha256": sha256_file(manifest_path),
        "freeze_manifest_tag": doc.get("tag"),
        "freeze_manifest_files_verified": len(entries),
    }


def get_git_metadata_optional(repo_root: Path = ROOT) -> Tuple[Optional[str], Optional[bool]]:
    """Return `(git_head, git_dirty)` when `.git` exists in `repo_root`, else `(None, None)` (§3.5)."""
    if not (repo_root / ".git").exists():
        return None, None
    try:
        p_head = subprocess.run(
            ["git", "rev-parse", "HEAD"], cwd=repo_root, capture_output=True, text=True, timeout=5.0, check=False
        )
        p_st = subprocess.run(
            ["git", "status", "--porcelain"], cwd=repo_root, capture_output=True, text=True, timeout=5.0, check=False
        )
        if p_head.returncode != 0 or p_st.returncode != 0:
            return None, None
        return p_head.stdout.strip() or None, bool(p_st.stdout.strip())
    except Exception:
        return None, None


def is_out_mul_inside_row(obf: str, out_e: str) -> bool:
    try:
        d1, d2, _ = parse_pair(obf, out_e)
    except ParseError:
        return False
    _, ib1, _ = analyze_mul_structure(d1)
    _, ib2, _ = analyze_mul_structure(d2)
    return bool(ib1 or ib2)


# ---------------------------------------------------------------------------
# External Process-Group Hard-Killed SMT Worker (`--internal-smt-worker`)
# ---------------------------------------------------------------------------


def _smt_worker_loop() -> int:
    resource.setrlimit(resource.RLIMIT_AS, (WORKER_RLIMIT_AS_BYTES, WORKER_RLIMIT_AS_BYTES))
    from src.smt import prove_bitwuzla, prove_cvc5, prove_z3

    sys.stdout.write(json.dumps({"ready": True, "pid": os.getpid()}) + "\n")
    sys.stdout.flush()
    done = 0
    while True:
        ln = sys.stdin.readline()
        if not ln:
            break
        req = json.loads(ln)
        t0 = time.perf_counter()
        solver = str(req["solver"])
        obf = str(req["obf"])
        out_e = str(req["out"])
        w = int(req["width"])
        timeout_s = float(req["timeout_s"])
        timeout_ms = max(50, int(round(timeout_s * 1000.0)))
        try:
            d1, d2, _ = parse_pair(obf, out_e)
            if has_negative_const_shift(d1) or has_negative_const_shift(d2):
                payload = {
                    "qid": req["qid"],
                    "solver": solver,
                    "verdict": "UNKNOWN",
                    "reason": "negative_shift",
                    "ms": round((time.perf_counter() - t0) * 1000.0, 3),
                }
            else:
                if solver == "bitwuzla":
                    sr = prove_bitwuzla(d1, d2, w=w, timeout_ms=timeout_ms, config="default")
                elif solver == "z3":
                    sr = prove_z3(d1, d2, w=w, timeout_ms=timeout_ms, config="default")
                elif solver == "cvc5":
                    sr = prove_cvc5(d1, d2, w=w, timeout_ms=timeout_ms, config="default")
                else:
                    raise ValueError(f"Unsupported SMT solver: {solver}")
                verdict = sr.verdict
                reason = sr.reason
                if verdict in ("PROVED_EQUAL", "REFUTED") and sr.elapsed_ms > timeout_s * 1000.0:
                    verdict = "UNKNOWN"
                    reason = "timeout_exceeded"
                payload = {
                    "qid": req["qid"],
                    "solver": solver,
                    "verdict": verdict,
                    "reason": reason,
                    "ms": round(sr.elapsed_ms, 3),
                }
                if verdict == "REFUTED" and sr.counterexample is not None:
                    payload["counterexample"] = sr.counterexample
        except MemoryError:
            sys.stdout.write(json.dumps({"oom": True, "qid": req["qid"], "solver": solver}) + "\n")
            sys.stdout.flush()
            os._exit(0)
        except Exception as exc:
            payload = {
                "qid": req["qid"],
                "solver": solver,
                "verdict": "UNKNOWN",
                "reason": f"smt_error:{type(exc).__name__}",
                "ms": round((time.perf_counter() - t0) * 1000.0, 3),
            }
        done += 1
        recycle = done >= WORKER_RECYCLE_MAX_TASKS
        sys.stdout.write(json.dumps({"recycle": recycle, "res": payload}, separators=(",", ":")) + "\n")
        sys.stdout.flush()
        if recycle:
            break
    return 0


def _classify_unexpected_child_exit(rc: Optional[int]) -> str:
    """Format an unexpected SMT child exit by actual signal or exit code (§3.7)."""
    if rc is None:
        return "child_eof_unknown_status"
    if rc < 0:
        sig_num = -rc
        try:
            sig_name = signal.Signals(sig_num).name
        except ValueError:
            sig_name = f"SIG{sig_num}"
        return f"child_killed_by_signal:{sig_name}({sig_num})"
    return f"child_exited:{rc}"


class _SmtHardKillSlot:
    """External process-group hard-killed SMT opponent worker (`start_new_session=True`, `4 GiB` cap)."""

    def __init__(self, worker_cmd: Optional[List[str]] = None) -> None:
        self._worker_cmd = worker_cmd or [sys.executable, str(Path(__file__).resolve()), "--internal-smt-worker"]
        self.proc: Optional[subprocess.Popen] = None
        self._rx = bytearray()
        self.hard_kills = 0
        self.oom_kills = 0
        self.abnormal_exits = 0
        self._spawn()

    def _spawn(self) -> None:
        self.close()
        env = dict(os.environ)
        env["PYTHONUNBUFFERED"] = "1"
        self.proc = subprocess.Popen(
            self._worker_cmd,
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.DEVNULL,
            bufsize=0,
            env=env,
            start_new_session=True,
        )
        self._rx.clear()
        ln = self._readline(time.perf_counter() + 30.0)
        if not ln:
            self.close()
            raise RuntimeError("SMT worker failed readiness handshake")

    def close(self) -> None:
        if self.proc is not None:
            try:
                os.killpg(self.proc.pid, signal.SIGKILL)
            except Exception:
                pass
            try:
                self.proc.wait(timeout=5.0)
            except Exception:
                pass
            self.proc = None
        self._rx.clear()

    def _readline(self, deadline: float) -> Optional[bytes]:
        assert self.proc is not None and self.proc.stdout is not None
        fd = self.proc.stdout.fileno()
        while True:
            nl = self._rx.find(b"\n")
            if nl != -1:
                out = bytes(self._rx[:nl])
                del self._rx[: nl + 1]
                return out
            rem = deadline - time.perf_counter()
            if rem <= 0:
                return None
            rl, _, _ = select.select([fd], [], [], rem)
            if not rl:
                return None
            chunk = os.read(fd, 65536)
            if not chunk:
                return b""
            self._rx.extend(chunk)

    def run_task(self, req: dict) -> Dict[str, Any]:
        if self.proc is None or self.proc.poll() is not None:
            self._spawn()
        assert self.proc is not None and self.proc.stdin is not None
        timeout_s = float(req["timeout_s"])
        t0 = time.perf_counter()
        raw = (json.dumps(req, separators=(",", ":")) + "\n").encode("utf-8")
        try:
            self.proc.stdin.write(raw)
            self.proc.stdin.flush()
        except (BrokenPipeError, OSError):
            self._spawn()
            assert self.proc is not None and self.proc.stdin is not None
            self.proc.stdin.write(raw)
            self.proc.stdin.flush()

        ln = self._readline(t0 + timeout_s + SMT_HARDKILL_GRACE_S)
        if ln is None:
            self.hard_kills += 1
            self.close()
            return {
                "qid": req["qid"],
                "solver": req["solver"],
                "verdict": "UNKNOWN",
                "reason": "parent_hard_killed",
                "ms": round((time.perf_counter() - t0) * 1000.0, 3),
            }
        if ln == b"":
            rc: Optional[int] = None
            if self.proc is not None:
                try:
                    rc = self.proc.wait(timeout=1.0)
                except subprocess.TimeoutExpired:
                    rc = self.proc.poll()
            reason = _classify_unexpected_child_exit(rc)
            self.abnormal_exits += 1
            self.close()
            return {
                "qid": req["qid"],
                "solver": req["solver"],
                "verdict": "UNKNOWN",
                "reason": reason,
                "ms": round((time.perf_counter() - t0) * 1000.0, 3),
            }
        msg = json.loads(ln.decode("utf-8"))
        if msg.get("oom"):
            self.oom_kills += 1
            self.close()
            return {
                "qid": req["qid"],
                "solver": req["solver"],
                "verdict": "UNKNOWN",
                "reason": "child_oom_killed",
                "ms": round((time.perf_counter() - t0) * 1000.0, 3),
            }
        if msg.get("recycle"):
            self.close()
        return dict(msg["res"])


def run_smt_opponents(
    rows: Sequence[Dict[str, Any]],
    solvers: Sequence[str],
    timeout_s: float,
    workers: int,
    out_jsonl: Path,
    skip_pairs: Optional[Set[Tuple[str, str]]] = None,
) -> Dict[str, Any]:
    tasks = [
        {
            "qid": r["qid"],
            "solver": slv,
            "obf": r["obf"],
            "out": r["out"],
            "width": r["width"],
            "timeout_s": timeout_s,
        }
        for r in rows
        for slv in solvers
        if skip_pairs is None or (r["qid"], slv) not in skip_pairs
    ]
    load_before = load_snapshot_info()
    t0 = time.perf_counter()
    n_w = min(workers, max(1, len(tasks))) if tasks else 0
    slots = [_SmtHardKillSlot() for _ in range(n_w)] if tasks else []
    sq: queue.Queue[_SmtHardKillSlot] = queue.Queue()
    for sl in slots:
        sq.put(sl)

    def _exec(req: dict) -> Dict[str, Any]:
        sl = sq.get()
        try:
            return sl.run_task(req)
        finally:
            sq.put(sl)

    results: List[Dict[str, Any]] = []
    try:
        if tasks:
            with ThreadPoolExecutor(max_workers=n_w) as ex:
                for rec in ex.map(_exec, tasks):
                    results.append(rec)
    finally:
        total_hk = sum(s.hard_kills for s in slots)
        total_oom = sum(s.oom_kills for s in slots)
        total_abn = sum(s.abnormal_exits for s in slots)
        for s in slots:
            s.close()

    wall_s = round(time.perf_counter() - t0, 3)
    load_after = load_snapshot_info()

    out_jsonl.parent.mkdir(parents=True, exist_ok=True)
    out_jsonl.write_text(
        "\n".join(json.dumps(r, separators=(",", ":")) for r in results) + ("\n" if results else ""),
        encoding="utf-8",
    )

    by_qid_obf_h = {r["qid"]: r["obf_hash"] for r in rows}
    by_solver: Dict[str, Any] = {}
    proved_sets: Dict[str, set[str]] = {slv: set() for slv in solvers}
    for slv in solvers:
        sub = [r for r in results if r["solver"] == slv]
        vc = Counter(r["verdict"] for r in sub)
        eq_qids = {r["qid"] for r in sub if r["verdict"] == "PROVED_EQUAL"}
        proved_sets[slv] = eq_qids
        abn_reasons = Counter(
            str(r.get("reason"))
            for r in sub
            if str(r.get("reason") or "").startswith(("child_killed_by_signal:", "child_exited:", "child_eof_"))
        )
        by_solver[slv] = {
            "total": len(sub),
            "skipped_already_solved_10s": sum(
                1 for r in rows if skip_pairs is not None and (r["qid"], slv) in skip_pairs
            ),
            "verdicts": dict(sorted(vc.items())),
            "proved_equal_raw": len(eq_qids),
            "proved_equal_obf_hash_groups": len({by_qid_obf_h[q] for q in eq_qids}),
            "parent_hard_killed": sum(1 for r in sub if r.get("reason") == "parent_hard_killed"),
            "child_oom_killed": sum(1 for r in sub if r.get("reason") == "child_oom_killed"),
            "abnormal_child_exits": sum(abn_reasons.values()),
            "abnormal_exit_reasons": dict(sorted(abn_reasons.items())),
            "ms_percentiles": compute_percentiles([r["ms"] for r in sub]),
        }

    vbs_eq = set().union(*proved_sets.values()) if proved_sets else set()
    return {
        "timeout_s": timeout_s,
        "requested_workers": workers,
        "active_workers": n_w,
        "tasks_executed": len(tasks),
        "wall_s": wall_s,
        "load_start": load_before,
        "load_end": load_after,
        "total_parent_hard_kills": total_hk,
        "total_child_oom_kills": total_oom,
        "total_abnormal_child_exits": total_abn,
        "output_jsonl": str(out_jsonl),
        "output_sha256": sha256_file(out_jsonl),
        "by_solver": by_solver,
        "vbs_proved_equal_raw": len(vbs_eq),
        "vbs_proved_equal_obf_hash_groups": len({by_qid_obf_h[q] for q in vbs_eq}),
        "results": results,
    }


def _build_merged_10s_300s_table(
    all_rows: Sequence[Dict[str, Any]],
    cand_300: Sequence[Dict[str, Any]],
    solvers: Sequence[str],
    smt_10s_by_pair: Dict[Tuple[str, str], Dict[str, Any]],
    smt_300s_by_pair: Dict[Tuple[str, str], Dict[str, Any]],
    ours_run1_map: Dict[str, dict],
) -> Dict[str, Any]:
    """Merge 10s and 300s SMT verdicts into unified comparison tables on `cand_300` and `all_rows` (§3.8)."""

    def _summarize_subset(sub_rows: Sequence[Dict[str, Any]]) -> Dict[str, Any]:
        obf_h_map = {r["qid"]: r["obf_hash"] for r in sub_rows}
        per_solver: Dict[str, Any] = {}
        vbs_10s_eq: Set[str] = set()
        vbs_merged_eq: Set[str] = set()
        for slv in solvers:
            eq_10: Set[str] = set()
            eq_new_300: Set[str] = set()
            eq_merged: Set[str] = set()
            ref_merged = 0
            unk_merged = 0
            for r in sub_rows:
                q = r["qid"]
                r10 = smt_10s_by_pair.get((q, slv))
                r300 = smt_300s_by_pair.get((q, slv))
                v10 = r10["verdict"] if r10 is not None else "UNKNOWN"
                if v10 in ("PROVED_EQUAL", "REFUTED"):
                    v_m = v10
                    if v10 == "PROVED_EQUAL":
                        eq_10.add(q)
                else:
                    v_m = r300["verdict"] if r300 is not None else v10
                    if v_m == "PROVED_EQUAL":
                        eq_new_300.add(q)
                if v_m == "PROVED_EQUAL":
                    eq_merged.add(q)
                elif v_m == "REFUTED":
                    ref_merged += 1
                else:
                    unk_merged += 1
            vbs_10s_eq |= eq_10
            vbs_merged_eq |= eq_merged
            per_solver[slv] = {
                "proved_10s_raw": len(eq_10),
                "newly_proved_300s_raw": len(eq_new_300),
                "merged_proved_equal_raw": len(eq_merged),
                "merged_proved_equal_obf_hash_groups": len({obf_h_map[q] for q in eq_merged}),
                "merged_refuted_raw": ref_merged,
                "merged_unknown_raw": unk_merged,
            }
        ours_eq = {r["qid"] for r in sub_rows if ours_run1_map[r["qid"]]["verdict"] == "PROVED_EQUAL"}
        return {
            "total_rows": len(sub_rows),
            "total_obf_hash_groups": len({r["obf_hash"] for r in sub_rows}),
            "ours_10s_proved_equal_raw": len(ours_eq),
            "ours_10s_proved_equal_obf_hash_groups": len({obf_h_map[q] for q in ours_eq}),
            "by_solver": per_solver,
            "vbs_10s_proved_equal_raw": len(vbs_10s_eq),
            "vbs_10s_proved_equal_obf_hash_groups": len({obf_h_map[q] for q in vbs_10s_eq}),
            "vbs_merged_10s_300s_proved_equal_raw": len(vbs_merged_eq),
            "vbs_merged_10s_300s_proved_equal_obf_hash_groups": len({obf_h_map[q] for q in vbs_merged_eq}),
        }

    return {
        "on_300s_candidate_cohort": _summarize_subset(cand_300),
        "on_full_exam_dataset": _summarize_subset(all_rows),
    }


def run_cli_batch_pass(
    rows: Sequence[Dict[str, Any]],
    out_jsonl: Path,
    certs_gz: Optional[Path],
    workers: int,
    timeout_s: float,
    allow_uncertified: bool = True,
    disable_entry_probes: bool = False,
) -> Tuple[Dict[str, dict], Dict[str, Any]]:
    with tempfile.NamedTemporaryFile("w", suffix=".jsonl", encoding="utf-8", delete=False) as tf:
        in_path = Path(tf.name)
        for r in rows:
            tf.write(
                json.dumps({"qid": r["qid"], "obf": r["obf"], "out": r["out"], "width": r["width"]}, separators=(",", ":"))
                + "\n"
            )

    cmd = [
        sys.executable,
        str(CLI_SCRIPT),
        "batch",
        "--input",
        str(in_path),
        "--output",
        str(out_jsonl),
        "--timeout-s",
        str(timeout_s),
        "--workers",
        str(workers),
    ]
    if certs_gz is not None:
        cmd.extend(["--cert-jsonl-gz", str(certs_gz)])
    if allow_uncertified:
        cmd.append("--allow-uncertified")
    if disable_entry_probes:
        cmd.append("--disable-entry-probes")

    out_jsonl.parent.mkdir(parents=True, exist_ok=True)
    load_before = load_snapshot_info()
    t0 = time.perf_counter()
    try:
        proc = subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True, check=False)
    finally:
        in_path.unlink(missing_ok=True)
    wall_s = round(time.perf_counter() - t0, 3)
    load_after = load_snapshot_info()
    if proc.returncode != 0:
        raise RuntimeError(f"mba_equiv_cli.py batch failed (rc={proc.returncode}): {proc.stderr}")

    by_qid: Dict[str, dict] = {}
    for ln in out_jsonl.read_text(encoding="utf-8").splitlines():
        if ln.strip():
            obj = json.loads(ln)
            by_qid[obj["qid"]] = obj

    meta: Dict[str, Any] = {
        "workers": workers,
        "timeout_s": timeout_s,
        "allow_uncertified": allow_uncertified,
        "disable_entry_probes": disable_entry_probes,
        "wall_s": wall_s,
        "load_start": load_before,
        "load_end": load_after,
        "output_jsonl": str(out_jsonl),
        "output_sha256": sha256_file(out_jsonl),
    }
    if certs_gz is not None and certs_gz.exists():
        meta["certs_gz"] = str(certs_gz)
        meta["certs_gz_sha256"] = sha256_file(certs_gz)
    return by_qid, meta


def dual_verify_and_measure_certs(
    rows: Sequence[Dict[str, Any]],
    cli_by_qid: Dict[str, dict],
    certs_gz: Path,
) -> Dict[str, Any]:
    by_qid = {r["qid"]: r for r in rows}
    line_to_qid: Dict[int, str] = {}
    for qid, crec in cli_by_qid.items():
        if crec.get("verdict") == "PROVED_EQUAL" and crec.get("certified") is True:
            cpath = crec.get("cert_path")
            assert cpath and "#" in cpath, f"Certified row {qid} missing cert_path: {crec}"
            idx_1 = int(cpath.rsplit("#", 1)[1])
            assert idx_1 not in line_to_qid, f"Duplicate cert line {idx_1} for {qid}"
            line_to_qid[idx_1] = qid

    if not line_to_qid:
        raw_cnt = 0
        with gzip.open(certs_gz, "rt", encoding="utf-8") as gf:
            for _ in gf:
                raw_cnt += 1
        assert raw_cnt == 0, f"Expected 0 lines in {certs_gz}, found {raw_cnt}"
        return {
            "total_emitted": 0,
            "py_accepted": 0,
            "py_opt_accepted": 0,
            "mjs_accepted": 0,
            "disagreements_count": 0,
            "rejections_count": 0,
            "cert_bytes_percentiles": compute_percentiles([]),
            "proof_tree_steps_percentiles": compute_percentiles([]),
            "proof_tree_bytes_percentiles": compute_percentiles([]),
            "n1_layered_submodule_bytes_percentiles": compute_percentiles([]),
        }

    cert_bytes_list: List[int] = []
    tree_steps_list: List[int] = []
    tree_bytes_list: List[int] = []
    n1_bytes_list: List[int] = []

    with tempfile.TemporaryDirectory(prefix="exam_dual_ver_") as td:
        td_p = Path(td)
        n_shards = min(8, max(1, (len(line_to_qid) + 127) // 128))
        shard_paths: List[Path] = [td_p / f"dual_shard_{s_idx}.jsonl.gz" for s_idx in range(n_shards)]
        shard_fhs = [gzip.open(sp, "wt", encoding="utf-8", compresslevel=1) for sp in shard_paths]
        shard_counts = [0] * n_shards
        raw_cnt = 0
        try:
            with gzip.open(certs_gz, "rt", encoding="utf-8") as gf:
                for idx_1, raw_ln in enumerate(gf, start=1):
                    raw_cnt = idx_1
                    cjson = raw_ln.rstrip("\r\n")
                    assert idx_1 in line_to_qid, f"Unreferenced cert line #{idx_1} in {certs_gz}"
                    qid = line_to_qid[idx_1]
                    blen = len(cjson.encode("utf-8"))
                    cert_bytes_list.append(blen)
                    cobj = json.loads(cjson)
                    ct = cobj.get("cert_type")
                    if ct == "EQUATIONAL_PROOF_TREE":
                        tree_steps_list.append(len(cobj.get("steps", [])))
                        tree_bytes_list.append(blen)
                    elif ct == "N1_LAYERED_SUBMODULE":
                        n1_bytes_list.append(blen)
                    del cobj
                    src_r = by_qid[qid]
                    s_idx = (idx_1 - 1) % n_shards
                    shard_fhs[s_idx].write(
                        json.dumps(
                            {
                                "id": qid,
                                "obf": src_r["obf"],
                                "out": src_r["out"],
                                "width": src_r["width"],
                                "cert_json": cjson,
                            },
                            separators=(",", ":"),
                        )
                        + "\n"
                    )
                    shard_counts[s_idx] += 1
        finally:
            for fh in shard_fhs:
                fh.close()

        assert raw_cnt == len(line_to_qid), f"Mismatch {len(line_to_qid)} != {raw_cnt}"
        active_shards = [sp for sp, cnt in zip(shard_paths, shard_counts) if cnt > 0]

        def _run_checker_on_shards(cmd_prefix: List[str]) -> Dict[str, bool]:
            def _one(sp: Path) -> Dict[str, bool]:
                p = subprocess.run([*cmd_prefix, "--batch-jsonl", str(sp)], capture_output=True, text=True, check=True)
                return {x["id"]: x["ok"] for x in (json.loads(ln) for ln in p.stdout.splitlines() if ln.strip())}

            merged: Dict[str, bool] = {}
            with ThreadPoolExecutor(max_workers=len(active_shards)) as ex:
                for part in ex.map(_one, active_shards):
                    merged.update(part)
            return merged

        r_py = _run_checker_on_shards([sys.executable, str(PY_CHECKER)])
        r_pyo = _run_checker_on_shards([sys.executable, "-O", str(PY_CHECKER)])
        r_mjs = _run_checker_on_shards([NODE_BIN, str(MJS_CHECKER)])

    disagreements = [k for k in r_py if not (r_py[k] == r_pyo.get(k) == r_mjs.get(k))]
    rejections = [k for k in r_py if not (r_py[k] and r_pyo[k] and r_mjs[k])]
    return {
        "total_emitted": len(line_to_qid),
        "py_accepted": sum(1 for v in r_py.values() if v),
        "py_opt_accepted": sum(1 for v in r_pyo.values() if v),
        "mjs_accepted": sum(1 for v in r_mjs.values() if v),
        "disagreements_count": len(disagreements),
        "rejections_count": len(rejections),
        "disagreements": disagreements,
        "rejections": rejections,
        "cert_bytes_percentiles": compute_percentiles(cert_bytes_list),
        "proof_tree_steps_percentiles": compute_percentiles(tree_steps_list),
        "proof_tree_bytes_percentiles": compute_percentiles(tree_bytes_list),
        "n1_layered_submodule_bytes_percentiles": compute_percentiles(n1_bytes_list),
    }


# ---------------------------------------------------------------------------
# Width-Parametric, Self-Contained Non-Equal Mutation Generator (§3.3-3.4)
# ---------------------------------------------------------------------------

_FAST_INT_RE = _re.compile(r"(?<![A-Za-z0-9_])(0[xX][0-9a-fA-F]+|[0-9]+)(?![A-Za-z0-9_])")
_FAST_OP_RE = _re.compile(r"(?<![*<>/])[+\-&|^](?![*<>/])")
_FAST_ID_RE = _re.compile(r"\b([A-Za-z_][A-Za-z0-9_]*)\b")


def _get_probes_mut_64(nv: int) -> np.ndarray:
    k = max(nv, 1)
    arr = _MUT_PROBE_CACHE_64.get(k)
    if arr is None:
        arr = make_structured_and_random_probes64(k, n_random=512, seed=20261213 + k)
        _MUT_PROBE_CACHE_64[k] = arr
    return arr


def _bitflip_Pool_for_width(width: int, has_const: bool) -> List[int]:
    if width == 64:
        return [0, 1, 2, 7, 15, 31, 62, 63] if has_const else [0, 1, 31, 63]
    if has_const:
        raw = [0, 1, 2, 7, 15, 31, 62, 63, width // 4, width // 2, max(0, width - 2), width - 1]
    else:
        raw = [0, 1, width // 2, width - 1]
    out: List[int] = []
    for b in raw:
        if 0 <= b < width and b not in out:
            out.append(b)
    return out or [0]


def _delta_pool_for_width(width: int) -> List[int]:
    if width == 64:
        return [1, 2, 3, 1 << 32, 1 << 63]
    mask = (1 << width) - 1
    raw = [1, 2, 3, 1 << (width // 2), 1 << (width - 1)]
    out: List[int] = []
    for d in raw:
        dm = d & mask
        if dm != 0 and dm not in out:
            out.append(dm)
    return out or [1]


def _highbit_perturb_for_width(expr: str, v0: str, width: int, rng: random.Random) -> str:
    hb = 1 << (width - 1)
    hb2 = 1 << max(0, width - 2)
    return rng.choice(
        [
            f"({expr}) + ({hb2} * {v0} * ({v0} - 1))",
            f"({expr}) + ({hb} * {v0})",
            f"({expr}) + {hb}",
        ]
    )


def _collect_mutable_sites(tree: ast.AST) -> Tuple[List[ast.Constant], List[ast.BinOp], List[ast.Name]]:
    consts: List[ast.Constant] = []
    binops: List[ast.BinOp] = []
    names: List[ast.Name] = []

    def walk(node: ast.AST, in_exp_or_shift_rhs: bool = False) -> None:
        if isinstance(node, ast.Constant) and type(node.value) is int and not in_exp_or_shift_rhs:
            consts.append(node)
            return
        if isinstance(node, ast.Name) and not in_exp_or_shift_rhs:
            names.append(node)
            return
        if isinstance(node, ast.BinOp):
            if isinstance(node.op, (ast.Add, ast.Sub, ast.BitAnd, ast.BitOr, ast.BitXor)):
                binops.append(node)
            walk(node.left, in_exp_or_shift_rhs)
            rhs_locked = in_exp_or_shift_rhs or isinstance(node.op, (ast.Pow, ast.LShift, ast.RShift))
            walk(node.right, rhs_locked)
            return
        for ch in ast.iter_child_nodes(node):
            walk(ch, in_exp_or_shift_rhs)

    walk(tree)
    return consts, binops, names


_EXAM_AST_CACHE: Tuple[Optional[str], Optional[ast.Expression], List[ast.Constant], List[ast.BinOp], List[ast.Name]] = (
    None,
    None,
    [],
    [],
    [],
)


def _mutate_expr_kind_for_width(
    expr: str,
    var_names: List[str],
    width: int,
    kind: str,
    rng: random.Random,
) -> Optional[str]:
    """AST-based width-parametric expression mutator (`1 <= width <= 4096`)."""
    global _EXAM_AST_CACHE
    v0 = var_names[0] if var_names else "x"
    mask_w = (1 << width) - 1
    if kind == "highbit_poly_perturb":
        return _highbit_perturb_for_width(expr, v0, width, rng)

    if _EXAM_AST_CACHE[0] == expr:
        _, tree, consts, binops, names = _EXAM_AST_CACHE
    else:
        try:
            tree = ast.parse(expr, mode="eval")
        except (SyntaxError, RecursionError, MemoryError):
            _EXAM_AST_CACHE = (expr, None, [], [], [])
            return None
        consts, binops, names = _collect_mutable_sites(tree)
        _EXAM_AST_CACHE = (expr, tree, consts, binops, names)
    if tree is None:
        return None

    if kind == "const_bitflip":
        if consts:
            node = rng.choice(consts)
            bit = rng.choice(_bitflip_Pool_for_width(width, True))
            old_v = node.value
            try:
                node.value = (int(old_v) ^ (1 << bit)) & mask_w
                return ast.unparse(tree)
            finally:
                node.value = old_v
        bit = rng.choice(_bitflip_Pool_for_width(width, False))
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
            delta = rng.choice(_delta_pool_for_width(width))
            sign = rng.choice([1, -1])
            old_v = node.value
            try:
                node.value = (int(old_v) + sign * delta) & mask_w
                return ast.unparse(tree)
            finally:
                node.value = old_v
        small_adds = [c for c in (1, 3, 5) if (c & mask_w) != 0] or [1]
        return f"({expr}) + {rng.choice(small_adds) & mask_w}"

    if kind == "var_or_not_mut":
        if names and len(var_names) >= 2:
            node = rng.choice(names)
            others = [nm for nm in var_names if nm != node.id]
            if others:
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


def _fast_span_mutate_large_expr(
    expr: str,
    var_names: List[str],
    width: int,
    kind: str,
    rng: random.Random,
) -> Optional[str]:
    """O(len(expr)) width-parametric token-span mutator for large/deeply-nested expressions (§3.3)."""
    v0 = var_names[0] if var_names else "x"
    mask_w = (1 << width) - 1
    if kind == "highbit_poly_perturb":
        return _highbit_perturb_for_width(expr, v0, width, rng)
    if kind in ("const_bitflip", "coeff_delta"):
        ms = [
            m
            for m in _FAST_INT_RE.finditer(expr)
            if expr[max(0, m.start() - 4) : m.start()].rstrip()[-2:] not in ("**", "<<", ">>")
        ]
        if ms:
            m = rng.choice(ms)
            raw = m.group(1)
            val = int(raw, 16) if raw.lower().startswith("0x") else int(raw, 10)
            if kind == "const_bitflip":
                bit = rng.choice(_bitflip_Pool_for_width(width, True))
                nval = (val ^ (1 << bit)) & mask_w
            else:
                delta = rng.choice(_delta_pool_for_width(width))
                nval = (val + rng.choice([1, -1]) * delta) & mask_w
            return f"{expr[:m.start()]}({nval}){expr[m.end():]}"
        bit = rng.choice(_bitflip_Pool_for_width(width, False))
        return f"({expr}) + {1 << bit}"
    if kind == "op_swap":
        ms = list(_FAST_OP_RE.finditer(expr))
        if ms:
            m = rng.choice(ms)
            ch = m.group(0)
            rep_map = {
                "+": "-",
                "-": "+",
                "&": rng.choice(["|", "^"]),
                "|": rng.choice(["&", "^"]),
                "^": rng.choice(["&", "|"]),
            }
            return f"{expr[:m.start()]}{rep_map[ch]}{expr[m.end():]}"
        return f"({expr}) + ({v0} * {v0}) + 1"
    if kind == "var_or_not_mut":
        vset = set(var_names)
        ms = [m for m in _FAST_ID_RE.finditer(expr) if m.group(1) in vset]
        if ms:
            m = rng.choice(ms)
            cur = m.group(1)
            if len(var_names) >= 2:
                rep = rng.choice([nm for nm in var_names if nm != cur])
            else:
                rep = f"(~{cur})"
            return f"{expr[:m.start()]}{rep}{expr[m.end():]}"
        return f"({expr}) + {v0}"
    return None


def _build_fallback_candidates_for_width(obf: str, var_names: Sequence[str], width: int) -> List[str]:
    """Generate distinct width-valid fallback candidates covering small widths `1 <= w <= 4096` (§3.3)."""
    mask_w = (1 << width) - 1
    deltas: List[int] = []
    if width == 64:
        pref_shifts = [0, 1, 7, 63, 2, 3, 15, 31]
    else:
        pref_shifts = list(range(min(width, 64))) + ([width - 1] if width > 64 else [])
    for b in pref_shifts:
        if 0 <= b < width:
            d = (1 << b) & mask_w
            if d != 0 and d not in deltas:
                deltas.append(d)
    max_small = min(mask_w, 31)
    for c in range(1, max_small + 1):
        if c not in deltas:
            deltas.append(c)

    cands: List[str] = [f"({obf}) + {d}" for d in deltas]
    cands.append(f"~({obf})")
    cands.append(f"({obf}) ^ 1")
    for vn in var_names[:3]:
        cands.append(f"({obf}) + {vn}")
        cands.append(f"({obf}) ^ {vn}")
        cands.append(f"(({obf}) ^ {vn}) + 1")
    return cands


def _check_arb_width_cand(cand_s: str, out_e: str, width: int, seed_val: int) -> Optional[Dict[str, int]]:
    """Confirm `cand_s != out_e` at arbitrary `1 <= width <= 4096` with `ParseError` safety (§3.3)."""
    try:
        dc, do, nms = parse_pair(cand_s, out_e)
    except ParseError:
        return None
    if has_negative_const_shift(dc) or has_negative_const_shift(do):
        return None
    if width <= 64:
        return find_counterexample_probes(dc, do, nms, w=width, max_probes=4096, seed=seed_val)
    try:
        ok_eq, _npts, cex_w = check_pair_independent(cand_s, out_e, width=width, n_random=1024, seed=seed_val)
    except Exception:
        return None
    if ok_eq or cex_w is None:
        return None
    return confirm_counterexample(dc, do, nms, cex_w, width)


def generate_and_save_exam_mutations(
    rows: Sequence[Dict[str, Any]],
    out_gz: Path,
    base_per_row: int = 1,
    omi_extra_per_row: int = 4,
    seed: int = 20261213,
) -> Tuple[List[Dict[str, Any]], Dict[str, Any]]:
    rng = random.Random(seed)
    mut_rows: List[Dict[str, Any]] = []
    stats: Counter[str] = Counter()
    by_width: Counter[int] = Counter()
    by_kind: Counter[str] = Counter()
    skipped_parse_qids: List[str] = []
    skipped_neg_shift_qids: List[str] = []
    failed_slots: List[Dict[str, Any]] = []

    for r in rows:
        obf, out_e, w = r["obf"], r["out"], int(r["width"])
        try:
            d1, d2, vnames = parse_pair(obf, out_e)
        except ParseError as exc:
            stats["skipped_parse_error"] += 1
            skipped_parse_qids.append(r["qid"])
            failed_slots.append({"qid": r["qid"], "mut_slot": None, "width": w, "reason": f"source_parse_error:{exc}"})
            continue
        if has_negative_const_shift(d1) or has_negative_const_shift(d2):
            stats["skipped_negative_shift"] += 1
            skipped_neg_shift_qids.append(r["qid"])
            failed_slots.append({"qid": r["qid"], "mut_slot": None, "width": w, "reason": "source_negative_shift"})
            continue

        is_omi = r.get("baseline_route") == "OUT_MUL_INSIDE" or bool(
            analyze_mul_structure(d1)[1] or analyze_mul_structure(d2)[1]
        )
        n_target = base_per_row + (omi_extra_per_row if is_omi else 0)
        seen: set[str] = set()
        use_fast_span = len(obf) > 4096

        # Precompute target output vector once per row when w == 64
        X64 = _get_probes_mut_64(len(vnames)) if w == 64 else None
        env64 = {nm: X64[j] for j, nm in enumerate(vnames)} if (w == 64 and X64 is not None) else None
        n_pts64 = int(X64.shape[1]) if X64 is not None else 0
        with np.errstate(over="ignore"):
            try:
                out_nodes64 = _parse_flat_nodes(out_e)[0] if w == 64 else None
                y_out64 = (
                    _eval_flat_u64(out_nodes64, env64, n_pts64)
                    if (w == 64 and out_nodes64 is not None and env64 is not None)
                    else None
                )
            except Exception:
                out_nodes64 = None
                y_out64 = None

        def _check_w64_cand(cand_s: str, seed_val: int) -> Optional[Dict[str, int]]:
            if X64 is None or env64 is None or y_out64 is None or out_nodes64 is None:
                return _check_arb_width_cand(cand_s, out_e, 64, seed_val)
            try:
                with np.errstate(over="ignore"):
                    cnodes, cvars = _parse_flat_nodes(cand_s)
                    if not set(cvars).issubset(env64.keys()):
                        all_v = sorted(set(vnames) | set(cvars))
                        X_ext = _get_probes_mut_64(len(all_v))
                        env_ext = {nm: X_ext[j] for j, nm in enumerate(all_v)}
                        n_ext = int(X_ext.shape[1])
                        yc = _eval_flat_u64(cnodes, env_ext, n_ext)
                        yo = _eval_flat_u64(out_nodes64, env_ext, n_ext)
                        df = np.flatnonzero(yc != yo)
                        if df.size == 0:
                            return None
                        ix = int(df[0])
                        return {nm: int(X_ext[j, ix]) for j, nm in enumerate(all_v)}
                    yc = _eval_flat_u64(cnodes, env64, n_pts64)
                    df = np.flatnonzero(yc != y_out64)
                    if df.size == 0:
                        return None
                    ix = int(df[0])
                    return {nm: int(X64[j, ix]) for j, nm in enumerate(vnames)}
            except Exception:
                return None

        fallback_cands: Optional[List[str]] = None
        for m_idx in range(n_target):
            primary_kind = MUT_KINDS[(len(mut_rows) + m_idx) % len(MUT_KINDS)]
            chosen: Optional[Tuple[str, str, Dict[str, int]]] = None
            for attempt in range(12):
                uk = primary_kind if attempt < 8 else MUT_KINDS[(m_idx + attempt) % len(MUT_KINDS)]
                cand = (
                    _fast_span_mutate_large_expr(obf, vnames, w, uk, rng)
                    if use_fast_span
                    else (
                        _mutate_expr_kind_for_width(obf, vnames, w, uk, rng)
                        or _fast_span_mutate_large_expr(obf, vnames, w, uk, rng)
                    )
                )
                if not cand or cand in seen or cand == obf or cand == out_e:
                    continue
                wdict = (
                    _check_w64_cand(cand, seed + m_idx * 17 + attempt)
                    if w == 64
                    else _check_arb_width_cand(cand, out_e, w, seed + m_idx * 17 + attempt)
                )
                if wdict is not None:
                    chosen = (uk, cand, wdict)
                    seen.add(cand)
                    break

            if chosen is None:
                if fallback_cands is None:
                    fallback_cands = _build_fallback_candidates_for_width(obf, vnames, w)
                for fb_idx, cand in enumerate(fallback_cands):
                    if cand in seen or cand == obf or cand == out_e:
                        continue
                    wdict = (
                        _check_w64_cand(cand, seed + 1000 + fb_idx)
                        if w == 64
                        else _check_arb_width_cand(cand, out_e, w, seed + 1000 + fb_idx)
                    )
                    if wdict is not None:
                        chosen = ("fallback_const_add", cand, wdict)
                        seen.add(cand)
                        stats["fallback_used_count"] += 1
                        break

            if chosen is None:
                stats["generation_failures_count"] += 1
                failed_slots.append(
                    {
                        "qid": r["qid"],
                        "mut_slot": m_idx,
                        "width": w,
                        "reason": "no_confirmed_nonequal_candidate_found",
                    }
                )
                continue

            stats["confirmed_nonequal"] += 1
            if is_omi:
                stats["omi_mutations"] += 1
            by_width[w] += 1
            by_kind[chosen[0]] += 1
            mut_rows.append(
                {
                    "qid": f"{r['qid']}__mut{m_idx}",
                    "src_qid": r["qid"],
                    "mut_slot": m_idx,
                    "mut_kind": chosen[0],
                    "obf": chosen[1],
                    "out": out_e,
                    "width": w,
                    "witness": chosen[2],
                }
            )

    out_gz.parent.mkdir(parents=True, exist_ok=True)
    with out_gz.open("wb") as raw_fh:
        with gzip.GzipFile(filename="", mode="wb", fileobj=raw_fh, compresslevel=6, mtime=0) as gz:
            for mr in mut_rows:
                gz.write((json.dumps(mr, separators=(",", ":")) + "\n").encode("utf-8"))

    meta = {
        "seed": seed,
        "base_per_row": base_per_row,
        "omi_extra_per_row": omi_extra_per_row,
        "total_mutations": len(mut_rows),
        "omi_mutations": int(stats["omi_mutations"]),
        "mutations_by_width": {str(k): int(v) for k, v in sorted(by_width.items())},
        "mutations_by_kind": {k: int(v) for k, v in sorted(by_kind.items())},
        "fallback_used_count": int(stats["fallback_used_count"]),
        "skipped_parse_error": int(stats["skipped_parse_error"]),
        "skipped_parse_error_qids": skipped_parse_qids,
        "skipped_negative_shift": int(stats["skipped_negative_shift"]),
        "skipped_negative_shift_qids": skipped_neg_shift_qids,
        "generation_failures_count": len(failed_slots),
        "generation_failures": failed_slots,
        "mutations_gz": str(out_gz),
        "mutations_gz_sha256": sha256_file(out_gz),
    }
    return mut_rows, meta


def run_exam(args: argparse.Namespace) -> Dict[str, Any]:
    if args.workers < 1:
        raise ValueError(f"--workers must be >= 1 (got {args.workers})")
    if args.workers > 8 and not args.allow_gt8_workers:
        raise ValueError(f"--workers must be <= 8 for timed runs (got {args.workers}; pass --allow-gt8-workers to override)")

    smt_workers = args.workers if args.smt_workers is None else int(args.smt_workers)
    if smt_workers < 1:
        raise ValueError(f"--smt-workers must be >= 1 (got {smt_workers})")
    if smt_workers > 8 and not args.allow_gt8_workers:
        raise ValueError(
            f"--smt-workers must be <= 8 for timed runs (got {smt_workers}; pass --allow-gt8-workers to override)"
        )

    # Pre-exam check 1: Host 1m load gate (`MAX_EXAM_START_LOAD_1M = 2.0`)
    exam_load_start = load_snapshot_info()
    if exam_load_start["load_1m"] > MAX_EXAM_START_LOAD_1M and not args.ignore_load_gate:
        raise RuntimeError(
            f"Refusing to start exam: 1m loadavg {exam_load_start['load_1m']:.3f} > "
            f"MAX_EXAM_START_LOAD_1M ({MAX_EXAM_START_LOAD_1M:.1f}); wait for idle host or pass --ignore-load-gate"
        )

    # Pre-exam check 2: Freeze manifest disk hash verification
    manifest_arg = Path(args.freeze_manifest)
    manifest_path = manifest_arg if manifest_arg.is_absolute() else (ROOT / manifest_arg)
    manifest_meta = verify_freeze_manifest(manifest_path, repo_root=ROOT)

    # Pre-exam check 3: Full-file strict input validation (before creating outputs or running anything)
    in_path = Path(args.input)
    rows, input_validation_meta = validate_and_load_exam_rows(in_path, default_width=args.default_width)

    t_exam0 = time.perf_counter()
    out_dir = Path(args.out_dir)
    out_dir.mkdir(parents=True, exist_ok=True)

    git_head, git_dirty = get_git_metadata_optional(ROOT)
    by_qid = {r["qid"]: r for r in rows}
    all_groups = {r["obf_hash"] for r in rows}

    # 1. Primary CLI Run 1
    run1_map, run1_meta = run_cli_batch_pass(
        rows,
        out_dir / "cli_run1.jsonl",
        out_dir / "certs_run1.jsonl.gz",
        workers=args.workers,
        timeout_s=args.timeout_s,
        allow_uncertified=True,
    )
    cert_missing_rows = [q for q, c in run1_map.items() if str(c.get("reason") or "").startswith("cert_missing:")]
    dual_ver = dual_verify_and_measure_certs(rows, run1_map, out_dir / "certs_run1.jsonl.gz")
    if dual_ver["disagreements_count"] > 0 or dual_ver["rejections_count"] > 0:
        raise RuntimeError(f"STOP CONDITION: dual checker failure in exam run: {dual_ver}")

    # 2. Table C: 3-pass critical subset (`stage == "A4X"`, `verdict == "UNKNOWN"`, `ms > 5000`, or `baseline_stage == "A4X"`)
    crit_rows = [
        r
        for r in rows
        if run1_map[r["qid"]].get("stage") == "A4X"
        or run1_map[r["qid"]].get("verdict") == "UNKNOWN"
        or float(run1_map[r["qid"]].get("ms", 0.0)) > 5000.0
        or r.get("baseline_stage") == "A4X"
    ]
    run2_map, run2_meta = (
        run_cli_batch_pass(crit_rows, out_dir / "table_c_run2.jsonl", None, args.workers, args.timeout_s, True)
        if crit_rows
        else ({}, {"workers": args.workers, "empty": True})
    )
    run3_map, run3_meta = (
        run_cli_batch_pass(crit_rows, out_dir / "table_c_run3.jsonl", None, args.workers, args.timeout_s, True)
        if crit_rows
        else ({}, {"workers": args.workers, "empty": True})
    )

    inconsistent_crit: List[Dict[str, Any]] = []
    p1_eq = p2_eq = p3_eq = all3_eq = any1_eq = 0
    for r in crit_rows:
        q = r["qid"]
        v1 = run1_map[q]["verdict"] == "PROVED_EQUAL"
        v2 = run2_map[q]["verdict"] == "PROVED_EQUAL"
        v3 = run3_map[q]["verdict"] == "PROVED_EQUAL"
        p1_eq += int(v1)
        p2_eq += int(v2)
        p3_eq += int(v3)
        all3_eq += int(v1 and v2 and v3)
        any1_eq += int(v1 or v2 or v3)
        if not (v1 == v2 == v3):
            inconsistent_crit.append(
                {
                    "qid": q,
                    "pass1": {"verdict": run1_map[q]["verdict"], "stage": run1_map[q]["stage"], "ms": run1_map[q]["ms"]},
                    "pass2": {"verdict": run2_map[q]["verdict"], "stage": run2_map[q]["stage"], "ms": run2_map[q]["ms"]},
                    "pass3": {"verdict": run3_map[q]["verdict"], "stage": run3_map[q]["stage"], "ms": run3_map[q]["ms"]},
                }
            )

    crit_qid_set = {r["qid"] for r in crit_rows}
    conservative_eq_qids = {
        r["qid"]
        for r in rows
        if (
            (run1_map[r["qid"]]["verdict"] == "PROVED_EQUAL")
            and (
                r["qid"] not in crit_qid_set
                or (run2_map[r["qid"]]["verdict"] == "PROVED_EQUAL" and run3_map[r["qid"]]["verdict"] == "PROVED_EQUAL")
            )
        )
    }
    certified_eq_qids = {
        r["qid"] for r in rows if run1_map[r["qid"]]["verdict"] == "PROVED_EQUAL" and run1_map[r["qid"]].get("certified") is True
    }
    conservative_cert_qids = certified_eq_qids & conservative_eq_qids

    # 3. Default-mode safety gate on Run-1 A4X rows
    a4x_rows = [r for r in rows if run1_map[r["qid"]].get("stage") == "A4X"]
    def_gate_uncert_eq = 0
    if a4x_rows:
        def_map, _ = run_cli_batch_pass(
            a4x_rows, out_dir / "default_mode_gate.jsonl", None, args.workers, args.timeout_s, allow_uncertified=False
        )
        def_gate_uncert_eq = sum(
            1 for c in def_map.values() if c["verdict"] == "PROVED_EQUAL" and c.get("certified") is not True
        )
        if def_gate_uncert_eq != 0:
            raise RuntimeError(f"STOP CONDITION #6: default mode leaked {def_gate_uncert_eq} uncertified PROVED_EQUAL rows")

    # 4. Zero-import independent reference evaluation (`>= 1,000` random + corners) on all Run-1 `PROVED_EQUAL` rows
    indep_seed = int(args.seed)
    indep_mismatches: List[Dict[str, Any]] = []
    indep_checked = 0
    indep_points_total = 0
    for r in rows:
        if run1_map[r["qid"]]["verdict"] == "PROVED_EQUAL":
            ok_eval, n_pts, cex_eval = check_pair_independent(
                r["obf"], r["out"], width=r["width"], n_random=1024, seed=indep_seed + indep_checked
            )
            indep_checked += 1
            indep_points_total += n_pts
            if not ok_eval:
                indep_mismatches.append({"qid": r["qid"], "cex": cex_eval})
    if indep_mismatches:
        raise RuntimeError(
            f"STOP CONDITION #1: independent evaluator found {len(indep_mismatches)} unequal PROVED_EQUAL rows: {indep_mismatches[:3]}"
        )

    # 5. Mutations: generate, persist `.jsonl.gz`, and evaluate (normal + default no-probes pass)
    mut_summary: Optional[Dict[str, Any]] = None
    if not args.skip_mutations:
        mut_rows, mut_meta = generate_and_save_exam_mutations(
            rows,
            out_dir / "mutations.jsonl.gz",
            base_per_row=args.mutations_per_row,
            omi_extra_per_row=args.omi_extra_mutations,
            seed=args.seed,
        )
        if mut_rows:
            mut_res_norm, mut_run_meta = run_cli_batch_pass(
                mut_rows,
                out_dir / "mutations_cli_normal.jsonl",
                None,
                workers=args.workers,
                timeout_s=args.timeout_s,
                allow_uncertified=True,
                disable_entry_probes=False,
            )
        else:
            mut_res_norm, mut_run_meta = {}, {"workers": args.workers, "empty": True}
        false_eq_norm = [q for q, c in mut_res_norm.items() if c["verdict"] == "PROVED_EQUAL"]
        if false_eq_norm:
            raise RuntimeError(f"STOP CONDITION #1: {len(false_eq_norm)} FALSE EQUALS on mutations (normal): {false_eq_norm[:5]}")
        mut_summary = {
            **mut_meta,
            "skip_mutations_no_probes": bool(args.skip_mutations_no_probes),
            "normal_pass": {
                **mut_run_meta,
                "verdicts": dict(sorted(Counter(c["verdict"] for c in mut_res_norm.values()).items())),
                "false_equals": len(false_eq_norm),
            },
        }
        if not args.skip_mutations_no_probes:
            if mut_rows:
                mut_res_np, mut_np_meta = run_cli_batch_pass(
                    mut_rows,
                    out_dir / "mutations_cli_no_probes.jsonl",
                    None,
                    workers=args.workers,
                    timeout_s=args.timeout_s,
                    allow_uncertified=True,
                    disable_entry_probes=True,
                )
            else:
                mut_res_np, mut_np_meta = {}, {"workers": args.workers, "empty": True}
            false_eq_np = [q for q, c in mut_res_np.items() if c["verdict"] == "PROVED_EQUAL"]
            if false_eq_np:
                raise RuntimeError(
                    f"STOP CONDITION #1: {len(false_eq_np)} FALSE EQUALS on mutations (no-probes): {false_eq_np[:5]}"
                )
            mut_summary["no_entry_probes_pass"] = {
                **mut_np_meta,
                "verdicts": dict(sorted(Counter(c["verdict"] for c in mut_res_np.values()).items())),
                "false_equals": len(false_eq_np),
            }

    # 6. External Process-Group Hard-Killed SMT Opponents (`10s` + optional `300s`)
    smt_solvers = [s.strip() for s in args.smt_solvers.split(",") if s.strip()]
    smt_10s_summary: Optional[Dict[str, Any]] = None
    smt_300s_summary: Optional[Dict[str, Any]] = None
    smt_contradictions: List[Dict[str, Any]] = []

    if smt_solvers:
        smt_10s = run_smt_opponents(rows, smt_solvers, args.smt_timeout_s, smt_workers, out_dir / "smt_10s.jsonl")
        for srec in smt_10s["results"]:
            ours_v = run1_map[srec["qid"]]["verdict"]
            sv = srec["verdict"]
            if (ours_v == "PROVED_EQUAL" and sv == "REFUTED") or (ours_v == "REFUTED" and sv == "PROVED_EQUAL"):
                smt_contradictions.append({"qid": srec["qid"], "ours": ours_v, "solver": srec["solver"], "smt": sv})
        if smt_contradictions:
            raise RuntimeError(f"STOP CONDITION #1: Verdict contradiction vs SMT: {smt_contradictions[:5]}")
        smt_10s_results = smt_10s.pop("results")
        smt_10s_summary = smt_10s

        if args.smt_300s_mode != "none":
            smt_10s_by_pair: Dict[Tuple[str, str], Dict[str, Any]] = {
                (sr["qid"], sr["solver"]): sr for sr in smt_10s_results
            }
            solved_10s_pairs: Set[Tuple[str, str]] = {
                pair_k for pair_k, sr in smt_10s_by_pair.items() if sr["verdict"] in ("PROVED_EQUAL", "REFUTED")
            }
            solved_10s_all = {q for q in by_qid if all((q, slv) in solved_10s_pairs for slv in smt_solvers)}

            if args.smt_300s_mode == "all":
                cand_300 = list(rows)
                skip_for_300: Optional[Set[Tuple[str, str]]] = None
            elif args.smt_300s_mode == "unsolved":
                cand_300 = [r for r in rows if r["qid"] not in solved_10s_all]
                skip_for_300 = solved_10s_pairs
            else:  # "sample"
                unsolved = [r for r in rows if r["qid"] not in solved_10s_all]
                rng300 = random.Random(args.seed + 300)
                if len(unsolved) > args.smt_300s_sample_cap:
                    cand_300 = rng300.sample(unsolved, args.smt_300s_sample_cap)
                else:
                    cand_300 = unsolved
                skip_for_300 = solved_10s_pairs

            smt_300 = run_smt_opponents(
                cand_300,
                smt_solvers,
                args.smt_300s_timeout_s,
                smt_workers,
                out_dir / "smt_300s.jsonl",
                skip_pairs=skip_for_300,
            )
            for srec in smt_300["results"]:
                ours_v = run1_map[srec["qid"]]["verdict"]
                sv = srec["verdict"]
                if (ours_v == "PROVED_EQUAL" and sv == "REFUTED") or (ours_v == "REFUTED" and sv == "PROVED_EQUAL"):
                    smt_contradictions.append({"qid": srec["qid"], "ours": ours_v, "solver": srec["solver"], "smt_300s": sv})
                r10_prev = smt_10s_by_pair.get((srec["qid"], srec["solver"]))
                if r10_prev is not None:
                    v10_prev = r10_prev["verdict"]
                    if (v10_prev == "PROVED_EQUAL" and sv == "REFUTED") or (v10_prev == "REFUTED" and sv == "PROVED_EQUAL"):
                        smt_contradictions.append(
                            {"qid": srec["qid"], "solver": srec["solver"], "smt_10s": v10_prev, "smt_300s": sv}
                        )
            if smt_contradictions:
                raise RuntimeError(f"STOP CONDITION #1: Verdict contradiction vs 300s SMT: {smt_contradictions[:5]}")
            smt_300_results = smt_300.pop("results")
            smt_300_by_pair = {(sr["qid"], sr["solver"]): sr for sr in smt_300_results}
            merged_table = _build_merged_10s_300s_table(
                rows, cand_300, smt_solvers, smt_10s_by_pair, smt_300_by_pair, run1_map
            )
            smt_300s_summary = {
                "mode": args.smt_300s_mode,
                "candidate_rows_selected": len(cand_300),
                **smt_300,
                "merged_10s_plus_300s": merged_table,
            }

    stage_counts = Counter(c["stage"] for c in run1_map.values() if c["verdict"] == "PROVED_EQUAL")
    verdict_counts = Counter(c["verdict"] for c in run1_map.values())
    over_budget_wall = [
        q
        for q, c in run1_map.items()
        if c["verdict"] == "PROVED_EQUAL" and float(c.get("total_wall_ms", 0.0)) > args.timeout_s * 1000.0
    ]
    exam_load_end = load_snapshot_info()

    summary = {
        "harness": "scripts/run_08b_exam.py",
        "cli_args": dict(vars(args)),
        "git_head": git_head,
        "git_dirty": git_dirty,
        **manifest_meta,
        "worker_configuration": {
            "workers": args.workers,
            "smt_workers": smt_workers,
            "allow_gt8_workers": bool(args.allow_gt8_workers),
        },
        "load_gate": {
            "max_exam_start_load_1m": MAX_EXAM_START_LOAD_1M,
            "ignore_load_gate": bool(args.ignore_load_gate),
            "load_start": exam_load_start,
            "load_end": exam_load_end,
        },
        "skip_mutations_no_probes": bool(args.skip_mutations_no_probes),
        "input_path": str(in_path),
        "input_sha256": sha256_file(in_path),
        "input_validation": input_validation_meta,
        "total_rows": len(rows),
        "total_obf_hash_groups": len(all_groups),
        "wall_elapsed_s": round(time.perf_counter() - t_exam0, 3),
        "run1_meta": run1_meta,
        "run1_verdicts": dict(sorted(verdict_counts.items())),
        "run1_proved_by_stage": dict(sorted(stage_counts.items())),
        "headline_results": {
            "run1_proved_equal_raw": sum(1 for c in run1_map.values() if c["verdict"] == "PROVED_EQUAL"),
            "run1_certified_raw": len(certified_eq_qids),
            "conservative_all3_proved_equal_raw": len(conservative_eq_qids),
            "conservative_all3_proved_equal_obf_hash_groups": len({by_qid[q]["obf_hash"] for q in conservative_eq_qids}),
            "conservative_all3_certified_raw": len(conservative_cert_qids),
            "conservative_all3_certified_obf_hash_groups": len({by_qid[q]["obf_hash"] for q in conservative_cert_qids}),
            "cert_missing_count": len(cert_missing_rows),
            "proved_with_total_wall_ms_gt_timeout_count": len(over_budget_wall),
            "proved_with_total_wall_ms_gt_timeout_qids": over_budget_wall,
        },
        "table_c_three_passes": {
            "critical_rows_count": len(crit_rows),
            "run2_meta": run2_meta,
            "run3_meta": run3_meta,
            "pass1_proved": p1_eq,
            "pass2_proved": p2_eq,
            "pass3_proved": p3_eq,
            "all_3_proved": all3_eq,
            "at_least_1_proved": any1_eq,
            "inconsistent_rows_count": len(inconsistent_crit),
            "inconsistent_rows": inconsistent_crit,
        },
        "default_mode_safety_gate": {
            "a4x_rows_tested": len(a4x_rows),
            "uncertified_proved_equal_leaked": def_gate_uncert_eq,
        },
        "dual_checker_and_sizes": dual_ver,
        "timing_percentiles": {
            "ms_all_rows": compute_percentiles([c["ms"] for c in run1_map.values()]),
            "verify_ms_certified_rows": compute_percentiles(
                [c["verify_ms"] for c in run1_map.values() if c.get("certified") is True]
            ),
            "total_wall_ms_all_rows": compute_percentiles([c["total_wall_ms"] for c in run1_map.values()]),
        },
        "independent_zero_import_evaluation": {
            "evaluator": "scripts/zero_import_eval.py",
            "base_seed": indep_seed,
            "random_points_per_row": 1024,
            "proved_rows_evaluated": indep_checked,
            "total_input_points_evaluated": indep_points_total,
            "mismatches_count": len(indep_mismatches),
        },
        "mutations_control": mut_summary,
        "smt_10s_opponents": smt_10s_summary,
        "smt_300s_review": smt_300s_summary,
        "smt_contradictions_count": len(smt_contradictions),
    }

    (out_dir / "summary.json").write_text(json.dumps(summary, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    return summary


def build_arg_parser() -> argparse.ArgumentParser:
    ap = argparse.ArgumentParser(description="Frozen DIRECTIVE_08B exam evaluation harness (v2.1-frozen).")
    ap.add_argument("--internal-smt-worker", action="store_true", help=argparse.SUPPRESS)
    ap.add_argument("--input", "-i", help="Input exam JSONL (.jsonl or .jsonl.gz)")
    ap.add_argument("--out-dir", "-o", help="Output directory for exam artifacts")
    ap.add_argument(
        "--default-width",
        type=int,
        default=None,
        help="Explicit fallback bitwidth in [1, 4096] for rows omitting 'width' (default: reject missing widths)",
    )
    ap.add_argument(
        "--freeze-manifest",
        default=str(DEFAULT_FREEZE_MANIFEST.relative_to(ROOT)),
        help="Path to FREEZE_MANIFEST.json verified before starting exam (default: results/j3d/FREEZE_MANIFEST.json)",
    )
    ap.add_argument(
        "--ignore-load-gate",
        action="store_true",
        help=f"Override 1m loadavg <= {MAX_EXAM_START_LOAD_1M:.1f} pre-exam gate (recorded in summary.json)",
    )
    ap.add_argument("--workers", type=int, default=8, help="Concurrent CLI worker processes in [1, 8] (default: 8)")
    ap.add_argument(
        "--smt-workers",
        type=int,
        default=None,
        help="Concurrent SMT opponent worker processes in [1, 8] (default: same as --workers)",
    )
    ap.add_argument("--allow-gt8-workers", action="store_true", help="Override <= 8 worker guard for non-timed stress runs")
    ap.add_argument("--timeout-s", type=float, default=10.0, help="Single-window per-row CLI timeout in seconds (default: 10.0)")
    ap.add_argument("--seed", type=int, default=20261213, help="Deterministic RNG seed for mutations & independent evaluation")
    ap.add_argument("--mutations-per-row", type=int, default=1, help="Base confirmed non-equal mutations per row (default: 1)")
    ap.add_argument("--omi-extra-mutations", type=int, default=4, help="Extra mutations per OUT_MUL_INSIDE row (default: 4)")
    ap.add_argument("--skip-mutations", action="store_true", help="Skip mutation generation & evaluation")
    ap.add_argument(
        "--skip-mutations-no-probes",
        action="store_true",
        help="Skip the default --disable-entry-probes second pass on mutations (recorded in summary.json)",
    )
    ap.add_argument(
        "--smt-solvers",
        default="bitwuzla,z3",
        help="Comma-separated SMT opponents (default: bitwuzla,z3; empty to skip)",
    )
    ap.add_argument("--smt-timeout-s", type=float, default=10.0, help="Primary SMT opponent timeout in seconds (default: 10.0)")
    ap.add_argument(
        "--smt-300s-mode",
        choices=("none", "unsolved", "sample", "all"),
        default="none",
        help="Optional 300s SMT review mode",
    )
    ap.add_argument("--smt-300s-timeout-s", type=float, default=300.0, help="Extended SMT review timeout in seconds (default: 300.0)")
    ap.add_argument("--smt-300s-sample-cap", type=int, default=400, help="Max unsolved rows sampled when --smt-300s-mode=sample")
    return ap


def main() -> int:
    ap = build_arg_parser()
    args = ap.parse_args()
    if args.internal_smt_worker:
        return _smt_worker_loop()
    if not args.input or not args.out_dir:
        ap.error("--input and --out-dir are required")
    try:
        summary = run_exam(args)
    except (ExamInputValidationError, RuntimeError, ValueError, FileNotFoundError) as exc:
        sys.stderr.write(f"ERROR: {exc}\n")
        return 2
    print(json.dumps(summary["headline_results"], indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
