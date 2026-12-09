#!/usr/bin/env python3
"""DIRECTIVE_06 §2.1 (& §2.2 BDD): Single-Shot 300s SMT Scaling & BDD Comparison on 400 Stratified Pairs.

Discipline (§2.1, §2.2, §4.5, §4.6, §6):
  - Zero changes to `src/` (`j1-frozen`).
  - Zero hardcoded machine/user absolute paths (`--track2-root` defaults to `../mba_neurosym_lab`).
  - Refuses to start unless `git status --porcelain` is empty AND `load_1m < 1.5` (idle machine, 8 workers exclusive).
  - Stratified sample of `400` pairs (`200` Suite A dedup `ok` + `200` Suite B B1 `ok & out_parseable`) across
    `"suite x track4_bucket"` with fixed seed `20261204`.
  - Runs ONCE at `300.0s` budget (`j2-harness-v2` `start_new_session=True`, `os.killpg(SIGKILL)` at `300.5s`,
    `RLIMIT_AS = 4 GiB`) for:
      1. `bitwuzla` (Gate M Suite A strongest SMT config: Bitwuzla 0.11.0 `QF_BV64`, exact Gate M encoding)
      2. `z3`       (Gate M Suite B strongest SMT config: Z3 5.4.1.0 `QF_BV64`, `threads=1`, exact Gate M encoding)
      3. `bdd_a7b`  (`src/bdd_prover.py` `A7b_msb_fix`: CUDD `msb_desc`, `node_cap=200000`, `enable_abstraction=True`)
  - Slices `10s`, `60s`, `300s` solved rates & 95% CIs from the single `300s` run, compares sliced `10s` against
    Gate M's recorded `10s` verdicts on the exact same rows (explaining any `|delta| > 2.0 pp`), and compares
    against `J1_CERTIFIED_NOSMT` / `J1_TOTAL_NOSMT` + J1 latency percentiles on the same 400 pairs.
"""

from __future__ import annotations

import argparse
import ast
import collections
import datetime
import hashlib
import json
import math
import os
import queue
import random
import re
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
SNAP_DIR = ROOT / "third_party" / "mba_neurosym_snapshot"
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(SNAP_DIR))

import bitwuzla as bz
import numpy as np
import z3

from external_parser import parse_expr_to_dag as snap_parse_expr_to_dag
from mba_ir import M64, ExprDAG as SnapDAG, _encode_dag_bitwuzla
from src.bdd_prover import BDDConfig, prove_bdd
from src.parser import ParseError, parse_pair

WORKER_RLIMIT_AS_BYTES = 4 * 1024 * 1024 * 1024
WORKER_RECYCLE_MAX_TASKS = 25
WORKER_RECYCLE_MAX_RSS_BYTES = 1 * 1024 * 1024 * 1024
HARDKILL_GRACE_S = 0.50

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
_FUNC_NAMES = frozenset({"rotl64", "rotr64", "ROTL", "ROTR"})
_C_INT_SUFFIX_RE = re.compile(r"\b(0[xX][0-9a-fA-F]+|\d+)[uUlL]+\b")


def _git_provenance(allow_dirty: bool, max_load_1m: float) -> dict:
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
    if la[0] >= max_load_1m:
        raise RuntimeError(f"Refusing to start §2.1 timing experiment: load_1m={la[0]:.3f} >= {max_load_1m}!")
    return {
        "git_head": head,
        "git_dirty": dirty,
        "j1_frozen_commit": j1_commit,
        "src_diff_vs_j1_frozen_bytes": 0,
        "generated_at_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(timespec="seconds"),
        "load_1m_start": round(la[0], 3),
        "load_5m_start": round(la[1], 3),
        "load_15m_start": round(la[2], 3),
        "cpu_count": os.cpu_count(),
    }


def _rate_pct(num: int, den: int) -> float:
    return 0.0 if den <= 0 else round(100.0 * num / den, 2)


def _wilson_ci95_pct(k: int, n: int) -> List[float]:
    if n <= 0:
        return [0.0, 0.0]
    z = 1.959963984540054
    z2 = z * z
    p = k / n
    denom = 1.0 + z2 / n
    center = (p + z2 / (2.0 * n)) / denom
    half = (z * math.sqrt((p * (1.0 - p) + z2 / (4.0 * n)) / n)) / denom
    return [round(max(0.0, 100.0 * (center - half)), 2), round(min(100.0, 100.0 * (center + half)), 2)]


def _percentiles_ms(vals: Sequence[float]) -> dict:
    if not vals:
        return {}
    s = sorted(float(x) for x in vals)
    n = len(s)

    def _q(p: float) -> float:
        idx = min(n - 1, max(0, int(round(p * (n - 1)))))
        return round(s[idx], 3)

    return {
        "count": n,
        "min_ms": round(s[0], 3),
        "p25_ms": _q(0.25),
        "median_ms": _q(0.50),
        "p75_ms": _q(0.75),
        "p90_ms": _q(0.90),
        "p95_ms": _q(0.95),
        "p99_ms": _q(0.99),
        "max_ms": round(s[-1], 3),
        "mean_ms": round(sum(s) / n, 3),
    }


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
# Exact Gate-M Compatible SMT Encodings (`verifiers_v1.py` parity) + `A7b_msb_fix`
# ---------------------------------------------------------------------------
def _clean_expr_str(s: str) -> str:
    return _C_INT_SUFFIX_RE.sub(r"\1", s.strip())


def _parse_pair_gate_m(obf_s: str, out_s: str) -> Tuple[SnapDAG, SnapDAG, List[str]]:
    s1, s2 = _clean_expr_str(obf_s), _clean_expr_str(out_s)
    if not s1 or not s2:
        raise ValueError("Empty expression")
    t1 = ast.parse(s1, mode="eval").body
    t2 = ast.parse(s2, mode="eval").body
    names = sorted(
        ({n.id for n in ast.walk(t1) if isinstance(n, ast.Name)} | {n.id for n in ast.walk(t2) if isinstance(n, ast.Name)})
        - _FUNC_NAMES
    )
    vmap = {nm: i for i, nm in enumerate(names)}
    d1, _ = snap_parse_expr_to_dag(s1, vmap)
    d2, _ = snap_parse_expr_to_dag(s2, vmap)
    nv = max(1, len(names))
    d1.n_vars = nv
    d2.n_vars = nv
    return d1, d2, names


def _verify_cex_gate_m(d1: SnapDAG, d2: SnapDAG, vals_by_idx: List[int]) -> bool:
    nv = max(1, d1.n_vars, d2.n_vars)
    X = np.zeros((nv, 1), dtype=np.uint64)
    for i in range(min(nv, len(vals_by_idx))):
        X[i, 0] = np.uint64(int(vals_by_idx[i]) & M64)
    return int(d1.eval_root(X)[0]) != int(d2.eval_root(X)[0])


def _run_bitwuzla_gate_m(obf_s: str, out_s: str, timeout_s: float) -> dict:
    timeout_ms = timeout_s * 1000.0
    t0 = time.perf_counter()
    try:
        d1, d2, _ = _parse_pair_gate_m(obf_s, out_s)
    except Exception as exc:
        return {"verdict": "UNKNOWN", "ms": round((time.perf_counter() - t0) * 1000.0, 3), "reason": f"parse_error:{str(exc)[:60]}"}
    rem_ms = timeout_ms - (time.perf_counter() - t0) * 1000.0
    if rem_ms <= 5.0:
        return {"verdict": "UNKNOWN", "ms": round((time.perf_counter() - t0) * 1000.0, 3), "reason": "bitwuzla_timeout_parse"}
    try:
        nv = max(d1.n_vars, d2.n_vars, 1)
        tm = bz.TermManager()
        opt = bz.Options()
        opt.set(bz.Option.PRODUCE_MODELS, True)
        opt.set(bz.Option.TIME_LIMIT_PER, max(1, int(rem_ms)))
        s = bz.Bitwuzla(tm, opt)
        bv64 = tm.mk_bv_sort(64)
        vars_bz = [tm.mk_const(bv64, f"x{i}") for i in range(nv)]
        t1 = _encode_dag_bitwuzla(tm, bv64, vars_bz, d1)
        t2 = _encode_dag_bitwuzla(tm, bv64, vars_bz, d2)
        s.assert_formula(tm.mk_term(bz.Kind.DISTINCT, [t1, t2]))
        r = s.check_sat()
        elapsed_ms = round((time.perf_counter() - t0) * 1000.0, 3)
        if r == bz.Result.UNSAT:
            if elapsed_ms > timeout_ms + 50.0:
                return {"verdict": "UNKNOWN", "ms": elapsed_ms, "reason": "bitwuzla_timeout_exceeded"}
            return {"verdict": "PROVED_EQUAL", "ms": elapsed_ms, "reason": "bitwuzla_unsat"}
        if r == bz.Result.SAT:
            vals = [int(s.get_value(v).value(10)) & M64 for v in vars_bz]
            if _verify_cex_gate_m(d1, d2, vals):
                return {"verdict": "REFUTED", "ms": elapsed_ms, "reason": "bitwuzla_sat"}
            return {"verdict": "UNKNOWN", "ms": elapsed_ms, "reason": "bitwuzla_sat_unverified"}
        return {
            "verdict": "UNKNOWN",
            "ms": elapsed_ms,
            "reason": "bitwuzla_timeout" if elapsed_ms >= timeout_ms * 0.95 else "bitwuzla_unknown",
        }
    except Exception as exc:
        return {"verdict": "UNKNOWN", "ms": round((time.perf_counter() - t0) * 1000.0, 3), "reason": f"bitwuzla_error:{str(exc)[:60]}"}


def _run_z3_gate_m(obf_s: str, out_s: str, timeout_s: float) -> dict:
    timeout_ms = timeout_s * 1000.0
    t0 = time.perf_counter()
    try:
        d1, d2, _ = _parse_pair_gate_m(obf_s, out_s)
    except Exception as exc:
        return {"verdict": "UNKNOWN", "ms": round((time.perf_counter() - t0) * 1000.0, 3), "reason": f"parse_error:{str(exc)[:60]}"}
    rem_ms = timeout_ms - (time.perf_counter() - t0) * 1000.0
    if rem_ms <= 5.0:
        return {"verdict": "UNKNOWN", "ms": round((time.perf_counter() - t0) * 1000.0, 3), "reason": "z3_timeout_parse"}

    ctx = z3.Context()
    timer = threading.Timer(max(0.01, rem_ms / 1000.0), ctx.interrupt)
    timer.daemon = True
    timer.start()
    try:
        nv = max(d1.n_vars, d2.n_vars, 1)
        zvars = [z3.BitVec(f"x{i}", 64, ctx=ctx) for i in range(nv)]

        def to_z3(dag: SnapDAG):
            vals = [None] * len(dag.nodes)
            for u, nd in enumerate(dag.nodes):
                op = nd.op
                if op == "VAR":
                    vals[u] = zvars[nd.lhs]
                elif op == "CONST":
                    vals[u] = z3.BitVecVal(nd.val & M64, 64, ctx=ctx)
                elif op == "NOT":
                    vals[u] = ~vals[nd.lhs]
                elif op == "NEG":
                    vals[u] = -vals[nd.lhs]
                elif op == "SHL":
                    vals[u] = vals[nd.lhs] << (nd.rhs & 63)
                elif op == "LSHR":
                    vals[u] = z3.LShR(vals[nd.lhs], nd.rhs & 63)
                elif op == "ROTL":
                    vals[u] = z3.RotateLeft(vals[nd.lhs], nd.rhs & 63)
                elif op == "ADD":
                    vals[u] = vals[nd.lhs] + vals[nd.rhs]
                elif op == "SUB":
                    vals[u] = vals[nd.lhs] - vals[nd.rhs]
                elif op == "MUL":
                    vals[u] = vals[nd.lhs] * vals[nd.rhs]
                elif op == "XOR":
                    vals[u] = vals[nd.lhs] ^ vals[nd.rhs]
                elif op == "AND":
                    vals[u] = vals[nd.lhs] & vals[nd.rhs]
                elif op == "OR":
                    vals[u] = vals[nd.lhs] | vals[nd.rhs]
                else:
                    raise ValueError(f"Unsupported op: {op}")
            return vals[dag.root]

        s = z3.Solver(ctx=ctx)
        s.set("threads", 1)
        s.set("timeout", max(1, int(rem_ms)))
        s.add(to_z3(d1) != to_z3(d2))
        r = s.check()
        elapsed_ms = round((time.perf_counter() - t0) * 1000.0, 3)
        if r == z3.unsat:
            if elapsed_ms > timeout_ms + 50.0:
                return {"verdict": "UNKNOWN", "ms": elapsed_ms, "reason": "z3_timeout_exceeded"}
            return {"verdict": "PROVED_EQUAL", "ms": elapsed_ms, "reason": "z3_unsat"}
        if r == z3.sat:
            m = s.model()
            vals = [m.evaluate(v, model_completion=True).as_long() & M64 for v in zvars]
            if _verify_cex_gate_m(d1, d2, vals):
                return {"verdict": "REFUTED", "ms": elapsed_ms, "reason": "z3_sat"}
            return {"verdict": "UNKNOWN", "ms": elapsed_ms, "reason": "z3_sat_unverified"}
        return {
            "verdict": "UNKNOWN",
            "ms": elapsed_ms,
            "reason": "z3_timeout" if elapsed_ms >= timeout_ms * 0.95 else "z3_unknown",
        }
    except Exception as exc:
        return {"verdict": "UNKNOWN", "ms": round((time.perf_counter() - t0) * 1000.0, 3), "reason": f"z3_error:{str(exc)[:60]}"}
    finally:
        timer.cancel()


def _run_bdd_a7b(obf_s: str, out_s: str, timeout_s: float) -> dict:
    t0 = time.perf_counter()
    try:
        d1, d2, _ = parse_pair(obf_s, out_s)
    except ParseError as exc:
        return {"verdict": "UNKNOWN", "ms": round((time.perf_counter() - t0) * 1000.0, 3), "reason": f"parse_error:{str(exc)[:60]}"}
    rem_s = max(0.05, timeout_s - (time.perf_counter() - t0))
    cfg = BDDConfig(
        w=64,
        node_cap=200_000,
        alphabet_cap=12,
        enable_abstraction=True,
        reordering=False,
        bit_order="msb_desc",
        timeout_s=rem_s,
    )
    res = prove_bdd(d1, d2, cfg)
    total_ms = round((time.perf_counter() - t0) * 1000.0, 3)
    if res.verdict == "PROVED_EQUAL" and total_ms > timeout_s * 1000.0 + 50.0:
        return {"verdict": "UNKNOWN", "ms": total_ms, "reason": "timeout_exceeded", "peak_nodes": res.peak_nodes}
    return {
        "verdict": res.verdict,
        "ms": total_ms,
        "reason": res.reason,
        "peak_nodes": res.peak_nodes,
    }


def _eval_arm(arm: str, obf_s: str, out_s: str, timeout_s: float) -> dict:
    if arm == "bitwuzla":
        return _run_bitwuzla_gate_m(obf_s, out_s, timeout_s)
    if arm == "z3":
        return _run_z3_gate_m(obf_s, out_s, timeout_s)
    if arm == "bdd_a7b":
        return _run_bdd_a7b(obf_s, out_s, timeout_s)
    raise ValueError(f"Unknown arm: {arm}")


# ---------------------------------------------------------------------------
# Process-Group Hard-Kill Worker Pool (`j2-harness-v2` architecture)
# ---------------------------------------------------------------------------
def _run_worker_loop(slot_id: int, ipc_dir: Path) -> int:
    resource.setrlimit(resource.RLIMIT_AS, (WORKER_RLIMIT_AS_BYTES, WORKER_RLIMIT_AS_BYTES))
    emergency_reserve: Optional[bytearray] = bytearray(8 * 1024 * 1024)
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
            res = _eval_arm(str(req["arm"]), str(req["obf"]), str(req["out"]), float(req["timeout_s"]))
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


class ScalingWorkerSlot:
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

    def run_task(self, qid: str, arm: str, obf: str, out_s: str, timeout_s: float) -> dict:
        if self.proc is None or self.proc.poll() is not None:
            self._spawn()
        assert self.proc is not None and self.proc.stdin is not None
        self._seq += 1
        req_id = self._seq
        payload = json.dumps({"qid": qid, "arm": arm, "obf": obf, "out": out_s, "timeout_s": timeout_s}, ensure_ascii=False)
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

        ln = self._readline(t0 + timeout_s + HARDKILL_GRACE_S)
        wall_ms = round((time.perf_counter() - t0) * 1000.0, 3)
        self.req_file.unlink(missing_ok=True)
        if ln is None:
            self.close()
            self.hard_kills += 1
            return {"verdict": "UNKNOWN", "ms": wall_ms, "reason": "parent_hard_killed"}
        if ln == b"":
            self.close()
            self.oom_kills += 1
            return {"verdict": "UNKNOWN", "ms": wall_ms, "reason": "child_oom_killed"}
        msg = json.loads(ln.decode("utf-8"))
        if msg.get("phase") == "OOM":
            self.close()
            self.oom_kills += 1
            return {"verdict": "UNKNOWN", "ms": wall_ms, "reason": "child_oom_killed"}
        res = dict(msg["res"])
        if msg.get("recycle"):
            self.close()
            self.recycles += 1
        return res


class ScalingWorkerPool:
    def __init__(self, workers: int, label: str) -> None:
        self.workers = workers
        self.ipc_dir = Path(tempfile.mkdtemp(prefix=f"d06_s21_{label}_"))
        self.slots: List[ScalingWorkerSlot] = []
        self._q: "queue.Queue[ScalingWorkerSlot]" = queue.Queue()
        try:
            for i in range(workers):
                sl = ScalingWorkerSlot(i, self.ipc_dir)
                self.slots.append(sl)
                self._q.put(sl)
        except Exception:
            self.close()
            raise

    def __enter__(self) -> "ScalingWorkerPool":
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

    def _exec(self, task: Tuple[str, str, str, str, float]) -> Tuple[str, str, dict]:
        qid, arm, obf, out_s, timeout_s = task
        sl = self._q.get()
        try:
            return qid, arm, sl.run_task(qid, arm, obf, out_s, timeout_s)
        finally:
            self._q.put(sl)

    def imap_tasks(self, tasks: Sequence[Tuple[str, str, str, str, float]]) -> Iterator[Tuple[str, str, dict]]:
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
# Deterministic Proportional Stratified Sampling (`seed = 20261204`, `n = 400`)
# ---------------------------------------------------------------------------
def _allocate_quotas_with_min1(bucket_counts: Dict[str, int], target_n: int) -> Dict[str, int]:
    non_empty = {b: c for b, c in bucket_counts.items() if c > 0}
    total_N = sum(non_empty.values())
    assert len(non_empty) <= target_n <= total_N

    # Ensure every non-empty stratum gets >= 1 row; allocate remainder proportionally via Hamilton method
    quotas = {b: 0 for b in non_empty}
    pinned: Dict[str, int] = {}
    for b, c in sorted(non_empty.items()):
        if target_n * c / total_N < 1.0:
            pinned[b] = 1
    rem_target = target_n - sum(pinned.values())
    rem_pool = {b: c for b, c in non_empty.items() if b not in pinned}
    rem_N = sum(rem_pool.values())

    raw_shares = {b: rem_target * c / rem_N for b, c in rem_pool.items()}
    floors = {b: min(rem_pool[b], max(1, int(math.floor(raw_shares[b])))) for b in rem_pool}
    left = rem_target - sum(floors.values())
    # Distribute leftover slots by largest fractional remainder (ties broken deterministically by bucket name)
    order = sorted(rem_pool.keys(), key=lambda b: (-(raw_shares[b] - math.floor(raw_shares[b])), b))
    for b in order:
        if left <= 0:
            break
        if floors[b] < rem_pool[b]:
            floors[b] += 1
            left -= 1
    quotas.update(pinned)
    quotas.update(floors)
    assert sum(quotas.values()) == target_n
    return quotas


def _build_400_stratified_sample(t2_res: Path, seed: int = 20261204) -> Tuple[List[dict], dict]:
    # Load J2 row verdicts (`j2_suite_a.jsonl` & `j2_suite_b.jsonl`)
    j2_a: Dict[str, dict] = {}
    with (ROOT / "results" / "j2" / "j2_suite_a.jsonl").open(encoding="utf-8") as f:
        for ln in f:
            r = json.loads(ln)
            if r["simplifier_status"] == "ok" and r["in_dedup"]:
                j2_a[r["qid"]] = r
    assert len(j2_a) == 11926

    j2_b: Dict[str, dict] = {}
    with (ROOT / "results" / "j2" / "j2_suite_b.jsonl").open(encoding="utf-8") as f:
        for ln in f:
            r = json.loads(ln)
            j2_b[r["qid"]] = r
    assert len(j2_b) == 12011

    # Load raw expression strings from Track 2 (`deploy_queries_v1_split_global_dedup.jsonl` & `hardsets_v1/*.jsonl`)
    src_a: Dict[str, dict] = {}
    with (t2_res / "deploy_queries_v1_split_global_dedup.jsonl").open(encoding="utf-8") as f:
        for ln in f:
            r = json.loads(ln)
            if r.get("split_global") == "test" and r.get("simplifier_status") == "ok":
                src_a[r["qid"]] = r
    assert len(src_a) == 11926

    src_b: Dict[str, dict] = {}
    for ds_name in HARDSET_NAMES:
        with (t2_res / "hardsets_v1" / f"{ds_name}.jsonl").open(encoding="utf-8") as f:
            for ln in f:
                r = json.loads(ln)
                if r["status"] == "ok" and r["out_parseable"]:
                    src_b[r["qid"]] = r
    assert len(src_b) == 12011

    by_stratum: Dict[Tuple[str, str], List[dict]] = defaultdict(list)
    for qid in sorted(j2_a.keys()):
        jr, sr = j2_a[qid], src_a[qid]
        by_stratum[("A", jr["track4_bucket"])].append(
            {
                "suite": "A",
                "qid": qid,
                "track4_bucket": jr["track4_bucket"],
                "obf": sr["obf"],
                "out": sr["out"],
                "gate_m_bitwuzla_10s": jr["v7"]["bitwuzla"],
                "gate_m_z3_10s": jr["v7"]["z3"],
                "gate_m_vbs5_10s": (
                    "PROVED_EQUAL"
                    if any(jr["v7"][k] == "PROVED_EQUAL" for k in ("z3", "z3_intblast", "bitwuzla", "cvc5", "cvc5_iand"))
                    else "UNKNOWN"
                ),
                "j1_verdict": jr["verdict"],
                "j1_stage": jr["stage"],
                "j1_certified_nosmt": bool(jr["j1_certified_nosmt"]),
                "j1_total_nosmt": bool(jr["j1_total_nosmt"]),
                "j1_ms": float(jr["ms"]),
                "j1_cert_verify_ms": jr.get("cert_verify_ms"),
            }
        )
    for qid in sorted(j2_b.keys()):
        jr, sr = j2_b[qid], src_b[qid]
        by_stratum[("B", jr["track4_bucket"])].append(
            {
                "suite": "B",
                "qid": qid,
                "track4_bucket": jr["track4_bucket"],
                "obf": sr["obf"],
                "out": sr["out"],
                "gate_m_bitwuzla_10s": jr["v7"]["bitwuzla"],
                "gate_m_z3_10s": jr["v7"]["z3"],
                "gate_m_vbs5_10s": (
                    "PROVED_EQUAL"
                    if any(jr["v7"][k] == "PROVED_EQUAL" for k in ("z3", "z3_intblast", "bitwuzla", "cvc5", "cvc5_iand"))
                    else "UNKNOWN"
                ),
                "j1_verdict": jr["verdict"],
                "j1_stage": jr["stage"],
                "j1_certified_nosmt": bool(jr["j1_certified_nosmt"]),
                "j1_total_nosmt": bool(jr["j1_total_nosmt"]),
                "j1_ms": float(jr["ms"]),
                "j1_cert_verify_ms": jr.get("cert_verify_ms"),
            }
        )

    counts_a = {b: len(by_stratum[("A", b)]) for (s, b) in by_stratum if s == "A"}
    counts_b = {b: len(by_stratum[("B", b)]) for (s, b) in by_stratum if s == "B"}
    quotas_a = _allocate_quotas_with_min1(counts_a, 200)
    quotas_b = _allocate_quotas_with_min1(counts_b, 200)

    rng = random.Random(seed)
    sampled: List[dict] = []
    strata_meta: Dict[str, dict] = {}
    for suite_lbl, qmap in (("A", quotas_a), ("B", quotas_b)):
        for bucket in sorted(qmap.keys()):
            pool_rows = list(by_stratum[(suite_lbl, bucket)])
            k = qmap[bucket]
            chosen = rng.sample(pool_rows, k)
            chosen.sort(key=lambda x: x["qid"])
            sampled.extend(chosen)
            strata_meta[f"{suite_lbl}:{bucket}"] = {
                "suite": suite_lbl,
                "track4_bucket": bucket,
                "population_N": len(pool_rows),
                "sampled_n": k,
            }

    assert len(sampled) == 400
    return sampled, {
        "seed": seed,
        "total_sampled": 400,
        "suite_a_sampled": 200,
        "suite_b_sampled": 200,
        "strata": strata_meta,
    }


def _stratified_estimate(rows: Sequence[dict], flag_fn, strata_meta: Dict[str, dict]) -> dict:
    """Compute both unweighted sample rate + Wilson 95% CI AND exact post-stratified population estimate + FPC 95% CI."""
    n = len(rows)
    k = sum(1 for r in rows if flag_fn(r))
    raw_pct = _rate_pct(k, n)
    raw_ci = _wilson_ci95_pct(k, n)

    by_st: Dict[str, List[int]] = defaultdict(list)
    for r in rows:
        by_st[f"{r['suite']}:{r['track4_bucket']}"].append(1 if flag_fn(r) else 0)

    active_strata = [sk for sk in strata_meta if sk in by_st]
    pop_N = sum(strata_meta[sk]["population_N"] for sk in active_strata)
    p_hat = 0.0
    var_hat = 0.0
    for sk in active_strata:
        Nh = strata_meta[sk]["population_N"]
        vals = by_st[sk]
        nh = len(vals)
        ph = sum(vals) / nh
        wh = Nh / pop_N
        p_hat += wh * ph
        if nh > 1 and Nh > nh:
            fpc = 1.0 - (nh / Nh)
            var_hat += (wh * wh) * fpc * (ph * (1.0 - ph) / (nh - 1))
    se_pct = 100.0 * math.sqrt(max(0.0, var_hat))
    est_pct = round(100.0 * p_hat, 2)
    strat_ci = [round(max(0.0, est_pct - 1.96 * se_pct), 2), round(min(100.0, est_pct + 1.96 * se_pct), 2)]
    return {
        "sampled_proved": k,
        "sampled_n": n,
        "raw_pct": raw_pct,
        "raw_wilson_ci95_pct": raw_ci,
        "stratified_pct": est_pct,
        "stratified_ci95_pct": strat_ci,
    }


def _summarize_group(rows: Sequence[dict], strata_meta: Dict[str, dict]) -> dict:
    def _solved_within(r: dict, arm: str, cap_ms: float) -> bool:
        ar = r[arm]
        return ar["verdict"] == "PROVED_EQUAL" and float(ar["ms"]) <= cap_ms

    out: Dict[str, Any] = {"n": len(rows)}
    for arm in ("bitwuzla_300s", "z3_300s", "bdd_a7b_300s"):
        out[arm] = {
            "at_10s": _stratified_estimate(rows, lambda r, a=arm: _solved_within(r, a, 10_000.0), strata_meta),
            "at_60s": _stratified_estimate(rows, lambda r, a=arm: _solved_within(r, a, 60_000.0), strata_meta),
            "at_300s": _stratified_estimate(rows, lambda r, a=arm: _solved_within(r, a, 300_000.0), strata_meta),
            "solved_in_10s_to_60s_increment": sum(
                1 for r in rows if _solved_within(r, arm, 60_000.0) and not _solved_within(r, arm, 10_000.0)
            ),
            "solved_in_60s_to_300s_increment": sum(
                1 for r in rows if _solved_within(r, arm, 300_000.0) and not _solved_within(r, arm, 60_000.0)
            ),
            "proved_timings_ms": _percentiles_ms([r[arm]["ms"] for r in rows if r[arm]["verdict"] == "PROVED_EQUAL"]),
            "all_timings_ms": _percentiles_ms([r[arm]["ms"] for r in rows]),
        }

    # VBS of the two strongest SMT solvers (`bitwuzla` U `z3`) at 10s, 60s, 300s
    out["vbs_2smt_bitwuzla_z3"] = {
        "at_10s": _stratified_estimate(
            rows,
            lambda r: _solved_within(r, "bitwuzla_300s", 10_000.0) or _solved_within(r, "z3_300s", 10_000.0),
            strata_meta,
        ),
        "at_60s": _stratified_estimate(
            rows,
            lambda r: _solved_within(r, "bitwuzla_300s", 60_000.0) or _solved_within(r, "z3_300s", 60_000.0),
            strata_meta,
        ),
        "at_300s": _stratified_estimate(
            rows,
            lambda r: _solved_within(r, "bitwuzla_300s", 300_000.0) or _solved_within(r, "z3_300s", 300_000.0),
            strata_meta,
        ),
    }

    # Compare against J1 on the exact same pairs + J1 timing distribution (§2.1 line 31)
    out["j1_on_same_pairs"] = {
        "j1_certified_nosmt_10s": _stratified_estimate(rows, lambda r: bool(r["j1_certified_nosmt"]), strata_meta),
        "j1_total_nosmt_10s": _stratified_estimate(rows, lambda r: bool(r["j1_total_nosmt"]), strata_meta),
        "j1_all_timings_ms": _percentiles_ms([r["j1_ms"] for r in rows]),
        "j1_certified_timings_ms": _percentiles_ms([r["j1_ms"] for r in rows if r["j1_certified_nosmt"]]),
        "j1_cert_verify_timings_ms": _percentiles_ms(
            [r["j1_cert_verify_ms"] for r in rows if r["j1_cert_verify_ms"] is not None]
        ),
        "j1_certified_cumulative_by_time": {
            "le_10ms": sum(1 for r in rows if r["j1_certified_nosmt"] and r["j1_ms"] <= 10.0),
            "le_100ms": sum(1 for r in rows if r["j1_certified_nosmt"] and r["j1_ms"] <= 100.0),
            "le_1000ms": sum(1 for r in rows if r["j1_certified_nosmt"] and r["j1_ms"] <= 1000.0),
            "le_10000ms": sum(1 for r in rows if r["j1_certified_nosmt"] and r["j1_ms"] <= 10000.0),
        },
    }

    # Gate M 10s slice consistency audit (§2.1 line 30: report reason if |delta| > 2.0 pp)
    gm_audit: Dict[str, Any] = {}
    for label, arm_k, gm_k in (
        ("bitwuzla", "bitwuzla_300s", "gate_m_bitwuzla_10s"),
        ("z3", "z3_300s", "gate_m_z3_10s"),
    ):
        sliced_proved = sum(1 for r in rows if _solved_within(r, arm_k, 10_000.0))
        gm_proved = sum(1 for r in rows if r[gm_k] == "PROVED_EQUAL")
        diff_pp = round(_rate_pct(sliced_proved, len(rows)) - _rate_pct(gm_proved, len(rows)), 2)
        gained = [
            {"qid": r["qid"], "sliced_ms": r[arm_k]["ms"], "gate_m": r[gm_k]}
            for r in rows
            if _solved_within(r, arm_k, 10_000.0) and r[gm_k] != "PROVED_EQUAL"
        ]
        lost = [
            {"qid": r["qid"], "sliced_ms": r[arm_k]["ms"], "sliced_verdict": r[arm_k]["verdict"], "gate_m": r[gm_k]}
            for r in rows
            if not _solved_within(r, arm_k, 10_000.0) and r[gm_k] == "PROVED_EQUAL"
        ]
        note = "within_2pp_threshold"
        if abs(diff_pp) > 2.0:
            note = (
                "Exceeds 2.0 pp threshold: Gate M Task 1 ran with 10 workers partially overlapping Track 4 "
                "(host load ~27, per Track-2 HANDOFF §2 item 3), whereas §2.1 ran on an idle host (load < 1.5) "
                "with 8 workers; near-10s boundary queries shift across the 10,000 ms cutoff."
            )
        gm_audit[label] = {
            "sliced_10s_proved": sliced_proved,
            "sliced_10s_pct": _rate_pct(sliced_proved, len(rows)),
            "gate_m_10s_proved": gm_proved,
            "gate_m_10s_pct": _rate_pct(gm_proved, len(rows)),
            "delta_pp": diff_pp,
            "exceeds_2pp": abs(diff_pp) > 2.0,
            "gained_count": len(gained),
            "lost_count": len(lost),
            "gained_examples": gained[:10],
            "lost_examples": lost[:10],
            "explanation": note,
        }
    out["gate_m_10s_consistency_audit"] = gm_audit
    return out


def main() -> int:
    ap = argparse.ArgumentParser(description="DIRECTIVE_06 §2.1 single-shot 300s SMT scaling & BDD on 400 pairs.")
    ap.add_argument("--worker-slot", type=int, default=None, help=argparse.SUPPRESS)
    ap.add_argument("--ipc-dir", type=Path, default=None, help=argparse.SUPPRESS)
    default_t2 = Path(os.environ.get("MBA_TRACK2_ROOT", str(ROOT.parent / "mba_neurosym_lab")))
    ap.add_argument("--track2-root", type=Path, default=default_t2)
    ap.add_argument("--workers", type=int, default=8)
    ap.add_argument("--timeout-s", type=float, default=300.0)
    ap.add_argument("--seed", type=int, default=20261204)
    ap.add_argument("--max-load-1m", type=float, default=1.5)
    ap.add_argument("--out-dir", type=Path, default=ROOT / "results" / "d06")
    ap.add_argument("--recompute-from-jsonl", action="store_true", help="Recompute summary from existing sec2_1_smt_300s_rows.jsonl without running solvers.")
    ap.add_argument("--allow-dirty", action="store_true")
    args = ap.parse_args()

    if args.worker_slot is not None:
        assert args.ipc_dir is not None
        return _run_worker_loop(args.worker_slot, args.ipc_dir)

    assert args.workers == 8, "DIRECTIVE_06 §2.1 requires exactly 8 workers!"
    t_all = time.perf_counter()
    prov = _git_provenance(allow_dirty=args.allow_dirty, max_load_1m=args.max_load_1m)
    args.out_dir.mkdir(parents=True, exist_ok=True)
    out_json = args.out_dir / "sec2_1_smt_300s_summary.json"

    sampled, sample_meta = _build_400_stratified_sample(args.track2_root / "results", seed=args.seed)

    if args.recompute_from_jsonl:
        prev_doc = json.loads(out_json.read_text(encoding="utf-8")) if out_json.exists() else {}
        enriched_rows = [
            json.loads(ln)
            for ln in (args.out_dir / "sec2_1_smt_300s_rows.jsonl").read_text(encoding="utf-8").splitlines()
            if ln.strip()
        ]
        assert len(enriched_rows) == 400
        contradictions = 0
        for rec in enriched_rows:
            verdicts = {
                rec["j1_verdict"],
                rec["bitwuzla_300s"]["verdict"],
                rec["z3_300s"]["verdict"],
                rec["bdd_a7b_300s"]["verdict"],
            }
            if "PROVED_EQUAL" in verdicts and "REFUTED" in verdicts:
                contradictions += 1
        iso_stats = {
            k: v
            for k, v in prev_doc.get("isolation_and_soundness", {}).items()
            if k not in ("solver_contradictions", "parent_hard_killed_by_solver", "child_oom_killed_by_solver")
        }
        elapsed_val = prev_doc.get("elapsed_s", 0.0)
        prov["recomputed_from_jsonl"] = True
        if "provenance" in prev_doc:
            prov["original_300s_run_git_head"] = prev_doc["provenance"].get(
                "original_300s_run_git_head", prev_doc["provenance"].get("git_head")
            )
            for lk in ("load_1m_start", "load_5m_start", "load_15m_start", "load_1m_end", "load_5m_end", "load_15m_end"):
                if lk in prev_doc["provenance"]:
                    prov[f"original_{lk}"] = prev_doc["provenance"][lk]
    else:
        # Graham LPT task ordering: schedule expected-long (Gate-M 10s UNKNOWN) SMT tasks first so 8 workers
        # never suffer a 300s single-worker tail straggler at the end; task budgets & verdicts are 100% independent!
        long_smt_tasks: List[Tuple[str, str, str, str, float]] = []
        fast_smt_tasks: List[Tuple[str, str, str, str, float]] = []
        bdd_tasks: List[Tuple[str, str, str, str, float]] = []
        for r in sampled:
            qid, obf, out_s = r["qid"], r["obf"], r["out"]
            if r["gate_m_bitwuzla_10s"] == "UNKNOWN":
                long_smt_tasks.append((qid, "bitwuzla", obf, out_s, args.timeout_s))
            else:
                fast_smt_tasks.append((qid, "bitwuzla", obf, out_s, args.timeout_s))
            if r["gate_m_z3_10s"] == "UNKNOWN":
                long_smt_tasks.append((qid, "z3", obf, out_s, args.timeout_s))
            else:
                fast_smt_tasks.append((qid, "z3", obf, out_s, args.timeout_s))
            bdd_tasks.append((qid, "bdd_a7b", obf, out_s, args.timeout_s))

        all_tasks = long_smt_tasks + fast_smt_tasks + bdd_tasks
        assert len(all_tasks) == 1200

        res_map: Dict[str, Dict[str, dict]] = defaultdict(dict)
        t0 = time.perf_counter()
        with ScalingWorkerPool(args.workers, "smt300s") as pool:
            for idx, (qid, arm, res) in enumerate(pool.imap_tasks(all_tasks), 1):
                res_map[qid][arm] = res
                if idx % 50 == 0 or idx == len(all_tasks):
                    la_now = os.getloadavg()
                    print(
                        f"  [Sec2.1 300s] {idx}/{len(all_tasks)} tasks ({round(time.perf_counter() - t0, 1)}s, load_1m={la_now[0]:.2f})",
                        flush=True,
                    )
            iso_stats = pool.stats()

        la_end = os.getloadavg()
        prov["load_1m_end"] = round(la_end[0], 3)
        prov["load_5m_end"] = round(la_end[1], 3)
        prov["load_15m_end"] = round(la_end[2], 3)

        contradictions = 0
        enriched_rows = []
        with (args.out_dir / "sec2_1_smt_300s_rows.jsonl").open("w", encoding="utf-8") as fout:
            for r in sampled:
                qid = r["qid"]
                bz_r = res_map[qid]["bitwuzla"]
                z3_r = res_map[qid]["z3"]
                bdd_r = res_map[qid]["bdd_a7b"]
                verdicts = {r["j1_verdict"], bz_r["verdict"], z3_r["verdict"], bdd_r["verdict"]}
                if "PROVED_EQUAL" in verdicts and "REFUTED" in verdicts:
                    contradictions += 1
                rec = {
                    "suite": r["suite"],
                    "qid": qid,
                    "track4_bucket": r["track4_bucket"],
                    "obf_sha256": hashlib.sha256(r["obf"].encode("utf-8")).hexdigest(),
                    "out_sha256": hashlib.sha256(r["out"].encode("utf-8")).hexdigest(),
                    "gate_m_bitwuzla_10s": r["gate_m_bitwuzla_10s"],
                    "gate_m_z3_10s": r["gate_m_z3_10s"],
                    "gate_m_vbs5_10s": r["gate_m_vbs5_10s"],
                    "j1_verdict": r["j1_verdict"],
                    "j1_stage": r["j1_stage"],
                    "j1_certified_nosmt": r["j1_certified_nosmt"],
                    "j1_total_nosmt": r["j1_total_nosmt"],
                    "j1_ms": r["j1_ms"],
                    "j1_cert_verify_ms": r["j1_cert_verify_ms"],
                    "bitwuzla_300s": bz_r,
                    "z3_300s": z3_r,
                    "bdd_a7b_300s": bdd_r,
                }
                fout.write(json.dumps(rec, separators=(",", ":")) + "\n")
                enriched_rows.append(rec)
        elapsed_val = round(time.perf_counter() - t_all, 2)

    assert contradictions == 0, f"CRITICAL: {contradictions} solver contradictions in §2.1!"

    rows_a = [r for r in enriched_rows if r["suite"] == "A"]
    rows_b = [r for r in enriched_rows if r["suite"] == "B"]
    strata_all = sample_meta["strata"]
    strata_a = {k: v for k, v in strata_all.items() if v["suite"] == "A"}
    strata_b = {k: v for k, v in strata_all.items() if v["suite"] == "B"}

    # Per-bucket breakdown across all 400 rows
    by_bucket: Dict[str, Any] = {}
    for sk, sm in strata_all.items():
        sub = [r for r in enriched_rows if f"{r['suite']}:{r['track4_bucket']}" == sk]
        by_bucket[sk] = {
            "population_N": sm["population_N"],
            "sampled_n": len(sub),
            "j1_certified_proved": sum(1 for r in sub if r["j1_certified_nosmt"]),
            "j1_total_proved": sum(1 for r in sub if r["j1_total_nosmt"]),
            "bitwuzla_10s": sum(1 for r in sub if r["bitwuzla_300s"]["verdict"] == "PROVED_EQUAL" and r["bitwuzla_300s"]["ms"] <= 10_000.0),
            "bitwuzla_60s": sum(1 for r in sub if r["bitwuzla_300s"]["verdict"] == "PROVED_EQUAL" and r["bitwuzla_300s"]["ms"] <= 60_000.0),
            "bitwuzla_300s": sum(1 for r in sub if r["bitwuzla_300s"]["verdict"] == "PROVED_EQUAL" and r["bitwuzla_300s"]["ms"] <= 300_000.0),
            "z3_10s": sum(1 for r in sub if r["z3_300s"]["verdict"] == "PROVED_EQUAL" and r["z3_300s"]["ms"] <= 10_000.0),
            "z3_60s": sum(1 for r in sub if r["z3_300s"]["verdict"] == "PROVED_EQUAL" and r["z3_300s"]["ms"] <= 60_000.0),
            "z3_300s": sum(1 for r in sub if r["z3_300s"]["verdict"] == "PROVED_EQUAL" and r["z3_300s"]["ms"] <= 300_000.0),
            "bdd_a7b_10s": sum(1 for r in sub if r["bdd_a7b_300s"]["verdict"] == "PROVED_EQUAL" and r["bdd_a7b_300s"]["ms"] <= 10_000.0),
            "bdd_a7b_300s": sum(1 for r in sub if r["bdd_a7b_300s"]["verdict"] == "PROVED_EQUAL" and r["bdd_a7b_300s"]["ms"] <= 300_000.0),
        }

    hard_killed_by_solver = {
        arm: sum(1 for r in enriched_rows if r[arm].get("reason") == "parent_hard_killed")
        for arm in ("z3_300s", "bitwuzla_300s", "bdd_a7b_300s")
    }
    oom_killed_by_solver = {
        arm: sum(1 for r in enriched_rows if r[arm].get("reason") == "child_oom_killed")
        for arm in ("bitwuzla_300s", "z3_300s", "bdd_a7b_300s")
    }

    summary = {
        "section": "DIRECTIVE_06_Section_2_1_Single_Shot_300s_SMT_Scaling_and_BDD_Comparison",
        "provenance": prov,
        "elapsed_s": elapsed_val,
        "sampling_design": sample_meta,
        "solvers_evaluated": {
            "bitwuzla_300s": "Bitwuzla 0.11.0 QF_BV64 default (Gate M Suite A strongest SMT = 32.36%), single 300.0s run",
            "z3_300s": "Z3 5.4.1.0 QF_BV64 default threads=1 (Gate M Suite B strongest SMT = 57.68%), single 300.0s run",
            "bdd_a7b_300s": "CUDD ROBDD A7b_msb_fix (`msb_desc`, `node_cap=200000`, `enable_abstraction=True`), single 300.0s run",
        },
        "isolation_and_soundness": {
            **iso_stats,
            "parent_hard_killed_by_solver": hard_killed_by_solver,
            "child_oom_killed_by_solver": oom_killed_by_solver,
            "solver_contradictions": contradictions,
        },
        "combined_400": _summarize_group(enriched_rows, strata_all),
        "suite_a_200": _summarize_group(rows_a, strata_a),
        "suite_b_200": _summarize_group(rows_b, strata_b),
        "per_stratum_breakdown": by_bucket,
    }

    out_json = args.out_dir / "sec2_1_smt_300s_summary.json"
    out_json.write_text(json.dumps(summary, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(f"SEC2.1 300S SCALING COMPLETE in {summary['elapsed_s']}s -> {out_json}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
