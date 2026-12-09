#!/usr/bin/env python3
"""DIRECTIVE_06 §2.2: Per-Stage Standalone Contribution, Linear Baseline (A4/A3), & N1d Ablation.

Discipline (§2.2, §4.5, §6):
  - Zero changes to `src/` (`j1-frozen`).
  - Zero hardcoded machine/user absolute paths (`--track2-root` defaults to `../mba_neurosym_lab`).
  - Uses `j2-harness-v2` process-group hard-kill (`start_new_session=True`, `os.killpg(SIGKILL)` at
    `timeout_s + 0.15s`) + child `RLIMIT_AS = 4 GiB` + proactive worker recycle (`500` rows or `VmRSS > 1 GiB`).
  - Evaluates standalone `10.0s` runs of:
      `A6_cert`, `A6_s2`, `RULE1_SYNTACTIC`, `RULE1_ATOM_SIMP`, `RULE2_FF`, `N1`, `A4x`, `A4`, `A3`,
      plus `J1_NO_N1D` (full J1 pipeline with N1d preprocessing disabled)
    across:
      1. Suite A dedup `ok` (`11,926` rows) + `all_7_verifiers_unknown` (`2,366` rows);
      2. Suite B B1 (`12,011` rows) & B2 (`11,420` rows) + `all_7_verifiers_unknown` (`3,486` rows);
      3. Suite C `test_OUT` (`6,115` rows);
      4. Suite C `test_IN` (`63,757` rows): cites frozen S2 (`A3`, `A4`, `A4x`, `A5`, `A6`) & J2 (`A6_cert`)
         and runs only `RULE1_SYNTACTIC`, `RULE1_ATOM_SIMP`, `RULE2_FF` per §2.2.
"""

from __future__ import annotations

import argparse
import collections
import csv
import datetime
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

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))

from scripts.build_splits_and_classify import iter_dataset_rows
from src.automata import make_arm_config, prove_equiv
from src.ir import classify_pair, compute_tags
from src.joint.a4x_stage import prove_a4x_stage
from src.joint.a6_cert import prove_a6_certified
from src.joint.common import analyze_mul_structure, confirm_counterexample, has_negative_const_shift
from src.joint.dispatcher import _dispatch_mul_outside
from src.joint.n1_fallback import prove_n1_fallback
from src.joint.rule1 import prove_rule1_atom_simp, prove_rule1_syntactic
from src.joint.rule2 import prove_rule2_certified
from src.parser import ParseError, parse_pair

WORKER_RLIMIT_AS_BYTES = 4 * 1024 * 1024 * 1024
WORKER_RECYCLE_MAX_ROWS = 500
WORKER_RECYCLE_MAX_RSS_BYTES = 1 * 1024 * 1024 * 1024
STAGE_HARDKILL_GRACE_S = 0.15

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
ALL_7_VERIFIERS: Tuple[str, ...] = (
    "z3",
    "z3_intblast",
    "bitwuzla",
    "cvc5",
    "cvc5_iand",
    "proofcert_nosmt",
    "proofcert_full",
)

FULL_STAGE_LIST: Tuple[str, ...] = (
    "A6_cert",
    "A6_s2",
    "RULE1_SYNTACTIC",
    "RULE1_ATOM_SIMP",
    "RULE2_FF",
    "N1",
    "A4x",
    "A4",
    "A3",
    "J1_NO_N1D",
)
IN_EXTRA_STAGES: Tuple[str, ...] = ("RULE1_SYNTACTIC", "RULE1_ATOM_SIMP", "RULE2_FF")
LITERAL_7_STAGES: Tuple[str, ...] = (
    "A6_cert",
    "RULE1_SYNTACTIC",
    "RULE1_ATOM_SIMP",
    "RULE2_FF",
    "N1",
    "A4x",
    "A4",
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


def _prove_joint_without_n1d(obf: str, out_expr: str, w: int, timeout_s: float) -> Tuple[str, str, Optional[str]]:
    """Exact `prove_joint_pair` pipeline with Branch 3 (`N1d`) disabled."""
    t0 = time.perf_counter()
    deadline = t0 + timeout_s
    try:
        d1, d2, names = parse_pair(obf, out_expr)
    except ParseError as exc:
        return "UNKNOWN", "PARSE_ERROR", f"parse_error:{str(exc)[:80]}"

    cls, out_reasons = classify_pair(d1, d2)
    tags = compute_tags(d1, d2, w=w)
    if has_negative_const_shift(d1) or has_negative_const_shift(d2):
        return "UNKNOWN", "NONE", "negative_shift"

    if "S" in tags:
        rem = deadline - time.perf_counter()
        if rem <= 0:
            return "UNKNOWN", "NONE", "timeout"
        ra4x = prove_a4x_stage(d1, d2, w=w, timeout_s=rem)
        if ra4x.verdict == "PROVED_EQUAL":
            return "PROVED_EQUAL", "A4X", None
        if ra4x.verdict == "REFUTED" and ra4x.counterexample is not None:
            if confirm_counterexample(d1, d2, names, ra4x.counterexample, w) is not None:
                return "REFUTED", "A4X", None
        return "UNKNOWN", "NONE", ra4x.reason or "unproved"

    if cls == "IN":
        rem = deadline - time.perf_counter()
        if rem <= 0:
            return "UNKNOWN", "NONE", "timeout"
        ra6 = prove_a6_certified(d1, d2, w=w, timeout_s=rem, emit_cert=False)
        if ra6.verdict == "PROVED_EQUAL":
            return "PROVED_EQUAL", "A6", None
        if ra6.verdict == "REFUTED" and ra6.counterexample is not None:
            if confirm_counterexample(d1, d2, names, ra6.counterexample, w) is not None:
                return "REFUTED", "A6", None
        rem = deadline - time.perf_counter()
        if rem > 0.05:
            ra4x = prove_a4x_stage(d1, d2, w=w, timeout_s=rem)
            if ra4x.verdict == "PROVED_EQUAL":
                return "PROVED_EQUAL", "A4X", None
            if ra4x.verdict == "REFUTED" and ra4x.counterexample is not None:
                if confirm_counterexample(d1, d2, names, ra4x.counterexample, w) is not None:
                    return "REFUTED", "A4X", None
        return "UNKNOWN", "NONE", ra6.reason or "unproved"

    if "shl_nonconst" in out_reasons:
        rem = deadline - time.perf_counter()
        if rem > 0.05:
            ra4x = prove_a4x_stage(d1, d2, w=w, timeout_s=rem)
            if ra4x.verdict == "PROVED_EQUAL":
                return "PROVED_EQUAL", "A4X", None
            if ra4x.verdict == "REFUTED" and ra4x.counterexample is not None:
                if confirm_counterexample(d1, d2, names, ra4x.counterexample, w) is not None:
                    return "REFUTED", "A4X", None
        return "UNKNOWN", "NONE", "shl_nonconst"

    _, in_bw1, _ = analyze_mul_structure(d1)
    _, in_bw2, _ = analyze_mul_structure(d2)
    if not (in_bw1 or in_bw2):
        r2_out = _dispatch_mul_outside(d1, d2, names, w, deadline, emit_cert=False)
        if r2_out.verdict in ("PROVED_EQUAL", "REFUTED"):
            return r2_out.verdict, r2_out.stage, r2_out.reason
        rem = deadline - time.perf_counter()
        if rem > 0.05:
            ra4x = prove_a4x_stage(d1, d2, w=w, timeout_s=rem)
            if ra4x.verdict == "PROVED_EQUAL":
                return "PROVED_EQUAL", "A4X", None
            if ra4x.verdict == "REFUTED" and ra4x.counterexample is not None:
                if confirm_counterexample(d1, d2, names, ra4x.counterexample, w) is not None:
                    return "REFUTED", "A4X", None
        return "UNKNOWN", "NONE", r2_out.reason or "unproved"

    # Branch 3 (`N1d`) intentionally SKIPPED -> go straight to Step 4 (`A4x`) on original pair!
    rem = deadline - time.perf_counter()
    if rem > 0.05:
        ra4x = prove_a4x_stage(d1, d2, w=w, timeout_s=rem)
        if ra4x.verdict == "PROVED_EQUAL":
            return "PROVED_EQUAL", "A4X", None
        if ra4x.verdict == "REFUTED" and ra4x.counterexample is not None:
            if confirm_counterexample(d1, d2, names, ra4x.counterexample, w) is not None:
                return "REFUTED", "A4X", None
    return "UNKNOWN", "NONE", "unproved"


def _eval_single_stage(stage: str, obf: str, out_e: str, w: int, timeout_s: float) -> dict:
    t0 = time.perf_counter()
    if stage == "J1_NO_N1D":
        verd, stg, rsn = _prove_joint_without_n1d(obf, out_e, w, timeout_s)
        return {"verdict": verd, "sub_stage": stg, "reason": rsn, "ms": round((time.perf_counter() - t0) * 1000.0, 3)}

    try:
        d1, d2, _names = parse_pair(obf, out_e)
    except ParseError as exc:
        return {"verdict": "UNKNOWN", "reason": f"parse_error:{str(exc)[:60]}", "ms": round((time.perf_counter() - t0) * 1000.0, 3)}

    rem = max(0.01, timeout_s - (time.perf_counter() - t0))
    if stage == "A6_cert":
        r = prove_a6_certified(d1, d2, w=w, timeout_s=rem, emit_cert=False)
        return {"verdict": r.verdict, "reason": r.reason, "ms": round((time.perf_counter() - t0) * 1000.0, 3)}
    if stage == "A6_s2":
        if has_negative_const_shift(d1) or has_negative_const_shift(d2):
            return {"verdict": "UNKNOWN", "reason": "negative_shift", "ms": round((time.perf_counter() - t0) * 1000.0, 3)}
        r = prove_equiv(d1, d2, make_arm_config("A6", w=w, timeout_s=rem))
        return {"verdict": r.verdict, "reason": r.reason, "ms": round((time.perf_counter() - t0) * 1000.0, 3)}
    if stage == "A4":
        if has_negative_const_shift(d1) or has_negative_const_shift(d2):
            return {"verdict": "UNKNOWN", "reason": "negative_shift", "ms": round((time.perf_counter() - t0) * 1000.0, 3)}
        r = prove_equiv(d1, d2, make_arm_config("A4", w=w, timeout_s=rem))
        return {"verdict": r.verdict, "reason": r.reason, "ms": round((time.perf_counter() - t0) * 1000.0, 3)}
    if stage == "A3":
        if has_negative_const_shift(d1) or has_negative_const_shift(d2):
            return {"verdict": "UNKNOWN", "reason": "negative_shift", "ms": round((time.perf_counter() - t0) * 1000.0, 3)}
        r = prove_equiv(d1, d2, make_arm_config("A3", w=w, timeout_s=rem))
        return {"verdict": r.verdict, "reason": r.reason, "ms": round((time.perf_counter() - t0) * 1000.0, 3)}
    if stage == "RULE1_SYNTACTIC":
        r = prove_rule1_syntactic(d1, d2, w=w, timeout_s=rem, emit_cert=False)
        return {"verdict": r.verdict, "reason": r.reason, "ms": round((time.perf_counter() - t0) * 1000.0, 3)}
    if stage == "RULE1_ATOM_SIMP":
        r = prove_rule1_atom_simp(d1, d2, w=w, timeout_s=rem, emit_cert=False)
        return {"verdict": r.verdict, "reason": r.reason, "ms": round((time.perf_counter() - t0) * 1000.0, 3)}
    if stage == "RULE2_FF":
        r = prove_rule2_certified(d1, d2, w=w, timeout_s=rem, emit_cert=False)
        v = "UNKNOWN" if r.verdict == "NOT_PURE_POLY" else r.verdict
        return {"verdict": v, "reason": r.reason, "ms": round((time.perf_counter() - t0) * 1000.0, 3)}
    if stage == "N1":
        r = prove_n1_fallback(d1, d2, w=w, timeout_s=rem)
        return {"verdict": r.verdict, "reason": r.reason, "ms": round((time.perf_counter() - t0) * 1000.0, 3)}
    if stage == "A4x":
        r = prove_a4x_stage(d1, d2, w=w, timeout_s=rem)
        return {"verdict": r.verdict, "reason": r.reason, "ms": round((time.perf_counter() - t0) * 1000.0, 3)}
    raise ValueError(f"Unknown stage: {stage}")


def _run_worker_loop(slot_id: int, ipc_dir: Path) -> int:
    resource.setrlimit(resource.RLIMIT_AS, (WORKER_RLIMIT_AS_BYTES, WORKER_RLIMIT_AS_BYTES))
    emergency_reserve: Optional[bytearray] = bytearray(8 * 1024 * 1024)

    from src.a4x_wrapper import _load_snapshot

    _load_snapshot()

    req_file = ipc_dir / f"slot_{slot_id}.req.json"
    stages_done = 0
    _write_stdout_line({"ready": True, "pid": os.getpid(), "slot": slot_id})

    while True:
        raw_ln = sys.stdin.buffer.readline()
        if not raw_ln:
            break
        ctrl = json.loads(raw_ln.decode("utf-8"))
        req_id = int(ctrl["id"])
        stage = str(ctrl["stage"])
        try:
            req = json.loads(req_file.read_text(encoding="utf-8"))
            res = _eval_single_stage(
                stage, str(req["obf"]), str(req["out"]), int(req["w"]), float(req["timeout_s"])
            )
            stages_done += 1
            rss_b = _current_rss_bytes()
            recycle = (stages_done >= WORKER_RECYCLE_MAX_ROWS * 5) or (rss_b > WORKER_RECYCLE_MAX_RSS_BYTES)
            _write_stdout_line({"id": req_id, "phase": "DONE", "recycle": recycle, "res": res})
            if recycle:
                break
        except MemoryError:
            emergency_reserve = None
            _write_stdout_line({"id": req_id, "phase": "OOM"})
            os._exit(0)
    return 0


class StageWorkerSlot:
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

    def run_row_stages(self, qid: str, obf: str, out_e: str, w: int, timeout_s: float, stages: Sequence[str]) -> Dict[str, dict]:
        payload = json.dumps({"qid": qid, "obf": obf, "out": out_e, "w": w, "timeout_s": timeout_s}, ensure_ascii=False)
        self.req_file.write_text(payload, encoding="utf-8")
        results: Dict[str, dict] = {}
        for st in stages:
            if self.proc is None or self.proc.poll() is not None:
                self._spawn()
                self.req_file.write_text(payload, encoding="utf-8")
            assert self.proc is not None and self.proc.stdin is not None
            self._seq += 1
            req_id = self._seq
            raw = (json.dumps({"id": req_id, "stage": st}) + "\n").encode("utf-8")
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

            ln = self._readline(t0 + timeout_s + STAGE_HARDKILL_GRACE_S)
            wall_ms = round((time.perf_counter() - t0) * 1000.0, 3)
            if ln is None:
                self.close()
                self.hard_kills += 1
                results[st] = {"verdict": "UNKNOWN", "reason": "parent_hard_killed", "ms": wall_ms}
                continue
            if ln == b"":
                self.close()
                self.oom_kills += 1
                results[st] = {"verdict": "UNKNOWN", "reason": "child_oom_killed", "ms": wall_ms}
                continue
            msg = json.loads(ln.decode("utf-8"))
            if msg.get("phase") == "OOM":
                self.close()
                self.oom_kills += 1
                results[st] = {"verdict": "UNKNOWN", "reason": "child_oom_killed", "ms": wall_ms}
                continue
            results[st] = dict(msg["res"])
            if msg.get("recycle"):
                self.close()
                self.recycles += 1
        self.req_file.unlink(missing_ok=True)
        return results


class StageWorkerPool:
    def __init__(self, workers: int, label: str) -> None:
        self.workers = workers
        self.ipc_dir = Path(tempfile.mkdtemp(prefix=f"d06_s22_{label}_"))
        self.slots: List[StageWorkerSlot] = []
        self._q: "queue.Queue[StageWorkerSlot]" = queue.Queue()
        try:
            for i in range(workers):
                sl = StageWorkerSlot(i, self.ipc_dir)
                self.slots.append(sl)
                self._q.put(sl)
        except Exception:
            self.close()
            raise

    def __enter__(self) -> "StageWorkerPool":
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
            "parent_hard_killed_stage_runs": sum(s.hard_kills for s in self.slots),
            "child_oom_killed_stage_runs": sum(s.oom_kills for s in self.slots),
            "proactive_worker_recycles": sum(s.recycles for s in self.slots),
        }

    def _exec(self, task: Tuple[str, str, str, int, float, Tuple[str, ...]]) -> Dict[str, dict]:
        qid, obf, out_e, w, timeout_s, stages = task
        sl = self._q.get()
        try:
            return sl.run_row_stages(qid, obf, out_e, w, timeout_s, stages)
        finally:
            self._q.put(sl)

    def imap_rows(self, tasks: Sequence[Tuple[str, str, str, int, float, Tuple[str, ...]]]) -> Iterator[Dict[str, dict]]:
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


def _summarize_slice(records: Sequence[dict], has_n1d_ablation: bool = True) -> dict:
    """Compute standalone proved, exclusive proved (literal 7-stage, J1 6-stage, certified 4-stage, & family), carry attribution, & N1d ablation."""
    n = len(records)
    n1_was_run = any(r["stages"]["N1"]["verdict"] != "NOT_RUN_ON_TEST_IN" for r in records)
    arm_names = ("A6_cert", "A6_s2", "RULE1_SYNTACTIC", "RULE1_ATOM_SIMP", "RULE2_FF", "N1", "A4x", "A4", "A3")
    standalone: Dict[str, dict] = {}
    for arm in arm_names:
        if arm == "N1" and not n1_was_run:
            standalone[arm] = {"status": "not_run_per_directive_06_sec2_2"}
            continue
        p = sum(1 for r in records if r["stages"][arm]["verdict"] == "PROVED_EQUAL")
        ref = sum(1 for r in records if r["stages"][arm]["verdict"] == "REFUTED")
        unk = sum(1 for r in records if r["stages"][arm]["verdict"] == "UNKNOWN")
        standalone[arm] = {
            "proved": p,
            "pct": _rate_pct(p, n),
            "refuted": ref,
            "unknown": unk,
        }

    # Rule 1 union (either syntactic or atom-simp)
    r1_union = sum(
        1
        for r in records
        if r["stages"]["RULE1_SYNTACTIC"]["verdict"] == "PROVED_EQUAL"
        or r["stages"]["RULE1_ATOM_SIMP"]["verdict"] == "PROVED_EQUAL"
    )
    standalone["RULE1_UNION"] = {"proved": r1_union, "pct": _rate_pct(r1_union, n)}

    # 1a. Literal exclusive among the 7 listed stages: {A6_cert, RULE1_SYNTACTIC, RULE1_ATOM_SIMP, RULE2_FF, N1, A4x, A4}
    lit_stages = LITERAL_7_STAGES if n1_was_run else tuple(s for s in LITERAL_7_STAGES if s != "N1")
    excl_literal_7: Dict[str, dict] = {}
    for arm in lit_stages:
        others = [o for o in lit_stages if o != arm]
        cnt = sum(
            1
            for r in records
            if r["stages"][arm]["verdict"] == "PROVED_EQUAL"
            and all(r["stages"][o]["verdict"] != "PROVED_EQUAL" for o in others)
        )
        excl_literal_7[arm] = {"exclusive_proved": cnt, "pct_of_denom": _rate_pct(cnt, n)}

    # 1b. Exclusive among J1's own stages (excluding external baseline A4): {A6_cert, RULE1_SYNTACTIC, RULE1_ATOM_SIMP, RULE2_FF, N1, A4x}
    j1_stages = tuple(s for s in lit_stages if s != "A4")
    excl_j1_stages: Dict[str, dict] = {}
    for arm in j1_stages:
        others = [o for o in j1_stages if o != arm]
        cnt = sum(
            1
            for r in records
            if r["stages"][arm]["verdict"] == "PROVED_EQUAL"
            and all(r["stages"][o]["verdict"] != "PROVED_EQUAL" for o in others)
        )
        excl_j1_stages[arm] = {"exclusive_proved": cnt, "pct_of_denom": _rate_pct(cnt, n)}

    # 1c. Exclusive among the 4 certified stages: {A6_cert, RULE1_SYNTACTIC, RULE1_ATOM_SIMP, RULE2_FF}
    cert_4_stages = ("A6_cert", "RULE1_SYNTACTIC", "RULE1_ATOM_SIMP", "RULE2_FF")
    excl_cert_4: Dict[str, dict] = {}
    for arm in cert_4_stages:
        others = [o for o in cert_4_stages if o != arm]
        cnt = sum(
            1
            for r in records
            if r["stages"][arm]["verdict"] == "PROVED_EQUAL"
            and all(r["stages"][o]["verdict"] != "PROVED_EQUAL" for o in others)
        )
        excl_cert_4[arm] = {"exclusive_proved": cnt, "pct_of_denom": _rate_pct(cnt, n)}

    # 2. Family-level exclusive (collapsing nested subsumptions: {A6_cert, RULE1_UNION, RULE2_FF, A4x, A4},
    # plus N1's unique increment beyond all 5, and RULE1_ATOM_SIMP \ RULE1_SYNTACTIC)
    def _fam_proved(r: dict, fam: str) -> bool:
        if fam == "RULE1_UNION":
            return (
                r["stages"]["RULE1_SYNTACTIC"]["verdict"] == "PROVED_EQUAL"
                or r["stages"]["RULE1_ATOM_SIMP"]["verdict"] == "PROVED_EQUAL"
            )
        return r["stages"][fam]["verdict"] == "PROVED_EQUAL"

    core_5_fams = ("A6_cert", "RULE1_UNION", "RULE2_FF", "A4x", "A4")
    excl_family_5: Dict[str, dict] = {}
    for fam in core_5_fams:
        others = [o for o in core_5_fams if o != fam]
        cnt = sum(1 for r in records if _fam_proved(r, fam) and not any(_fam_proved(r, o) for o in others))
        excl_family_5[fam] = {"exclusive_proved": cnt, "pct_of_denom": _rate_pct(cnt, n)}

    n1_beyond_core5 = (
        sum(
            1
            for r in records
            if r["stages"]["N1"]["verdict"] == "PROVED_EQUAL" and not any(_fam_proved(r, o) for o in core_5_fams)
        )
        if n1_was_run
        else None
    )
    r1_atom_over_syn = sum(
        1
        for r in records
        if r["stages"]["RULE1_ATOM_SIMP"]["verdict"] == "PROVED_EQUAL"
        and r["stages"]["RULE1_SYNTACTIC"]["verdict"] != "PROVED_EQUAL"
    )
    a4_over_a3 = sum(
        1
        for r in records
        if r["stages"]["A4"]["verdict"] == "PROVED_EQUAL"
        and r["stages"]["A3"]["verdict"] != "PROVED_EQUAL"
    )

    # 3. Direct Carry-Automaton vs Classical Rules Decomposition (§2.2 & DIRECTIVE_06B §1.1)
    def _is_cert(r: dict) -> bool:
        return (
            r["stages"]["A6_cert"]["verdict"] == "PROVED_EQUAL"
            or r["stages"]["RULE1_SYNTACTIC"]["verdict"] == "PROVED_EQUAL"
            or r["stages"]["RULE1_ATOM_SIMP"]["verdict"] == "PROVED_EQUAL"
            or r["stages"]["RULE2_FF"]["verdict"] == "PROVED_EQUAL"
        )

    def _is_cls(r: dict) -> bool:
        return (
            r["stages"]["A4"]["verdict"] == "PROVED_EQUAL"
            or r["stages"]["RULE1_SYNTACTIC"]["verdict"] == "PROVED_EQUAL"
            or r["stages"]["RULE2_FF"]["verdict"] == "PROVED_EQUAL"
        )

    a6_over_a4 = sum(
        1
        for r in records
        if r["stages"]["A6_cert"]["verdict"] == "PROVED_EQUAL"
        and r["stages"]["A4"]["verdict"] != "PROVED_EQUAL"
    )
    classical_non_carry = sum(1 for r in records if _is_cls(r))
    certified_union = sum(1 for r in records if _is_cert(r))
    certified_and_classical = sum(1 for r in records if _is_cert(r) and _is_cls(r))
    classical_but_uncertified = sum(1 for r in records if _is_cls(r) and not _is_cert(r))
    cert_beyond_classical_3 = sum(1 for r in records if _is_cert(r) and not _is_cls(r))
    assert certified_and_classical + cert_beyond_classical_3 == certified_union
    assert certified_and_classical + classical_but_uncertified == classical_non_carry
    carry_strictly_required_for_cert = sum(
        1
        for r in records
        if _is_cert(r)
        and not (
            _is_cls(r)
            or r["stages"]["A4x"]["verdict"] == "PROVED_EQUAL"
        )
    )
    two_classic_out_rules_union = sum(
        1
        for r in records
        if (
            r["stages"]["RULE1_SYNTACTIC"]["verdict"] == "PROVED_EQUAL"
            or r["stages"]["RULE2_FF"]["verdict"] == "PROVED_EQUAL"
        )
    )

    out_summary: Dict[str, Any] = {
        "n": n,
        "standalone": standalone,
        "exclusive_among_literal_7_stages": excl_literal_7,
        "exclusive_among_j1_6_stages": excl_j1_stages,
        "exclusive_among_certified_4_stages": excl_cert_4,
        "exclusive_among_5_families_plus_increments": {
            **excl_family_5,
            "N1_beyond_A6_Rule1_Rule2_A4x_A4": (
                {"proved": n1_beyond_core5, "pct_of_denom": _rate_pct(n1_beyond_core5, n)}
                if n1_beyond_core5 is not None
                else {"status": "not_run_per_directive_06_sec2_2"}
            ),
            "RULE1_ATOM_SIMP_beyond_RULE1_SYNTACTIC": {
                "proved": r1_atom_over_syn,
                "pct_of_denom": _rate_pct(r1_atom_over_syn, n),
            },
            "A4_beyond_A3_masks_and_abstraction": {"proved": a4_over_a3, "pct_of_denom": _rate_pct(a4_over_a3, n)},
        },
        "carry_automaton_vs_classical_decomposition": {
            "certified_stages_union": {"proved": certified_union, "pct": _rate_pct(certified_union, n)},
            "certified_and_classical_A4_R1syn_Rule2": {
                "proved": certified_and_classical,
                "pct": _rate_pct(certified_and_classical, n),
                "share_of_certified_pct": _rate_pct(certified_and_classical, certified_union),
            },
            "classical_but_uncertified_A4_only": {
                "proved": classical_but_uncertified,
                "pct": _rate_pct(classical_but_uncertified, n),
            },
            "classical_linear_A4_plus_R1syn_plus_Rule2": {
                "proved": classical_non_carry,
                "pct": _rate_pct(classical_non_carry, n),
                "certified_and_classical_proved": certified_and_classical,
                "certified_and_classical_pct": _rate_pct(certified_and_classical, n),
                "classical_but_uncertified_proved": classical_but_uncertified,
                "share_of_certified_pct": _rate_pct(certified_and_classical, certified_union),
            },
            "two_classic_out_rules_R1syn_plus_Rule2": {
                "proved": two_classic_out_rules_union,
                "pct": _rate_pct(two_classic_out_rules_union, n),
            },
            "A6_cert_beyond_A4_stateful_carry": {"proved": a6_over_a4, "pct": _rate_pct(a6_over_a4, n)},
            "certified_beyond_A4_R1syn_Rule2": {
                "proved": cert_beyond_classical_3,
                "pct": _rate_pct(cert_beyond_classical_3, n),
                "share_of_certified_pct": _rate_pct(cert_beyond_classical_3, certified_union),
            },
            "carry_strictly_required_beyond_A4_R1syn_Rule2_A4x": {
                "proved": carry_strictly_required_for_cert,
                "pct": _rate_pct(carry_strictly_required_for_cert, n),
                "share_of_certified_pct": _rate_pct(carry_strictly_required_for_cert, certified_union),
            },
        },
    }

    if has_n1d_ablation:
        j1_full_cert = sum(1 for r in records if r["j1_full_certified"])
        j1_full_tot = sum(1 for r in records if r["j1_full_total"])
        no_n1d_cert = sum(
            1
            for r in records
            if r["stages"]["J1_NO_N1D"]["verdict"] == "PROVED_EQUAL"
            and r["stages"]["J1_NO_N1D"].get("sub_stage") in ("A6", "RULE1_SYNTACTIC", "RULE1_ATOM_SIMP", "RULE2_FF")
        )
        no_n1d_tot = sum(1 for r in records if r["stages"]["J1_NO_N1D"]["verdict"] == "PROVED_EQUAL")
        n1d_stage_in_full = sum(1 for r in records if str(r.get("j1_full_stage", "")).startswith("N1D_"))
        recovered_by_a4x = sum(
            1
            for r in records
            if str(r.get("j1_full_stage", "")).startswith("N1D_")
            and r["stages"]["J1_NO_N1D"]["verdict"] == "PROVED_EQUAL"
        )
        out_summary["n1d_ablation"] = {
            "j1_full_certified_proved": j1_full_cert,
            "j1_no_n1d_certified_proved": no_n1d_cert,
            "delta_certified_rows": j1_full_cert - no_n1d_cert,
            "j1_full_total_nosmt_proved": j1_full_tot,
            "j1_full_total_nosmt_pct": _rate_pct(j1_full_tot, n),
            "j1_no_n1d_total_nosmt_proved": no_n1d_tot,
            "j1_no_n1d_total_nosmt_pct": _rate_pct(no_n1d_tot, n),
            "delta_total_nosmt_rows": j1_full_tot - no_n1d_tot,
            "delta_total_nosmt_pp": round(_rate_pct(j1_full_tot, n) - _rate_pct(no_n1d_tot, n), 2),
            "rows_proved_at_N1D_stage_in_full": n1d_stage_in_full,
            "n1d_rows_recovered_by_A4x_when_n1d_disabled": recovered_by_a4x,
            "n1d_rows_uniquely_lost_when_n1d_disabled": j1_full_tot - no_n1d_tot,
        }

    return out_summary


def _load_repo_split_rows(split_name: str, row_class_filter: Optional[str] = None) -> List[dict]:
    manifest = json.loads((ROOT / "data" / "third_party" / "MANIFEST.json").read_text(encoding="utf-8"))
    ds_meta = {d["dataset_id"]: d for d in manifest["datasets"]}
    want_by_ds: Dict[str, Dict[int, dict]] = defaultdict(dict)
    with (ROOT / "data" / "third_party" / "splits.jsonl").open(encoding="utf-8") as f:
        for ln in f:
            rec = json.loads(ln)
            if rec["split"] == split_name and (row_class_filter is None or rec["row_class"] == row_class_filter):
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
    return rows


def main() -> int:
    ap = argparse.ArgumentParser(description="DIRECTIVE_06 §2.2 per-stage contribution & N1d ablation.")
    ap.add_argument("--worker-slot", type=int, default=None, help=argparse.SUPPRESS)
    ap.add_argument("--ipc-dir", type=Path, default=None, help=argparse.SUPPRESS)
    default_t2 = Path(os.environ.get("MBA_TRACK2_ROOT", str(ROOT.parent / "mba_neurosym_lab")))
    ap.add_argument("--track2-root", type=Path, default=default_t2)
    ap.add_argument("--workers", type=int, default=8)
    ap.add_argument("--timeout-s", type=float, default=10.0)
    ap.add_argument("--out-dir", type=Path, default=ROOT / "results" / "d06")
    ap.add_argument("--recompute-from-jsonl", action="store_true", help="Recompute summary from existing sec2_2_*.jsonl without running prover.")
    ap.add_argument("--allow-dirty", action="store_true")
    args = ap.parse_args()

    if args.worker_slot is not None:
        assert args.ipc_dir is not None
        return _run_worker_loop(args.worker_slot, args.ipc_dir)

    assert 1 <= args.workers <= 10
    t_all = time.perf_counter()
    prov = _git_provenance(allow_dirty=args.allow_dirty)
    args.out_dir.mkdir(parents=True, exist_ok=True)
    out_json = args.out_dir / "sec2_2_stage_ablation_summary.json"

    # Count exact distinct datasets in J2 Suite A (DIRECTIVE_06B §1.8)
    suite_a_datasets_all: set[str] = set()
    suite_a_datasets_dedup: set[str] = set()
    with (ROOT / "results" / "j2" / "j2_suite_a.jsonl").open(encoding="utf-8") as f:
        for ln in f:
            r = json.loads(ln)
            suite_a_datasets_all.add(str(r["dataset"]))
            if r["simplifier_status"] == "ok" and r["in_dedup"]:
                suite_a_datasets_dedup.add(str(r["dataset"]))
    assert len(suite_a_datasets_all) == 12 and suite_a_datasets_all == suite_a_datasets_dedup

    if args.recompute_from_jsonl:
        prev_doc = json.loads(out_json.read_text(encoding="utf-8")) if out_json.exists() else {}
        recs_a = [json.loads(ln) for ln in (args.out_dir / "sec2_2_suite_a.jsonl").read_text(encoding="utf-8").splitlines() if ln.strip()]
        recs_b = [json.loads(ln) for ln in (args.out_dir / "sec2_2_suite_b.jsonl").read_text(encoding="utf-8").splitlines() if ln.strip()]
        recs_c_out = [json.loads(ln) for ln in (args.out_dir / "sec2_2_suite_c_out.jsonl").read_text(encoding="utf-8").splitlines() if ln.strip()]
        recs_c_in = [json.loads(ln) for ln in (args.out_dir / "sec2_2_suite_c_in.jsonl").read_text(encoding="utf-8").splitlines() if ln.strip()]
        assert len(recs_a) == 11926 and len(recs_b) == 12011 and len(recs_c_out) == 6115 and len(recs_c_in) == 63757
        iso_stats_block = prev_doc.get("isolation_stats", {})
        orig_elapsed_s = prev_doc.get("elapsed_s", 0.0)
        prov["recomputed_from_jsonl"] = True
        if "provenance" in prev_doc:
            prov["original_stage_run_git_head"] = prev_doc["provenance"].get(
                "original_stage_run_git_head", prev_doc["provenance"].get("git_head")
            )
        return _finish_and_write_summary(
            out_json=out_json,
            prov=prov,
            elapsed_s=orig_elapsed_s,
            iso_stats_block=iso_stats_block,
            recs_a=recs_a,
            recs_b=recs_b,
            recs_c_out=recs_c_out,
            recs_c_in=recs_c_in,
            suite_a_datasets=sorted(suite_a_datasets_all),
        )

    t2_res = args.track2_root / "results"

    # Load J2 row verdicts for exact join (J1_FULL + all_7_unknown flags)
    j2_a_map: Dict[str, dict] = {}
    with (ROOT / "results" / "j2" / "j2_suite_a.jsonl").open(encoding="utf-8") as f:
        for ln in f:
            r = json.loads(ln)
            if r["simplifier_status"] == "ok" and r["in_dedup"]:
                j2_a_map[r["qid"]] = r
    assert len(j2_a_map) == 11926

    j2_b_map: Dict[str, dict] = {}
    with (ROOT / "results" / "j2" / "j2_suite_b.jsonl").open(encoding="utf-8") as f:
        for ln in f:
            r = json.loads(ln)
            j2_b_map[r["qid"]] = r
    assert len(j2_b_map) == 12011

    j2_c_map: Dict[str, dict] = {}
    with (ROOT / "results" / "j2" / "j2_suite_c.jsonl").open(encoding="utf-8") as f:
        for ln in f:
            r = json.loads(ln)
            j2_c_map[r["qid"]] = r
    assert len(j2_c_map) == 69872

    # Load frozen S2 full test results (`A3`, `A4`, `A4x`, `A5`, `A6`)
    s2_map: Dict[str, Dict[str, dict]] = {}
    with (ROOT / "results" / "s2_test_full_a3_a6_a4x.jsonl").open(encoding="utf-8") as f:
        for ln in f:
            r = json.loads(ln)
            s2_map[f"test:{r['dataset_id']}#{r['row_idx']}"] = r["arms"]
    assert len(s2_map) == 69872

    # ------------------------------------------------------------------
    # 1. Suite A dedup `ok` (`11,926` rows)
    # ------------------------------------------------------------------
    t0 = time.perf_counter()
    suite_a_src: List[dict] = []
    with (t2_res / "deploy_queries_v1_split_global_dedup.jsonl").open(encoding="utf-8") as f:
        for ln in f:
            r = json.loads(ln)
            if r.get("split_global") == "test" and r.get("simplifier_status") == "ok":
                suite_a_src.append(r)
    assert len(suite_a_src) == 11926

    tasks_a: List[Tuple[str, str, str, int, float, Tuple[str, ...]]] = []
    for r in suite_a_src:
        jr = j2_a_map[r["qid"]]
        st_list = FULL_STAGE_LIST if jr["route"] == "OUT_MUL_INSIDE" else FULL_STAGE_LIST[:-1]
        tasks_a.append((r["qid"], r["obf"], r["out"], int(r.get("width", 64)), args.timeout_s, st_list))

    recs_a: List[dict] = []
    with (args.out_dir / "sec2_2_suite_a.jsonl").open("w", encoding="utf-8") as fout:
        with StageWorkerPool(args.workers, "suiteA") as pool:
            for idx, (src_r, st_res) in enumerate(zip(suite_a_src, pool.imap_rows(tasks_a)), 1):
                jr = j2_a_map[src_r["qid"]]
                if "J1_NO_N1D" not in st_res:
                    st_res["J1_NO_N1D"] = {
                        "verdict": jr["verdict"],
                        "sub_stage": jr["stage"],
                        "reason": jr["reason"],
                        "ms": jr["ms"],
                    }
                rec = {
                    "qid": src_r["qid"],
                    "track4_bucket": jr["track4_bucket"],
                    "all_7_unknown": all(jr["v7"][v] == "UNKNOWN" for v in ALL_7_VERIFIERS),
                    "j1_full_certified": bool(jr["j1_certified_nosmt"]),
                    "j1_full_total": bool(jr["j1_total_nosmt"]),
                    "j1_full_stage": jr["stage"],
                    "stages": st_res,
                }
                fout.write(json.dumps(rec, separators=(",", ":")) + "\n")
                recs_a.append(rec)
                if idx % 3000 == 0 or idx == len(suite_a_src):
                    print(f"  [Sec2.2 Suite A] {idx}/{len(suite_a_src)} ({round(time.perf_counter()-t0,1)}s)", flush=True)
            iso_a = pool.stats()

    # ------------------------------------------------------------------
    # 2. Suite B B1 (`12,011` rows) & B2 (`11,420` rows)
    # ------------------------------------------------------------------
    t0 = time.perf_counter()
    suite_b_src: List[dict] = []
    for ds_name in HARDSET_NAMES:
        with (t2_res / "hardsets_v1" / f"{ds_name}.jsonl").open(encoding="utf-8") as f:
            for ln in f:
                r = json.loads(ln)
                if r["status"] == "ok" and r["out_parseable"]:
                    suite_b_src.append(r)
    assert len(suite_b_src) == 12011

    tasks_b: List[Tuple[str, str, str, int, float, Tuple[str, ...]]] = []
    for r in suite_b_src:
        jr = j2_b_map[r["qid"]]
        st_list = FULL_STAGE_LIST if jr["route"] == "OUT_MUL_INSIDE" else FULL_STAGE_LIST[:-1]
        tasks_b.append((r["qid"], r["obf"], r["out"], int(r.get("width", 64)), args.timeout_s, st_list))

    recs_b: List[dict] = []
    with (args.out_dir / "sec2_2_suite_b.jsonl").open("w", encoding="utf-8") as fout:
        with StageWorkerPool(args.workers, "suiteB") as pool:
            for idx, (src_r, st_res) in enumerate(zip(suite_b_src, pool.imap_rows(tasks_b)), 1):
                jr = j2_b_map[src_r["qid"]]
                if "J1_NO_N1D" not in st_res:
                    st_res["J1_NO_N1D"] = {
                        "verdict": jr["verdict"],
                        "sub_stage": jr["stage"],
                        "reason": jr["reason"],
                        "ms": jr["ms"],
                    }
                rec = {
                    "qid": src_r["qid"],
                    "dataset": src_r["dataset"],
                    "out_differs_from_obf": bool(src_r["out_differs_from_obf"]),
                    "track4_bucket": jr["track4_bucket"],
                    "all_7_unknown": bool(src_r["out_differs_from_obf"])
                    and all(jr["v7"][v] == "UNKNOWN" for v in ALL_7_VERIFIERS),
                    "j1_full_certified": bool(jr["j1_certified_nosmt"]),
                    "j1_full_total": bool(jr["j1_total_nosmt"]),
                    "j1_full_stage": jr["stage"],
                    "stages": st_res,
                }
                fout.write(json.dumps(rec, separators=(",", ":")) + "\n")
                recs_b.append(rec)
                if idx % 3000 == 0 or idx == len(suite_b_src):
                    print(f"  [Sec2.2 Suite B] {idx}/{len(suite_b_src)} ({round(time.perf_counter()-t0,1)}s)", flush=True)
            iso_b = pool.stats()

    # ------------------------------------------------------------------
    # 3. Suite C `test_OUT` (`6,115` rows) — full standalone stages + N1d ablation + S2 cross-check
    # ------------------------------------------------------------------
    t0 = time.perf_counter()
    c_out_src = _load_repo_split_rows("test", row_class_filter="OUT")
    assert len(c_out_src) == 6115

    tasks_c_out: List[Tuple[str, str, str, int, float, Tuple[str, ...]]] = []
    for r in c_out_src:
        qid = f"test:{r['dataset_id']}#{r['row_idx']}"
        jr = j2_c_map[qid]
        st_list = FULL_STAGE_LIST if jr["route"] == "OUT_MUL_INSIDE" else FULL_STAGE_LIST[:-1]
        tasks_c_out.append((qid, r["obf"], r["gt"], 64, args.timeout_s, st_list))

    recs_c_out: List[dict] = []
    s2_c_out_mismatches = 0
    with (args.out_dir / "sec2_2_suite_c_out.jsonl").open("w", encoding="utf-8") as fout:
        with StageWorkerPool(args.workers, "suiteCout") as pool:
            for idx, (src_r, st_res) in enumerate(zip(c_out_src, pool.imap_rows(tasks_c_out)), 1):
                qid = f"test:{src_r['dataset_id']}#{src_r['row_idx']}"
                jr = j2_c_map[qid]
                s2_arms = s2_map[qid]
                if "J1_NO_N1D" not in st_res:
                    st_res["J1_NO_N1D"] = {
                        "verdict": jr["verdict"],
                        "sub_stage": jr["stage"],
                        "reason": jr["reason"],
                        "ms": jr["ms"],
                    }
                for k_s2, k_cur in (("A3", "A3"), ("A4", "A4"), ("A6", "A6_s2")):
                    if s2_arms[k_s2]["verdict"] != st_res[k_cur]["verdict"]:
                        s2_c_out_mismatches += 1
                rec = {
                    "qid": qid,
                    "dataset_id": src_r["dataset_id"],
                    "route": jr["route"],
                    "j1_full_certified": bool(jr["j1_certified_nosmt"]),
                    "j1_full_total": bool(jr["j1_total_nosmt"]),
                    "j1_full_stage": jr["stage"],
                    "s2_frozen": {k: s2_arms[k]["verdict"] for k in ("A3", "A4", "A4x", "A5", "A6")},
                    "stages": st_res,
                }
                fout.write(json.dumps(rec, separators=(",", ":")) + "\n")
                recs_c_out.append(rec)
                if idx % 2000 == 0 or idx == len(c_out_src):
                    print(f"  [Sec2.2 Suite C OUT] {idx}/{len(c_out_src)} ({round(time.perf_counter()-t0,1)}s)", flush=True)
            iso_c_out = pool.stats()

    # ------------------------------------------------------------------
    # 4. Suite C `test_IN` (`63,757` rows) — cite frozen S2 (A3/A4/A4x/A5/A6) & J2 (A6_cert),
    #    run ONLY Rule 1 (both variants) & Rule 2 per §2.2 line 39!
    # ------------------------------------------------------------------
    t0 = time.perf_counter()
    c_in_src = _load_repo_split_rows("test", row_class_filter="IN")
    assert len(c_in_src) == 63757

    tasks_c_in = [
        (f"test:{r['dataset_id']}#{r['row_idx']}", r["obf"], r["gt"], 64, args.timeout_s, IN_EXTRA_STAGES)
        for r in c_in_src
    ]

    recs_c_in: List[dict] = []
    with (args.out_dir / "sec2_2_suite_c_in.jsonl").open("w", encoding="utf-8") as fout:
        with StageWorkerPool(args.workers, "suiteCin") as pool:
            for idx, (src_r, st_res) in enumerate(zip(c_in_src, pool.imap_rows(tasks_c_in)), 1):
                qid = f"test:{src_r['dataset_id']}#{src_r['row_idx']}"
                jr = j2_c_map[qid]
                s2_arms = s2_map[qid]
                # Merge frozen S2 + J2 arms with newly run Rule 1 / Rule 2
                merged_st = {
                    "A6_cert": {"verdict": jr["verdict"], "reason": jr["reason"], "ms": jr["ms"], "source": "j2_frozen"},
                    "A6_s2": {"verdict": s2_arms["A6"]["verdict"], "ms": s2_arms["A6"]["ms"], "source": "s2_frozen"},
                    "A5_s2": {"verdict": s2_arms["A5"]["verdict"], "ms": s2_arms["A5"]["ms"], "source": "s2_frozen"},
                    "A4": {"verdict": s2_arms["A4"]["verdict"], "ms": s2_arms["A4"]["ms"], "source": "s2_frozen"},
                    "A3": {"verdict": s2_arms["A3"]["verdict"], "ms": s2_arms["A3"]["ms"], "source": "s2_frozen"},
                    "A4x": {"verdict": s2_arms["A4x"]["verdict"], "ms": s2_arms["A4x"]["ms"], "source": "s2_frozen"},
                    # Note: N1 was not run on test_IN per §2.2 ("不重跑各阶段，只补跑规则一与规则二")
                    "N1": {"verdict": "NOT_RUN_ON_TEST_IN", "reason": "sec2_2_cited_s2_only_ran_r1_r2", "ms": 0.0},
                    **st_res,
                    "J1_NO_N1D": {"verdict": jr["verdict"], "sub_stage": jr["stage"], "reason": jr["reason"], "ms": jr["ms"]},
                }
                rec = {
                    "qid": qid,
                    "dataset_id": src_r["dataset_id"],
                    "j1_full_certified": bool(jr["j1_certified_nosmt"]),
                    "j1_full_total": bool(jr["j1_total_nosmt"]),
                    "j1_full_stage": jr["stage"],
                    "stages": merged_st,
                }
                fout.write(json.dumps(rec, separators=(",", ":")) + "\n")
                recs_c_in.append(rec)
                if idx % 15000 == 0 or idx == len(c_in_src):
                    print(f"  [Sec2.2 Suite C IN] {idx}/{len(c_in_src)} ({round(time.perf_counter()-t0,1)}s)", flush=True)
            iso_c_in = pool.stats()

    iso_stats_block = {
        "suite_a_dedup_11926": iso_a,
        "suite_b_12011": iso_b,
        "suite_c_test_out_6115": iso_c_out,
        "suite_c_test_in_63757_r1_r2": iso_c_in,
        "s2_c_out_repro_mismatches_A3_A4_A6s2": s2_c_out_mismatches,
    }
    return _finish_and_write_summary(
        out_json=out_json,
        prov=prov,
        elapsed_s=round(time.perf_counter() - t_all, 2),
        iso_stats_block=iso_stats_block,
        recs_a=recs_a,
        recs_b=recs_b,
        recs_c_out=recs_c_out,
        recs_c_in=recs_c_in,
        suite_a_datasets=sorted(suite_a_datasets_all),
    )


def _finish_and_write_summary(
    out_json: Path,
    prov: dict,
    elapsed_s: float,
    iso_stats_block: dict,
    recs_a: List[dict],
    recs_b: List[dict],
    recs_c_out: List[dict],
    recs_c_in: List[dict],
    suite_a_datasets: List[str],
) -> int:
    a_all7_unk = [r for r in recs_a if r["all_7_unknown"]]
    b_b2 = [r for r in recs_b if r["out_differs_from_obf"]]
    b_all7_unk = [r for r in recs_b if r["all_7_unknown"]]
    assert len(a_all7_unk) == 2366 and len(b_b2) == 11420 and len(b_all7_unk) == 3486

    sum_a = _summarize_slice(recs_a, has_n1d_ablation=True)
    sum_a7 = _summarize_slice(a_all7_unk, has_n1d_ablation=True)
    sum_b1 = _summarize_slice(recs_b, has_n1d_ablation=True)
    sum_b2 = _summarize_slice(b_b2, has_n1d_ablation=True)
    sum_b7 = _summarize_slice(b_all7_unk, has_n1d_ablation=True)
    sum_co = _summarize_slice(recs_c_out, has_n1d_ablation=True)
    sum_ci = _summarize_slice(recs_c_in, has_n1d_ablation=False)

    # Assert exact agreement with DIRECTIVE_06B §1.1 table
    expected_s1_1 = [
        ("suite_a_dedup_11926", sum_a, 70.29, 84),
        ("suite_a_all_7_unknown_2366", sum_a7, 65.71, 0),
        ("suite_b_B1_12011", sum_b1, 92.48, 278),
        ("suite_b_B2_11420", sum_b2, 92.04, 277),
        ("suite_b_all_7_unknown_3486", sum_b7, 98.20, 8),
        ("suite_c_test_OUT_6115", sum_co, 97.42, 16),
        ("suite_c_test_IN_63757", sum_ci, 85.03, 0),
    ]
    for sl_name, sl_obj, exp_pct, exp_uncert in expected_s1_1:
        dec = sl_obj["carry_automaton_vs_classical_decomposition"]
        got_pct = dec["certified_and_classical_A4_R1syn_Rule2"]["share_of_certified_pct"]
        got_uncert = dec["classical_but_uncertified_A4_only"]["proved"]
        if got_pct != exp_pct or got_uncert != exp_uncert:
            raise RuntimeError(
                f"DIRECTIVE_06B §1.1 mismatch on {sl_name}: got ({got_pct}%, {got_uncert}), expected ({exp_pct}%, {exp_uncert})"
            )

    summary = {
        "section": "DIRECTIVE_06_Section_2_2_Carry_Automaton_Contribution_and_Ablation",
        "provenance": prov,
        "elapsed_s": elapsed_s,
        "suite_a_distinct_datasets": {
            "count": len(suite_a_datasets),
            "datasets": suite_a_datasets,
        },
        "a3_vs_a4_definition": {
            "A3": (
                "Strict 2-layer Zhou linear MBA theorem (`src/automata.py:make_arm_config('A3')`: "
                "`enable_carry_det=False, enable_masks=False, enable_abstraction=False`). Bitwise operands "
                "must be pure Boolean (`VAR, 0, -1, ~, &, |, ^`); rejects arbitrary constant bitmasks (`M`), "
                "arithmetic inside bitwise (`N`), and out-of-class subterms (`P`, `S`)."
            ),
            "A4": (
                "Extended linear MBA baseline (`src/automata.py:make_arm_config('A4')`: "
                "`enable_carry_det=False, enable_masks=True, enable_abstraction=True`). Adds per-bit layer-varying "
                "1-state constant bitmasks (`M`) and shared out-of-class subterm congruence abstraction (`_StreamRegistry`), "
                "while still forbidding stateful carry determinization (`N`) inside bitwise operators."
            ),
            "A6_cert_vs_A6_s2": (
                "`A6_cert` (`src/joint/a6_cert.py`, exact J1 Stage 1) sets `enable_carry_det=True, enable_masks=True, "
                "enable_abstraction=False` so every proof carries a zero-import machine-checkable automaton+potential "
                "certificate; `A6_s2` (`src/automata.py:make_arm_config('A6')`) additionally enables `_StreamRegistry` "
                "congruence abstraction on out-of-class subterms."
            ),
        },
        "bdd_reference_note": (
            "Per DIRECTIVE_06 §2.2, BDD is evaluated on the 400-pair sample in §2.1 (`sec2_1_smt_300s_summary.json`) "
            "and cites frozen S2 (`results/s2_test_sampled_competitors_summary.json`): on the 2,098-row S2 stratified "
            "sample, `A6` beat `A7b_msb_fix` (`CUDD`, `node_cap=200000`) by +19.32 pp macro / +14.08 pp micro on `H_in`, "
            "and on 312 outer `|c| > 2^16` IN rows, `A6` proved 312/312 while all 6 BDD arms proved 0/312."
        ),
        "isolation_stats": iso_stats_block,
        "suite_a_dedup_11926": sum_a,
        "suite_a_all_7_unknown_2366": sum_a7,
        "suite_b_B1_12011": sum_b1,
        "suite_b_B2_11420": sum_b2,
        "suite_b_all_7_unknown_3486": sum_b7,
        "suite_c_test_OUT_6115": {
            **sum_co,
            "s2_frozen_reference": {
                "A3_proved": sum(1 for r in recs_c_out if r["s2_frozen"]["A3"] == "PROVED_EQUAL"),
                "A4_proved": sum(1 for r in recs_c_out if r["s2_frozen"]["A4"] == "PROVED_EQUAL"),
                "A4x_proved": sum(1 for r in recs_c_out if r["s2_frozen"]["A4x"] == "PROVED_EQUAL"),
                "A5_proved": sum(1 for r in recs_c_out if r["s2_frozen"]["A5"] == "PROVED_EQUAL"),
                "A6_proved": sum(1 for r in recs_c_out if r["s2_frozen"]["A6"] == "PROVED_EQUAL"),
            },
        },
        "suite_c_test_IN_63757": sum_ci,
    }

    out_json.write_text(json.dumps(summary, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(f"SEC2.2 ABLATION COMPLETE (elapsed_s={summary['elapsed_s']}) -> {out_json}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
