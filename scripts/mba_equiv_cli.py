#!/usr/bin/env python3
"""Unified CLI for certified non-SMT MBA equivalence proving & verification (DIRECTIVE_06 §4.1).

Subcommands:
  1. `prove`       : Prove equivalence of a single `(obf, out)` pair (optionally saving/inlining certificate).
  2. `verify-cert` : Independently verify a JSON (or `.json.gz`) certificate using the zero-dependency TCB.
  3. `batch`       : Batch-process a JSONL file with `j2-harness-v2` process-group hard-kill & 4 GiB isolation.

Three-way verdict contract (default certified mode):
  - `PROVED_EQUAL` : Accompanied by a machine-checkable certificate verified by the standalone TCB (exit 0).
  - `REFUTED`      : Accompanied by a concrete input counterexample confirmed on `(obf, out)` (exit 10).
  - `UNKNOWN`      : Accompanied by an explicit string reason (exit 20).

Zero absolute local paths; imports prover modules lazily so `verify-cert` invokes ONLY `tools/verify_cert_standalone.py`.
"""

from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
import gzip
import hashlib
import json
import os
from pathlib import Path
import queue
import re
import resource
import select
import shutil
import signal
import subprocess
import sys
import tempfile
import time
from typing import Any, Dict, List, Optional, Sequence, TextIO, Tuple

os.environ["RAYON_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"
os.environ["NUMEXPR_NUM_THREADS"] = "1"

ROOT = Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

WORKER_RLIMIT_AS_BYTES = 4 * 1024 * 1024 * 1024  # 4 GiB virtual address space cap
WORKER_RECYCLE_MAX_TASKS = 500
WORKER_RECYCLE_MAX_RSS_BYTES = 1 * 1024 * 1024 * 1024  # 1 GiB VmRSS recycle threshold
PROVE_HARDKILL_GRACE_S = 0.15
CERT_VERIFY_SAFETY_CAP_S = 30.0
WORKER_REAP_WAIT_TIMEOUT_S = 5.0

CERTIFIED_STAGES = frozenset(
    {
        "REFL",
        "A6",
        "RULE1_SYNTACTIC",
        "RULE1_ATOM_SIMP",
        "RULE2_FF",
        "N1",
        "N1D_REFL",
        "N1D_A6",
        "N1D_RULE1_SYNTACTIC",
        "N1D_RULE1_ATOM_SIMP",
        "N1D_RULE2_FF",
        "N1D_N1",
        "N1F_CERT",
        "N1F_N1",
    }
)
CERTIFIED_TYPES = frozenset(
    {
        "A6_CARRY_AUTOMATON_POTENTIAL",
        "RULE1_SYNTACTIC_MINTERM_POLY",
        "RULE1_ATOM_SIMP_MINTERM_POLY",
        "RULE2_FALLING_FACTORIAL",
        "N1_LAYERED_SUBMODULE",
        "EQUATIONAL_PROOF_TREE",
    }
)

EXIT_PROVED_EQUAL = 0
EXIT_REFUTED = 10
EXIT_UNKNOWN = 20
EXIT_CERT_VALID = 0
EXIT_CERT_REJECTED = 1
EXIT_CLI_ERROR = 2


def _safe_cert_filename(qid: str) -> str:
    stem = re.sub(r"[^A-Za-z0-9._-]+", "_", str(qid)).strip("_")
    h = hashlib.sha256(str(qid).encode("utf-8")).hexdigest()[:10]
    if len(stem) > 80:
        stem = stem[:80]
    return f"{stem}_{h}.cert.json" if stem else f"q_{h}.cert.json"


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
# Internal Isolated Worker Loop (`--internal-worker-slot`)
# ---------------------------------------------------------------------------


def _run_worker_loop(slot_id: int, ipc_dir: Path) -> int:
    resource.setrlimit(resource.RLIMIT_AS, (WORKER_RLIMIT_AS_BYTES, WORKER_RLIMIT_AS_BYTES))
    emergency_reserve: Optional[bytearray] = bytearray(8 * 1024 * 1024)

    from src.a4x_wrapper import _load_snapshot
    from src.joint.common import confirm_counterexample
    from src.joint.dispatcher import prove_joint_pair
    from src.parser import ParseError, parse_pair
    from tools.verify_cert_standalone import parse_standalone, verify_cert_or_tree

    _load_snapshot()

    req_file = ipc_dir / f"slot_{slot_id}.req.json"
    cert_file = ipc_dir / f"slot_{slot_id}.cert.json"
    tasks_done = 0

    _write_stdout_line({"ready": True, "pid": os.getpid(), "slot": slot_id})

    while True:
        raw_ln = sys.stdin.buffer.readline()
        if not raw_ln:
            break
        ctrl = json.loads(raw_ln.decode("utf-8"))
        req_id = int(ctrl["id"])
        qid = f"req_{req_id}"
        w = 64
        t_req0 = time.perf_counter()

        try:
            req = json.loads(req_file.read_text(encoding="utf-8"))
            qid = str(req["qid"])
            obf = str(req["obf"])
            out_e = str(req["out"])
            w = int(req["width"])
            timeout_s = float(req["timeout_s"])
            allow_uncertified = bool(req.get("allow_uncertified", False))
            check_cert = bool(req.get("verify_cert", True))
            skip_entry_probes = bool(req.get("skip_entry_probes", False))

            r = prove_joint_pair(
                obf,
                out_e,
                w=w,
                timeout_s=timeout_s,
                qid=qid,
                emit_cert=True,
                skip_entry_probes=skip_entry_probes,
            )

            is_cert_stage = r.stage in CERTIFIED_STAGES
            has_cert_file = False
            cert_sha256: Optional[str] = None
            cert_verified: Optional[bool] = None
            cert_err: Optional[str] = None
            prove_ms = round(r.elapsed_ms, 3)
            verify_ms = 0.0

            if r.verdict == "PROVED_EQUAL":
                lang_err: Optional[str] = None
                try:
                    parse_standalone(obf, w)
                    parse_standalone(out_e, w)
                except Exception as exc:
                    lang_err = str(exc)

                if lang_err is not None:
                    out_rec: Dict[str, Any] = {
                        "qid": qid,
                        "verdict": "UNKNOWN",
                        "width": w,
                        "reason": f"outside_certificate_language:{lang_err}",
                        "stage": r.stage,
                        "cert_verified": None,
                        "ms": prove_ms,
                        "verify_ms": 0.0,
                        "total_wall_ms": prove_ms,
                        "_has_cert_file": False,
                    }
                elif is_cert_stage:
                    _write_stdout_line({"id": req_id, "phase": "VERIFYING"})
                    if r.cert_obj is None or r.cert_type not in CERTIFIED_TYPES:
                        cert_verified = False
                        cert_err = f"Missing or unexpected certificate object/type ({r.cert_type}) for certified stage {r.stage}"
                        out_rec = {
                            "qid": qid,
                            "verdict": "UNKNOWN",
                            "width": w,
                            "reason": f"cert_missing:{r.stage}",
                            "stage": r.stage,
                            "cert_verified": False,
                            "cert_error": cert_err,
                            "ms": prove_ms,
                            "verify_ms": 0.0,
                            "total_wall_ms": prove_ms,
                            "_has_cert_file": False,
                        }
                    else:
                        cert_json = json.dumps(r.cert_obj, separators=(",", ":"))
                        cert_file.write_text(cert_json, encoding="utf-8")
                        has_cert_file = True
                        cert_sha256 = hashlib.sha256(cert_json.encode("utf-8")).hexdigest()
                        if check_cert:
                            t_ver0 = time.perf_counter()
                            vr = verify_cert_or_tree(obf, out_e, w, r.cert_obj)
                            verify_ms = round((time.perf_counter() - t_ver0) * 1000.0, 3)
                            cert_verified = vr.ok
                            cert_err = vr.error
                        else:
                            cert_verified = None
                        total_wall_ms = round(prove_ms + verify_ms, 3)
                        if cert_verified is False:
                            out_rec = {
                                "qid": qid,
                                "verdict": "UNKNOWN",
                                "width": w,
                                "reason": f"cert_verification_failed:{cert_err}",
                                "stage": r.stage,
                                "cert_type": r.cert_type,
                                "cert_verified": False,
                                "cert_error": cert_err,
                                "ms": prove_ms,
                                "verify_ms": verify_ms,
                                "total_wall_ms": total_wall_ms,
                                "_has_cert_file": False,
                            }
                        else:
                            out_rec = {
                                "qid": qid,
                                "verdict": "PROVED_EQUAL",
                                "width": w,
                                "stage": r.stage,
                                "cert_type": r.cert_type,
                                "cert_sha256": cert_sha256,
                                "cert_verified": cert_verified,
                                "certified": bool(cert_verified is True),
                                "ms": prove_ms,
                                "verify_ms": verify_ms,
                                "total_wall_ms": total_wall_ms,
                                "_has_cert_file": has_cert_file,
                            }
                else:
                    if allow_uncertified:
                        out_rec = {
                            "qid": qid,
                            "verdict": "PROVED_EQUAL",
                            "width": w,
                            "stage": r.stage,
                            "cert_type": r.cert_type,
                            "cert_sha256": None,
                            "cert_verified": False,
                            "certified": False,
                            "ms": prove_ms,
                            "verify_ms": 0.0,
                            "total_wall_ms": prove_ms,
                            "_has_cert_file": False,
                        }
                    else:
                        out_rec = {
                            "qid": qid,
                            "verdict": "UNKNOWN",
                            "width": w,
                            "reason": f"uncertified_stage:{r.stage}",
                            "stage": r.stage,
                            "ms": prove_ms,
                            "verify_ms": 0.0,
                            "total_wall_ms": prove_ms,
                            "_has_cert_file": False,
                        }

            elif r.verdict == "REFUTED":
                cex_confirmed: Optional[Dict[str, int]] = None
                try:
                    d1, d2, names = parse_pair(obf, out_e)
                    cex_confirmed = confirm_counterexample(d1, d2, names, r.counterexample or {}, w)
                except ParseError:
                    cex_confirmed = None
                if cex_confirmed is None:
                    out_rec = {
                        "qid": qid,
                        "verdict": "UNKNOWN",
                        "width": w,
                        "reason": "unconfirmed_cex_guard",
                        "stage": r.stage,
                        "ms": prove_ms,
                        "verify_ms": 0.0,
                        "total_wall_ms": prove_ms,
                        "_has_cert_file": False,
                    }
                else:
                    out_rec = {
                        "qid": qid,
                        "verdict": "REFUTED",
                        "width": w,
                        "stage": r.stage,
                        "counterexample": cex_confirmed,
                        "ms": prove_ms,
                        "verify_ms": 0.0,
                        "total_wall_ms": prove_ms,
                        "_has_cert_file": False,
                    }

            else:
                unk_reason = r.reason or "unproved"
                out_rec = {
                    "qid": qid,
                    "verdict": "UNKNOWN",
                    "width": w,
                    "reason": unk_reason,
                    "stage": r.stage,
                    "ms": prove_ms,
                    "verify_ms": 0.0,
                    "total_wall_ms": prove_ms,
                    "_has_cert_file": False,
                }
                if unk_reason.startswith("outside_certificate_language:"):
                    out_rec["cert_verified"] = None

            tasks_done += 1
            rss_b = _current_rss_bytes()
            recycle = (tasks_done >= WORKER_RECYCLE_MAX_TASKS) or (rss_b > WORKER_RECYCLE_MAX_RSS_BYTES)
            _write_stdout_line({"id": req_id, "phase": "DONE", "recycle": recycle, "res": out_rec})
            if recycle:
                break

        except MemoryError:
            emergency_reserve = None
            _write_stdout_line({"id": req_id, "phase": "OOM"})
            os._exit(0)
        except Exception as exc:
            wall_ms = round((time.perf_counter() - t_req0) * 1000.0, 3)
            err_rec: Dict[str, Any] = {
                "qid": qid,
                "verdict": "UNKNOWN",
                "width": w,
                "reason": f"prover_internal_error:{type(exc).__name__}",
                "stage": "INTERNAL_ERROR",
                "ms": wall_ms,
                "verify_ms": 0.0,
                "total_wall_ms": wall_ms,
                "_has_cert_file": False,
            }
            tasks_done += 1
            rss_b = _current_rss_bytes()
            recycle = (tasks_done >= WORKER_RECYCLE_MAX_TASKS) or (rss_b > WORKER_RECYCLE_MAX_RSS_BYTES)
            _write_stdout_line({"id": req_id, "phase": "DONE", "recycle": recycle, "res": err_rec})
            if recycle:
                break

    return 0


class _CliWorkerSlot:
    """Process-group-isolated persistent worker slot (`start_new_session=True`, `RLIMIT_AS=4GiB`)."""

    def __init__(self, slot_id: int, ipc_dir: Path) -> None:
        self.slot_id = slot_id
        self.ipc_dir = ipc_dir
        self.req_file = ipc_dir / f"slot_{slot_id}.req.json"
        self.cert_file = ipc_dir / f"slot_{slot_id}.cert.json"
        self.proc: Optional[subprocess.Popen] = None
        self._rx_buf = bytearray()
        self._req_seq = 0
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
                "--internal-worker-slot",
                str(self.slot_id),
                "--internal-ipc-dir",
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
        self._rx_buf.clear()
        ln = self._readline_with_deadline(time.perf_counter() + 30.0)
        if not ln:
            self.close()
            raise RuntimeError(f"Worker slot {self.slot_id} failed readiness handshake")
        meta = json.loads(ln.decode("utf-8"))
        if not meta.get("ready"):
            self.close()
            raise RuntimeError(f"Worker slot {self.slot_id} invalid handshake: {meta}")

    def _reap_dead_worker_reason(self) -> str:
        proc = self.proc
        if proc is None:
            return "worker_died:status_unavailable"
        try:
            rc = proc.wait(timeout=WORKER_REAP_WAIT_TIMEOUT_S)
        except subprocess.TimeoutExpired:
            killed = False
            try:
                os.killpg(proc.pid, signal.SIGKILL)
                killed = True
            except Exception:
                try:
                    proc.kill()
                    killed = True
                except Exception:
                    killed = False
            try:
                proc.wait(timeout=WORKER_REAP_WAIT_TIMEOUT_S)
            except Exception:
                pass
            if killed:
                return "worker_died:killed_by_parent_after_eof"
            return "worker_died:status_unavailable"
        except Exception:
            return "worker_died:status_unavailable"
        if rc < 0:
            return f"worker_died:signal_{-rc}"
        return f"worker_died:exit_{rc}"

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
        self.req_file.unlink(missing_ok=True)
        self.cert_file.unlink(missing_ok=True)

    def _readline_with_deadline(self, deadline: float) -> Optional[bytes]:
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

    def run_task(self, req_payload: dict) -> Tuple[dict, Optional[str]]:
        if self.proc is None or self.proc.poll() is not None:
            self._spawn()
        self._req_seq += 1
        req_id = self._req_seq
        qid = str(req_payload["qid"])
        w = int(req_payload["width"])
        timeout_s = float(req_payload["timeout_s"])

        self.cert_file.unlink(missing_ok=True)
        self.req_file.write_text(json.dumps(req_payload, ensure_ascii=False), encoding="utf-8")
        t0 = time.perf_counter()
        self._send_ctrl({"id": req_id})

        def _fallback(reason: str, stage: str) -> Tuple[dict, Optional[str]]:
            wall_ms = round((time.perf_counter() - t0) * 1000.0, 3)
            self.close()
            return (
                {
                    "qid": qid,
                    "verdict": "UNKNOWN",
                    "width": w,
                    "reason": reason,
                    "stage": stage,
                    "ms": wall_ms,
                    "verify_ms": 0.0,
                    "total_wall_ms": wall_ms,
                },
                None,
            )

        ln1 = self._readline_with_deadline(t0 + timeout_s + PROVE_HARDKILL_GRACE_S)
        if ln1 is None:
            return _fallback("parent_hard_killed", "HARD_KILL")
        if ln1 == b"":
            return _fallback(self._reap_dead_worker_reason(), "WORKER_DIED")

        msg1 = json.loads(ln1.decode("utf-8"))
        if msg1.get("phase") == "OOM":
            return _fallback("child_oom_killed", "CHILD_OOM")

        if msg1.get("phase") == "VERIFYING":
            ln2 = self._readline_with_deadline(time.perf_counter() + CERT_VERIFY_SAFETY_CAP_S)
            if ln2 is None:
                return _fallback("parent_hard_killed", "HARD_KILL")
            if ln2 == b"":
                return _fallback(self._reap_dead_worker_reason(), "WORKER_DIED")
            msg_done = json.loads(ln2.decode("utf-8"))
            if msg_done.get("phase") == "OOM":
                return _fallback("child_oom_killed", "CHILD_OOM")
        else:
            msg_done = msg1

        res = dict(msg_done["res"])
        cert_json: Optional[str] = None
        if res.pop("_has_cert_file", False):
            cert_json = self.cert_file.read_text(encoding="utf-8")
            self.cert_file.unlink(missing_ok=True)

        if msg_done.get("recycle"):
            self.close()
        return res, cert_json


# ---------------------------------------------------------------------------
# Public Subcommands (`prove`, `verify-cert`, `batch`)
# ---------------------------------------------------------------------------


def cmd_prove(args: argparse.Namespace) -> int:
    if args.width < 1:
        sys.stderr.write("Error: --width must be >= 1\n")
        return EXIT_CLI_ERROR
    if args.timeout_s <= 0:
        sys.stderr.write("Error: --timeout-s must be > 0\n")
        return EXIT_CLI_ERROR

    ipc_root = Path(tempfile.mkdtemp(prefix="mba_equiv_prove_"))
    slot: Optional[_CliWorkerSlot] = None
    try:
        slot = _CliWorkerSlot(0, ipc_root)
        res, cert_json = slot.run_task(
            {
                "qid": "cli_prove",
                "obf": args.obf,
                "out": args.out,
                "width": args.width,
                "timeout_s": args.timeout_s,
                "allow_uncertified": args.allow_uncertified,
                "verify_cert": not args.no_verify_cert,
                "skip_entry_probes": bool(args.disable_entry_probes),
            }
        )
    finally:
        if slot is not None:
            slot.close()
        shutil.rmtree(ipc_root, ignore_errors=True)

    res.pop("qid", None)
    if res["verdict"] == "PROVED_EQUAL" and cert_json is not None:
        if args.cert_out is not None:
            out_p = Path(args.cert_out)
            try:
                out_p.parent.mkdir(parents=True, exist_ok=True)
                if out_p.name.endswith(".gz"):
                    with out_p.open("wb") as raw_f, gzip.GzipFile(
                        filename="", mode="wb", fileobj=raw_f, compresslevel=6, mtime=0
                    ) as gf:
                        gf.write((cert_json + "\n").encode("utf-8"))
                else:
                    out_p.write_text(cert_json + "\n", encoding="utf-8")
            except OSError as exc:
                sys.stderr.write(f"Error writing certificate to {out_p}: {exc}\n")
                return EXIT_CLI_ERROR
            res["cert_path"] = str(out_p)
        else:
            res["cert_path"] = None
        if args.inline_cert:
            res["certificate"] = json.loads(cert_json)

    print(json.dumps(res, separators=(",", ":"), ensure_ascii=False))
    if res["verdict"] == "PROVED_EQUAL":
        return EXIT_PROVED_EQUAL
    if res["verdict"] == "REFUTED":
        return EXIT_REFUTED
    return EXIT_UNKNOWN


def cmd_verify_cert(args: argparse.Namespace) -> int:
    from tools.verify_cert_standalone import verify_cert_or_tree

    if args.width < 1:
        sys.stderr.write("Error: --width must be >= 1\n")
        return EXIT_CLI_ERROR
    vr = verify_cert_or_tree(args.obf, args.out, args.width, args.cert)
    print(json.dumps({"ok": vr.ok, "error": vr.error}, separators=(",", ":"), ensure_ascii=False))
    return EXIT_CERT_VALID if vr.ok else EXIT_CERT_REJECTED


def _open_input_jsonl(path_str: str) -> TextIO:
    if path_str == "-":
        return sys.stdin
    p = Path(path_str)
    if p.name.endswith(".gz"):
        return gzip.open(p, "rt", encoding="utf-8")  # type: ignore[return-value]
    return p.open("r", encoding="utf-8")


def cmd_batch(args: argparse.Namespace) -> int:
    if args.workers < 1:
        sys.stderr.write("Error: --workers must be >= 1\n")
        return EXIT_CLI_ERROR
    if args.width < 1 or args.timeout_s <= 0:
        sys.stderr.write("Error: --width must be >= 1 and --timeout-s must be > 0\n")
        return EXIT_CLI_ERROR

    try:
        fin = _open_input_jsonl(args.input)
    except OSError as exc:
        sys.stderr.write(f"Error opening input {args.input}: {exc}\n")
        return EXIT_CLI_ERROR

    tasks: List[dict] = []
    try:
        for line_no, raw_ln in enumerate(fin, start=1):
            s = raw_ln.strip()
            if not s:
                continue
            try:
                row = json.loads(s)
            except Exception as exc:
                sys.stderr.write(f"Malformed JSON on line {line_no}: {exc}\n")
                return EXIT_CLI_ERROR
            if not isinstance(row, dict) or not isinstance(row.get("obf"), str) or not isinstance(row.get("out"), str):
                sys.stderr.write(f"Input line {line_no} must be a JSON object with string 'obf' and 'out'\n")
                return EXIT_CLI_ERROR
            w_row = row.get("width", args.width)
            if not isinstance(w_row, int) or isinstance(w_row, bool) or w_row < 1:
                sys.stderr.write(f"Invalid width on line {line_no}: {w_row!r}\n")
                return EXIT_CLI_ERROR
            qid = str(row.get("qid", f"row_{line_no}"))
            tasks.append(
                {
                    "qid": qid,
                    "obf": row["obf"],
                    "out": row["out"],
                    "width": w_row,
                    "timeout_s": args.timeout_s,
                    "allow_uncertified": args.allow_uncertified,
                    "verify_cert": not args.no_verify_certs,
                    "skip_entry_probes": bool(args.disable_entry_probes),
                }
            )
    finally:
        if fin is not sys.stdin:
            fin.close()

    cert_dir_p = Path(args.cert_dir) if args.cert_dir else None
    if cert_dir_p is not None:
        cert_dir_p.mkdir(parents=True, exist_ok=True)

    gz_writer: Optional[gzip.GzipFile] = None
    gz_raw_fh: Optional[Any] = None
    gz_path_str: Optional[str] = None
    gz_line_idx = 0
    if args.cert_jsonl_gz:
        gzp = Path(args.cert_jsonl_gz)
        gzp.parent.mkdir(parents=True, exist_ok=True)
        gz_raw_fh = gzp.open("wb")
        gz_writer = gzip.GzipFile(filename="", mode="wb", fileobj=gz_raw_fh, compresslevel=6, mtime=0)
        gz_path_str = str(gzp)

    try:
        fout: TextIO = sys.stdout if args.output == "-" else Path(args.output).open("w", encoding="utf-8")
    except OSError as exc:
        if gz_writer is not None:
            gz_writer.close()
            gz_raw_fh.close()
        sys.stderr.write(f"Error opening output {args.output}: {exc}\n")
        return EXIT_CLI_ERROR

    n_workers = min(args.workers, max(1, len(tasks)))
    ipc_root = Path(tempfile.mkdtemp(prefix="mba_equiv_batch_"))
    slots: List[_CliWorkerSlot] = []
    any_cert_fail = False

    try:
        if tasks:
            slots = [_CliWorkerSlot(i, ipc_root) for i in range(n_workers)]
            slot_q: queue.Queue[_CliWorkerSlot] = queue.Queue()
            for sl in slots:
                slot_q.put(sl)

            def _exec_one(t_payload: dict) -> Tuple[dict, Optional[str]]:
                sl = slot_q.get()
                try:
                    return sl.run_task(t_payload)
                finally:
                    slot_q.put(sl)

            with ThreadPoolExecutor(max_workers=n_workers) as ex:
                for res, cert_json in ex.map(_exec_one, tasks):
                    if res.get("cert_verified") is False and "cert_error" in res:
                        any_cert_fail = True
                    cpath: Optional[str] = None
                    if res["verdict"] == "PROVED_EQUAL" and cert_json is not None:
                        if cert_dir_p is not None:
                            cp = cert_dir_p / _safe_cert_filename(res["qid"])
                            cp.write_text(cert_json + "\n", encoding="utf-8")
                            cpath = str(cp)
                        if gz_writer is not None and gz_path_str is not None:
                            gz_line_idx += 1
                            gz_writer.write((cert_json + "\n").encode("utf-8"))
                            cpath = f"{gz_path_str}#{gz_line_idx}"
                    res["cert_path"] = cpath
                    fout.write(json.dumps(res, separators=(",", ":"), ensure_ascii=False) + "\n")
                    fout.flush()
    finally:
        for sl in slots:
            sl.close()
        shutil.rmtree(ipc_root, ignore_errors=True)
        if gz_writer is not None:
            gz_writer.close()
            gz_raw_fh.close()
        if fout is not sys.stdout:
            fout.close()

    return EXIT_CERT_REJECTED if any_cert_fail else 0


def build_parser() -> argparse.ArgumentParser:
    ap = argparse.ArgumentParser(
        prog="mba_equiv_cli.py",
        description="Certified non-SMT Mixed Boolean-Arithmetic (MBA) equivalence prover and standalone verifier.",
    )
    ap.add_argument("--internal-worker-slot", type=int, default=None, help=argparse.SUPPRESS)
    ap.add_argument("--internal-ipc-dir", type=str, default=None, help=argparse.SUPPRESS)

    sub = ap.add_subparsers(dest="subcommand")

    p_prove = sub.add_parser(
        "prove",
        help="Prove equivalence of a single (obf, out) pair (exit: 0=PROVED_EQUAL, 10=REFUTED, 20=UNKNOWN, 2=error).",
    )
    p_prove.add_argument("--obf", required=True, help="Obfuscated / LHS expression string")
    p_prove.add_argument("--out", required=True, help="Simplified / RHS expression string")
    p_prove.add_argument("--width", type=int, default=64, help="Bitvector width w >= 1 (default: 64)")
    p_prove.add_argument("--timeout-s", type=float, default=10.0, help="Per-pair single-threaded timeout in seconds")
    p_prove.add_argument("--cert-out", default=None, help="Optional path (.json or .json.gz) to write certificate")
    p_prove.add_argument("--inline-cert", action="store_true", help="Include full certificate object in stdout JSON")
    p_prove.add_argument(
        "--allow-uncertified",
        action="store_true",
        help="Also report PROVED_EQUAL from uncertified fallback stages (N1 / N1d / A4x) with certified=false",
    )
    p_prove.add_argument(
        "--no-verify-cert",
        action="store_true",
        help="Skip online self-check via tools/verify_cert_standalone.py",
    )
    p_prove.add_argument(
        "--disable-entry-probes",
        action="store_true",
        help="Disable entry counterexample probe shortcuts (negative-control evaluation mode)",
    )

    p_ver = sub.add_parser(
        "verify-cert",
        help="Independently verify a certificate file (exit: 0=valid, 1=rejected, 2=error).",
    )
    p_ver.add_argument("--obf", required=True, help="Obfuscated / LHS expression string")
    p_ver.add_argument("--out", required=True, help="Simplified / RHS expression string")
    p_ver.add_argument("--width", type=int, default=64, help="Bitvector width w >= 1 (default: 64)")
    p_ver.add_argument("--cert", required=True, help="Path to JSON or .json.gz certificate file")

    p_batch = sub.add_parser(
        "batch",
        help="Batch-process JSONL pairs with process-group hard-kill & 4 GiB isolation (exit: 0=ok, 1=cert_fail, 2=error).",
    )
    p_batch.add_argument("--input", "-i", required=True, help="Input JSONL (.jsonl or .jsonl.gz, or '-' for stdin)")
    p_batch.add_argument("--output", "-o", default="-", help="Output JSONL path (default: '-' for stdout)")
    p_batch.add_argument("--width", type=int, default=64, help="Default bitvector width when omitted in JSONL row")
    p_batch.add_argument("--workers", type=int, default=1, help="Number of isolated worker processes (default: 1)")
    p_batch.add_argument("--timeout-s", type=float, default=10.0, help="Per-pair timeout in seconds (default: 10.0)")
    p_batch.add_argument("--cert-dir", default=None, help="Optional directory to write per-item .cert.json files")
    p_batch.add_argument("--cert-jsonl-gz", default=None, help="Optional .jsonl.gz file to stream emitted certificates")
    p_batch.add_argument("--allow-uncertified", action="store_true", help="Also allow uncertified fallback stages")
    p_batch.add_argument("--no-verify-certs", action="store_true", help="Skip online standalone certificate verification")
    p_batch.add_argument(
        "--disable-entry-probes",
        action="store_true",
        help="Disable entry counterexample probe shortcuts (negative-control evaluation mode)",
    )

    return ap


def main(argv: Optional[Sequence[str]] = None) -> int:
    ap = build_parser()
    args = ap.parse_args(argv)

    if args.internal_worker_slot is not None:
        assert args.internal_ipc_dir is not None
        return _run_worker_loop(int(args.internal_worker_slot), Path(args.internal_ipc_dir))

    if args.subcommand == "prove":
        return cmd_prove(args)
    if args.subcommand == "verify-cert":
        return cmd_verify_cert(args)
    if args.subcommand == "batch":
        return cmd_batch(args)

    ap.print_help(sys.stderr)
    return EXIT_CLI_ERROR


if __name__ == "__main__":
    raise SystemExit(main())
