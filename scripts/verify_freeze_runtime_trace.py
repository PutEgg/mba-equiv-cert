#!/usr/bin/env python3
"""Runtime Audit-Hook Cross-Check & Self-Test for `results/j3d/FREEZE_MANIFEST.json` (`DIRECTIVE_08A2` §5.3).

Satisfies all three §5.3 requirements + the `.pyc` cache warning (`L166-171`):
  1. Modifies zero bytes of the 4 forbidden files (`tools/verify_cert_standalone.py`,
     `tools/verify_cert_standalone.mjs`, `docs/CERTIFICATE_FORMAT.md`, `scripts/mba_equiv_cli.py`).
  2. Injects a temporary `sitecustomize.py` outside the repository via `PYTHONPATH` that registers
     `sys.addaudithook` at interpreter startup across parent and all spawned child worker processes.
     Every event is flushed immediately via an unbuffered atomic kernel `os.open(..., O_APPEND)` +
     `os.write` + `os.close` syscall, so workers terminated abruptly via `os.killpg(..., SIGKILL)`
     or `os._exit()` still leave a complete trace on disk.
  3. Defeats the `__pycache__/*.pyc` loophole by hooking BOTH:
       - `event == "exec"`: inspects `code_obj.co_filename` (which CPython sets to the canonical
         `.py` source path even when deserializing from a warm `.pyc`, BEFORE executing module code);
       - `event == "open"`: maps `<dir>/__pycache__/<stem>.cpython-<tag>.pyc` back to `<dir>/<stem>.py`
         while also recording direct opens of in-repo files.
  4. Runs an automated positive self-test proving that an unlisted in-repo `.py` module (`scripts/upstream_repos.py`)
     is caught and flagged as `UNLISTED` even when pre-compiled to `__pycache__/*.pyc` AND when the
     child process immediately kills itself with `os.kill(os.getpid(), signal.SIGKILL)`.
"""

from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import py_compile
import signal
import subprocess
import sys
import tempfile
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

ROOT = Path(__file__).resolve().parent.parent
DEFAULT_MANIFEST = ROOT / "results" / "j3d" / "FREEZE_MANIFEST.json"
DEFAULT_OUT = ROOT / "results" / "j3d" / "sec5_runtime_trace_verification.json"

SITECUSTOMIZE_SOURCE = r'''import os
import re
import sys
import threading

_LOG_PATH = os.environ.get("MBA_FREEZE_AUDIT_LOG", "")
_REPO_ROOT = os.environ.get("MBA_FREEZE_REPO_ROOT", "")
if _LOG_PATH and _REPO_ROOT:
    _REPO_REAL = os.path.realpath(_REPO_ROOT)
    _REPO_PREFIX = _REPO_REAL + os.sep
    _PYC_RE = re.compile(r"^(.*)/__pycache__/([^/]+)\.cpython-[0-9]+(?:\.opt-[0-9]+)?\.pyc$")
    _OS_OPEN = os.open
    _OS_WRITE = os.write
    _OS_CLOSE = os.close
    _OS_GETPID = os.getpid
    _REALPATH = os.path.realpath
    _FLAGS = os.O_WRONLY | os.O_CREAT | os.O_APPEND
    _TLS = threading.local()
    _SEEN = set()

    def _emit_rel(ev_name, raw_path):
        if not raw_path or raw_path.startswith("<"):
            return
        rp = _REALPATH(raw_path).replace("\\", "/")
        m = _PYC_RE.match(rp)
        if m:
            rp = m.group(1) + "/" + m.group(2) + ".py"
        if not rp.startswith(_REPO_PREFIX.replace("\\", "/")):
            return
        rel = rp[len(_REPO_PREFIX):]
        if rel.startswith(".venv/") or rel.startswith(".git/") or "/__pycache__/" in ("/" + rel):
            return
        pid = _OS_GETPID()
        key = (pid, rel)
        if key in _SEEN:
            return
        _SEEN.add(key)
        fd = _OS_OPEN(_LOG_PATH, _FLAGS, 0o600)
        try:
            _OS_WRITE(fd, (str(pid) + "\t" + ev_name + "\t" + rel + "\n").encode("utf-8", "replace"))
        finally:
            _OS_CLOSE(fd)

    def _audit_hook(event, args):
        if event not in ("exec", "open"):
            return
        if getattr(_TLS, "busy", False):
            return
        _TLS.busy = True
        try:
            if event == "exec" and args:
                co = args[0]
                fn = getattr(co, "co_filename", None)
                if isinstance(fn, str):
                    _emit_rel("exec", fn)
            elif event == "open" and args:
                p = args[0]
                if isinstance(p, bytes):
                    try:
                        p = p.decode("utf-8", "replace")
                    except Exception:
                        p = None
                elif hasattr(p, "__fspath__"):
                    try:
                        p = os.fspath(p)
                    except Exception:
                        p = None
                if isinstance(p, str):
                    _emit_rel("open", p)
        except Exception:
            pass
        finally:
            _TLS.busy = False

    sys.addaudithook(_audit_hook)
'''


def run_traced_subprocess(
    cmd: Sequence[str],
    repo_root: Path = ROOT,
    allowed_transient_prefixes: Sequence[str] = (),
    manifest_paths: Optional[Set[str]] = None,
) -> Dict[str, Any]:
    """Execute `cmd` with external `sitecustomize.py` audit hook and classify all touched in-repo files."""
    with tempfile.TemporaryDirectory(prefix="mba_freeze_audit_") as hook_dir:
        hook_p = Path(hook_dir)
        (hook_p / "sitecustomize.py").write_text(SITECUSTOMIZE_SOURCE, encoding="utf-8")
        trace_log = hook_p / "audit_trace.tsv"
        trace_log.write_text("", encoding="utf-8")

        env = dict(os.environ)
        old_pp = env.get("PYTHONPATH", "")
        env["PYTHONPATH"] = f"{hook_p}{os.pathsep}{old_pp}" if old_pp else str(hook_p)
        env["MBA_FREEZE_AUDIT_LOG"] = str(trace_log)
        env["MBA_FREEZE_REPO_ROOT"] = str(repo_root.resolve())

        proc = subprocess.run(list(cmd), cwd=repo_root, env=env, capture_output=True, text=True, check=False)

        touched_all: Set[str] = set()
        pids_seen: Set[int] = set()
        events_count = 0
        for raw in trace_log.read_text(encoding="utf-8", errors="replace").splitlines():
            parts = raw.split("\t", 2)
            if len(parts) != 3:
                continue
            events_count += 1
            pids_seen.add(int(parts[0]))
            touched_all.add(parts[2])

    allowed_pref = tuple(allowed_transient_prefixes)
    touched_repo = sorted(
        rel for rel in touched_all if not (allowed_pref and rel.startswith(allowed_pref))
    )
    unlisted = (
        sorted(rel for rel in touched_repo if rel not in manifest_paths)
        if manifest_paths is not None
        else []
    )
    return {
        "cmd": list(cmd),
        "returncode": proc.returncode,
        "distinct_pids_traced": len(pids_seen),
        "raw_events_logged": events_count,
        "touched_repo_files_count": len(touched_repo),
        "touched_repo_files": touched_repo,
        "unlisted_repo_files_count": len(unlisted),
        "unlisted_repo_files": unlisted,
        "stderr_tail": (proc.stderr or "")[-500:],
    }


def run_verification_and_selftest(manifest_path: Path = DEFAULT_MANIFEST) -> Dict[str, Any]:
    doc = json.loads(manifest_path.read_text(encoding="utf-8"))
    manifest_rel_set: Set[str] = {str(e["path"]) for e in doc["files"]}

    # 1. Positive Self-Test A & B: deliberately import unlisted `scripts/upstream_repos.py`
    #    with warm `__pycache__/*.pyc` AND immediate `SIGKILL` (`os.kill(os.getpid(), signal.SIGKILL)`).
    unlisted_target = ROOT / "scripts" / "upstream_repos.py"
    assert unlisted_target.is_file(), "Expected scripts/upstream_repos.py to exist for self-test"
    assert "scripts/upstream_repos.py" not in manifest_rel_set, (
        "scripts/upstream_repos.py must not be in FREEZE_MANIFEST.json for positive unlisted-file self-test"
    )
    pyc_path = Path(py_compile.compile(str(unlisted_target), doraise=True))
    assert pyc_path.is_file() and "__pycache__" in pyc_path.parts

    selftest_code = (
        "import os, signal, sys\n"
        f"sys.path.insert(0, {str(ROOT)!r})\n"
        "import scripts.upstream_repos\n"
        "os.kill(os.getpid(), signal.SIGKILL)\n"
    )
    selftest_res = run_traced_subprocess(
        [sys.executable, "-c", selftest_code],
        repo_root=ROOT,
        manifest_paths=manifest_rel_set,
    )
    assert selftest_res["returncode"] == -int(signal.SIGKILL), (
        f"Self-test expected SIGKILL (-9), got rc={selftest_res['returncode']}"
    )
    assert "scripts/upstream_repos.py" in selftest_res["unlisted_repo_files"], (
        f"Audit hook FAILED to catch warm-.pyc + SIGKILL unlisted module: {selftest_res}"
    )

    # 2. Trace `mba_equiv_cli.py batch` + `run_08b_exam.py` across all code paths (all 4 routes + A4X snapshot + SMT)
    probe_rows = [
        {"qid": "tr_refl", "obf": "x + y", "out": "x + y", "width": 64},
        {"qid": "tr_a6", "obf": "(x ^ y) + 2 * (x & y)", "out": "x + y", "width": 64},
        {"qid": "tr_r1", "obf": "((x & y) + (x | y))", "out": "x + y", "width": 64},
        {"qid": "tr_r2", "obf": "(x + 1) * (x + 1) - 1", "out": "x * x + 2 * x", "width": 64},
        {"qid": "tr_n1", "obf": "(x * y) + ((x * y) ^ z) - ((x * y) ^ z)", "out": "x * y", "width": 64},
        {
            "qid": "tr_n1f_comm",
            "obf": "((y * x) ^ z) + 2 * (z & (x * y))",
            "out": "(x * y) + z",
            "width": 64,
        },
        {"qid": "tr_a4x_s_tag", "obf": "(x >> 3) + (y >> 3) - (y >> 3)", "out": "x >> 3", "width": 64},
        {"qid": "tr_w8_omi", "obf": "((y * x) | z) + ((x * y) & z)", "out": "(x * y) + z", "width": 8},
    ]

    with tempfile.TemporaryDirectory(prefix="mba_trace_probe_") as work_td:
        wp = Path(work_td)
        in_jsonl = wp / "probe_input.jsonl"
        in_jsonl.write_text("\n".join(json.dumps(r) for r in probe_rows) + "\n", encoding="utf-8")

        cli_trace = run_traced_subprocess(
            [
                sys.executable,
                str(ROOT / "scripts" / "mba_equiv_cli.py"),
                "batch",
                "--input",
                str(in_jsonl),
                "--output",
                str(wp / "cli_out.jsonl"),
                "--cert-jsonl-gz",
                str(wp / "cli_certs.jsonl.gz"),
                "--allow-uncertified",
                "--workers",
                "2",
                "--timeout-s",
                "10.0",
            ],
            repo_root=ROOT,
            manifest_paths=manifest_rel_set,
        )
        if cli_trace["returncode"] != 0 or cli_trace["unlisted_repo_files"]:
            raise RuntimeError(f"CLI runtime trace failed or touched unlisted repo files: {cli_trace}")

        rel_manifest = str(manifest_path.resolve().relative_to(ROOT.resolve()))
        exam_trace = run_traced_subprocess(
            [
                sys.executable,
                str(ROOT / "scripts" / "run_08b_exam.py"),
                "--input",
                str(in_jsonl),
                "--out-dir",
                str(wp / "exam_out"),
                "--freeze-manifest",
                rel_manifest,
                "--ignore-load-gate",
                "--workers",
                "2",
                "--smt-workers",
                "2",
                "--timeout-s",
                "10.0",
                "--smt-solvers",
                "bitwuzla,z3",
                "--smt-timeout-s",
                "5.0",
            ],
            repo_root=ROOT,
            allowed_transient_prefixes=(rel_manifest,),
            manifest_paths=manifest_rel_set,
        )
        if exam_trace["returncode"] != 0 or exam_trace["unlisted_repo_files"]:
            raise RuntimeError(f"Exam runtime trace failed or touched unlisted repo files: {exam_trace}")

    # Verify dynamically imported snapshot modules were actually observed at runtime!
    snap_observed = [
        p for p in cli_trace["touched_repo_files"] if p.startswith("third_party/mba_neurosym_snapshot/")
    ]
    assert snap_observed, "Expected runtime trace to observe dynamically imported A4X snapshot modules!"

    return {
        "manifest_verified": str(manifest_path.relative_to(ROOT)),
        "manifest_total_files": len(manifest_rel_set),
        "positive_selftest_warm_pyc_plus_sigkill": {
            "target_unlisted_module": "scripts/upstream_repos.py",
            "precompiled_pyc_path": str(pyc_path.relative_to(ROOT)),
            "child_returncode": selftest_res["returncode"],
            "caught_unlisted_files": selftest_res["unlisted_repo_files"],
            "passed": True,
        },
        "mba_equiv_cli_batch_trace": {
            "returncode": cli_trace["returncode"],
            "distinct_pids_traced": cli_trace["distinct_pids_traced"],
            "touched_repo_files_count": cli_trace["touched_repo_files_count"],
            "dynamically_loaded_snapshot_files_observed": snap_observed,
            "touched_repo_files": cli_trace["touched_repo_files"],
            "unlisted_repo_files": cli_trace["unlisted_repo_files"],
        },
        "run_08b_exam_end_to_end_trace": {
            "returncode": exam_trace["returncode"],
            "distinct_pids_traced": exam_trace["distinct_pids_traced"],
            "touched_repo_files_count": exam_trace["touched_repo_files_count"],
            "touched_repo_files": exam_trace["touched_repo_files"],
            "unlisted_repo_files": exam_trace["unlisted_repo_files"],
        },
    }


def main() -> int:
    ap = argparse.ArgumentParser(description="Verify FREEZE_MANIFEST.json runtime import/open closure via sys.addaudithook.")
    ap.add_argument("--manifest", default=str(DEFAULT_MANIFEST), help="Path to FREEZE_MANIFEST.json")
    ap.add_argument("--output", default=str(DEFAULT_OUT), help="Output verification JSON path")
    args = ap.parse_args()

    res = run_verification_and_selftest(Path(args.manifest))
    out_p = Path(args.output)
    out_p.parent.mkdir(parents=True, exist_ok=True)
    out_p.write_text(json.dumps(res, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(
        json.dumps(
            {
                "selftest_passed": res["positive_selftest_warm_pyc_plus_sigkill"]["passed"],
                "cli_pids": res["mba_equiv_cli_batch_trace"]["distinct_pids_traced"],
                "cli_unlisted": res["mba_equiv_cli_batch_trace"]["unlisted_repo_files"],
                "exam_pids": res["run_08b_exam_end_to_end_trace"]["distinct_pids_traced"],
                "exam_unlisted": res["run_08b_exam_end_to_end_trace"]["unlisted_repo_files"],
            },
            indent=2,
        )
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
