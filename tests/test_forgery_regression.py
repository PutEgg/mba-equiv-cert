"""Regression tests for the adversarial certificate checker suite (tests/forgery_regression/)."""

from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import resource
import shutil
import subprocess
import sys
from typing import Any, Dict, List

import pytest

ROOT = Path(__file__).resolve().parent.parent
SUITE_DIR = ROOT / "tests" / "forgery_regression"
PY_CHECKER = ROOT / "tools" / "verify_cert_standalone.py"
JS_CHECKER = ROOT / "tools" / "verify_cert_standalone.mjs"
CASE_TIMEOUT_S = 10.0

NONEQUAL_TAGS = frozenset({"no", "no(QF_BV)", "no(dec)", "undef", "invalid"})


def _set_py_rlimit() -> None:
    cap = 4 * 1024 * 1024 * 1024
    try:
        resource.setrlimit(resource.RLIMIT_AS, (cap, cap))
    except Exception:
        pass


def _invoke_checker(cmd: List[str], apply_rlimit: bool, timeout_s: float = CASE_TIMEOUT_S) -> Dict[str, Any]:
    try:
        p = subprocess.run(
            cmd,
            capture_output=True,
            timeout=timeout_s,
            preexec_fn=_set_py_rlimit if apply_rlimit else None,
            check=False,
        )
        return {
            "exit_code": p.returncode,
            "stdout": p.stdout.decode("utf-8", errors="replace"),
            "stderr": p.stderr.decode("utf-8", errors="replace"),
            "timeout": False,
        }
    except subprocess.TimeoutExpired as exc:
        return {
            "exit_code": -9,
            "stdout": (exc.stdout or b"").decode("utf-8", errors="replace"),
            "stderr": (exc.stderr or b"").decode("utf-8", errors="replace"),
            "timeout": True,
        }


def _classify(res: Dict[str, Any], is_batch: bool, exit_code_only: bool = False) -> str:
    if res["timeout"]:
        return "TIMEOUT"
    if exit_code_only:
        if "Traceback" in res["stderr"]:
            return f"CRASH(exit={res['exit_code']})"
        return f"EXIT_CODE({res['exit_code']})"
    if not is_batch:
        if res["exit_code"] == 0:
            j = json.loads(res["stdout"].strip())
            if j.get("ok") is True and "error" in j:
                return "ACCEPT"
            return "EXIT0_BAD_JSON"
        if res["exit_code"] == 2:
            return "CLI_ERR(2)"
        if "Traceback" in res["stderr"] or not res["stdout"].strip():
            return f"CRASH(exit={res['exit_code']})"
        j = json.loads(res["stdout"].strip())
        if j.get("ok") is False and isinstance(j.get("error"), str):
            return "REJECT"
        return f"OTHER(exit={res['exit_code']})"

    if res["exit_code"] != 0 or "Traceback" in res["stderr"]:
        return f"CRASH(exit={res['exit_code']})"
    verdicts: List[str] = []
    for ln in res["stdout"].splitlines():
        if not ln.strip():
            continue
        j = json.loads(ln)
        assert isinstance(j.get("ok"), bool)
        verdicts.append("ACCEPT" if j["ok"] else "REJECT")
    return "BATCH[" + ",".join(verdicts) + "]"


def _load_cases(include_slow: bool = False) -> List[Path]:
    dirs = sorted([d for d in SUITE_DIR.iterdir() if d.is_dir()])
    assert len(dirs) >= 364, f"Expected >= 364 regression cases, found {len(dirs)}"
    if include_slow:
        return dirs
    out: List[Path] = []
    for d in dirs:
        meta = json.loads((d / "case.json").read_text(encoding="utf-8"))
        if not meta.get("slow", False):
            out.append(d)
    return out


def _materialize_runtime_files(work_dir: Path, meta: Dict[str, Any]) -> None:
    rg = meta.get("runtime_generate")
    if not rg:
        return
    assert rg["recipe"] == "prefix_plus_trailing_spaces_newline"
    raw = rg["prefix"].encode("utf-8") + (b" " * int(rg["trailing_spaces"])) + b"\n"
    assert len(raw) == int(rg["expected_bytes"])
    assert hashlib.sha256(raw).hexdigest() == rg["expected_sha256"]
    (work_dir / rg["filename"]).write_bytes(raw)


def _run_suite_with_checker(runner_prefix: List[str], apply_rlimit: bool, tmp_path: Path) -> Dict[str, str]:
    include_slow = os.environ.get("MBA_RUN_SLOW_TESTS") == "1"
    verdicts: Dict[str, str] = {}
    for cdir in _load_cases(include_slow=include_slow):
        cid = cdir.name
        work_dir = tmp_path / cid
        shutil.copytree(cdir, work_dir)
        meta = json.loads((work_dir / "case.json").read_text(encoding="utf-8"))
        _materialize_runtime_files(work_dir, meta)
        is_batch = bool(meta["is_batch"])
        exit_code_only = bool(meta.get("exit_code_only", False))
        timeout_s = float(meta.get("timeout_s", CASE_TIMEOUT_S))
        if "cli_args" in meta:
            cert_file = work_dir / ("cert.json.gz" if (work_dir / "cert.json.gz").exists() else "cert.json")
            cmd = [*runner_prefix, *(str(a).replace("<CERT>", str(cert_file)) for a in meta["cli_args"])]
        elif is_batch:
            bf_name = meta.get("batch_file") or (
                "batch.jsonl.gz" if (work_dir / "batch.jsonl.gz").exists() else "batch.jsonl"
            )
            cmd = [*runner_prefix, "--batch-jsonl", str(work_dir / bf_name)]
        else:
            cert_file = work_dir / ("cert.json.gz" if (work_dir / "cert.json.gz").exists() else "cert.json")
            cmd = [
                *runner_prefix,
                "--obf",
                str(meta["obf"]),
                "--out",
                str(meta["out"]),
                "--width",
                str(meta["width"]),
                "--cert",
                str(cert_file),
            ]
        res = _invoke_checker(cmd, apply_rlimit=apply_rlimit, timeout_s=timeout_s)
        v = _classify(res, is_batch=is_batch, exit_code_only=exit_code_only)
        assert v == meta["expected_post_fix"], (
            f"Case {cid} ({meta['description']}): expected {meta['expected_post_fix']}, got {v} "
            f"(stderr={res['stderr'][:200]!r}, stdout={res['stdout'][:200]!r})"
        )
        if meta["pair_equal"] in NONEQUAL_TAGS:
            assert v == "REJECT", f"Non-equal case {cid} was not rejected: {v}"
        if cid in ("0_01", "0_02", "0_03", "0_04"):
            assert v == "ACCEPT", f"Baseline seed {cid} must remain accepted"
        verdicts[cid] = v
    return verdicts


def test_forgery_regression_python_checker(tmp_path: Path) -> None:
    verdicts = _run_suite_with_checker([sys.executable, str(PY_CHECKER)], apply_rlimit=True, tmp_path=tmp_path)
    assert len(verdicts) >= 359


def test_forgery_regression_nodejs_checker_and_exact_agreement(tmp_path: Path) -> None:
    node_exe = shutil.which("node")
    if node_exe is None:
        pytest.skip(
            "Node.js binary ('node') not found in PATH; skipping Node.js standalone checker half of forgery regression suite."
        )
    py_verdicts = _run_suite_with_checker(
        [sys.executable, str(PY_CHECKER)], apply_rlimit=True, tmp_path=tmp_path / "py"
    )
    js_verdicts = _run_suite_with_checker(
        [node_exe, str(JS_CHECKER)], apply_rlimit=False, tmp_path=tmp_path / "js"
    )
    divergences = [cid for cid in sorted(py_verdicts) if py_verdicts[cid] != js_verdicts[cid]]
    assert divergences == [], f"Python vs Node.js divergences on regression suite: {divergences}"
