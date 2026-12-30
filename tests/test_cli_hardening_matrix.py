"""CLI hardening matrix tests (`prove` & `batch` across 10 inputs x 3 switch modes) and worker reap tests."""
from __future__ import annotations

import json
import os
from pathlib import Path
import signal
import subprocess
import sys
from typing import Any, Dict, List, Tuple

import pytest

ROOT = Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

import scripts.mba_equiv_cli as cli_mod

CLI_PATH = ROOT / "scripts" / "mba_equiv_cli.py"

N1D_ONEPT_W64_OBF = (
    "(x * (((((y ^ 17134975606245761295) & ~((y ^ 17134975606245761295) + 1)) "
    "& 9223372036854775808) << (0xffffffffffffffff + 1)) + 1)) & 9223372036854775808"
)
N1D_ONEPT_W64_OUT = "x & 9223372036854775808"

N1D_CRASH_W4_OBF = "(x * ((y << (15 + 1)) + 1)) & 1"
N1D_CRASH_W4_OUT = "x & 1"


MATRIX_SPECS: List[Dict[str, Any]] = [
    {
        "row_id": "row01_shl_w4",
        "width": 4,
        "obf": "x << (15 + 1)",
        "out": "0",
        "expect": {
            "default": ("UNKNOWN", 20, "outside_certificate_language:", None),
            "no_verify": ("UNKNOWN", 20, "outside_certificate_language:", None),
            "allow_uncertified": ("UNKNOWN", 20, "outside_certificate_language:", None),
        },
    },
    {
        "row_id": "row02_shl_w64",
        "width": 64,
        "obf": "x << (0xffffffffffffffff + 1)",
        "out": "0",
        "expect": {
            "default": ("UNKNOWN", 20, "outside_certificate_language:", None),
            "no_verify": ("UNKNOWN", 20, "outside_certificate_language:", None),
            "allow_uncertified": ("UNKNOWN", 20, "outside_certificate_language:", None),
        },
    },
    {
        "row_id": "row03_n1d_onept_w64",
        "width": 64,
        "obf": N1D_ONEPT_W64_OBF,
        "out": N1D_ONEPT_W64_OUT,
        "expect": {
            "default": ("UNKNOWN", 20, "outside_certificate_language:", None),
            "no_verify": ("UNKNOWN", 20, "outside_certificate_language:", None),
            "allow_uncertified": ("UNKNOWN", 20, "outside_certificate_language:", None),
        },
    },
    {
        "row_id": "row04_rshift_bad_shl_self_w64",
        "width": 64,
        "obf": "(x << (0xffffffffffffffff + 1)) >> 1",
        "out": "(x << (0xffffffffffffffff + 1)) >> 1",
        "expect": {
            "default": ("UNKNOWN", 20, "outside_certificate_language:", None),
            "no_verify": ("UNKNOWN", 20, "outside_certificate_language:", None),
            "allow_uncertified": ("UNKNOWN", 20, "outside_certificate_language:", None),
        },
    },
    {
        "row_id": "row05_rshift_bad_shl_vs_zero_w64",
        "width": 64,
        "obf": "(x << (0xffffffffffffffff + 1)) >> 1",
        "out": "0",
        "expect": {
            "default": ("REFUTED", 10, None, None),
            "no_verify": ("REFUTED", 10, None, None),
            "allow_uncertified": ("REFUTED", 10, None, None),
        },
    },
    {
        "row_id": "row06_nonconst_shl_self_w4",
        "width": 4,
        "obf": "x << y",
        "out": "x << y",
        "expect": {
            "default": ("UNKNOWN", 20, "shl_nonconst", None),
            "no_verify": ("UNKNOWN", 20, "shl_nonconst", None),
            "allow_uncertified": ("UNKNOWN", 20, "shl_nonconst", None),
        },
    },
    {
        "row_id": "row07_n1d_crash_w4",
        "width": 4,
        "obf": N1D_CRASH_W4_OBF,
        "out": N1D_CRASH_W4_OUT,
        "expect": {
            "default": ("UNKNOWN", 20, "outside_certificate_language:", None),
            "no_verify": ("UNKNOWN", 20, "outside_certificate_language:", None),
            "allow_uncertified": ("UNKNOWN", 20, "outside_certificate_language:", None),
        },
    },
    {
        "row_id": "row08_non_ascii4_ws_plus_bad_shl_w4",
        "width": 4,
        "obf": "\x0cx << (15 + 1)",
        "out": "0",
        "expect": {
            "default": ("UNKNOWN", 20, "outside_certificate_language:", None),
            "no_verify": ("UNKNOWN", 20, "outside_certificate_language:", None),
            "allow_uncertified": ("UNKNOWN", 20, "outside_certificate_language:", None),
        },
    },
    {
        "row_id": "row09_valid_certified_equal_w64",
        "width": 64,
        "obf": "(x ^ y) + 2 * (x & y)",
        "out": "x + y",
        "expect": {
            "default": ("PROVED_EQUAL", 0, None, True),
            "no_verify": ("PROVED_EQUAL", 0, None, False),
            "allow_uncertified": ("PROVED_EQUAL", 0, None, True),
        },
    },
    {
        "row_id": "row10_valid_uncertified_equal_w64",
        "width": 64,
        "obf": "(x >> 3) ^ y",
        "out": "y ^ (x >> 3)",
        "expect": {
            "default": ("UNKNOWN", 20, "uncertified_stage:", None),
            "no_verify": ("UNKNOWN", 20, "uncertified_stage:", None),
            "allow_uncertified": ("PROVED_EQUAL", 0, None, False),
        },
    },
]


def _prove_flags(mode: str) -> List[str]:
    if mode == "default":
        return []
    if mode == "no_verify":
        return ["--no-verify-cert"]
    if mode == "allow_uncertified":
        return ["--allow-uncertified"]
    raise ValueError(mode)


def _batch_flags(mode: str) -> List[str]:
    if mode == "default":
        return []
    if mode == "no_verify":
        return ["--no-verify-certs"]
    if mode == "allow_uncertified":
        return ["--allow-uncertified"]
    raise ValueError(mode)


def evaluate_full_cli_matrix(tmp_path: Path) -> List[Dict[str, Any]]:
    records: List[Dict[str, Any]] = []
    for mode in ("default", "no_verify", "allow_uncertified"):
        # 1. Batch run for all 10 rows simultaneously under `mode`
        in_jsonl = tmp_path / f"batch_in_{mode}.jsonl"
        out_jsonl = tmp_path / f"batch_out_{mode}.jsonl"
        in_lines = [
            json.dumps(
                {"qid": sp["row_id"], "obf": sp["obf"], "out": sp["out"], "width": sp["width"]},
                ensure_ascii=False,
            )
            for sp in MATRIX_SPECS
        ]
        in_jsonl.write_text("\n".join(in_lines) + "\n", encoding="utf-8")

        p_bat = subprocess.run(
            [
                sys.executable,
                str(CLI_PATH),
                "batch",
                "--input",
                str(in_jsonl),
                "--output",
                str(out_jsonl),
                "--workers",
                "2",
                *_batch_flags(mode),
            ],
            capture_output=True,
            text=True,
            timeout=60.0,
            check=False,
        )
        assert p_bat.returncode == 0, f"batch mode={mode} exited {p_bat.returncode}: {p_bat.stderr}"
        bat_rows = {
            r["qid"]: r
            for r in (json.loads(ln) for ln in out_jsonl.read_text(encoding="utf-8").splitlines() if ln.strip())
        }
        assert len(bat_rows) == len(MATRIX_SPECS)

        # 2. Individual `prove` runs for each of the 10 rows under `mode`
        for sp in MATRIX_SPECS:
            rid = sp["row_id"]
            exp_verdict, exp_prove_rc, exp_reason_prefix, exp_certified = sp["expect"][mode]

            p_prv = subprocess.run(
                [
                    sys.executable,
                    str(CLI_PATH),
                    "prove",
                    "--obf",
                    sp["obf"],
                    "--out",
                    sp["out"],
                    "--width",
                    str(sp["width"]),
                    *_prove_flags(mode),
                ],
                capture_output=True,
                text=True,
                timeout=30.0,
                check=False,
            )
            j_prv = json.loads(p_prv.stdout.strip())
            j_bat = bat_rows[rid]

            assert p_prv.returncode == exp_prove_rc, f"{rid} prove/{mode}: rc={p_prv.returncode} != {exp_prove_rc} ({j_prv})"
            assert j_prv["verdict"] == exp_verdict, f"{rid} prove/{mode}: {j_prv}"
            assert j_bat["verdict"] == exp_verdict, f"{rid} batch/{mode}: {j_bat}"

            if exp_reason_prefix is not None:
                for subcmd_name, obj in (("prove", j_prv), ("batch", j_bat)):
                    reason = obj.get("reason", "")
                    assert isinstance(reason, str) and reason, f"{rid} {subcmd_name}/{mode}: empty reason"
                    assert reason.startswith(exp_reason_prefix), (
                        f"{rid} {subcmd_name}/{mode}: reason {reason!r} does not start with {exp_reason_prefix!r}"
                    )
                    if reason.startswith("outside_certificate_language:"):
                        assert obj.get("cert_verified") is None
                        assert "cert_error" not in obj

            if exp_certified is not None:
                assert j_prv.get("certified") is exp_certified, f"{rid} prove/{mode}: {j_prv}"
                assert j_bat.get("certified") is exp_certified, f"{rid} batch/{mode}: {j_bat}"
                if mode == "no_verify" and exp_verdict == "PROVED_EQUAL":
                    assert j_prv.get("cert_verified") is None
                    assert j_bat.get("cert_verified") is None

            if exp_verdict == "REFUTED":
                assert isinstance(j_prv.get("counterexample"), dict)
                assert isinstance(j_bat.get("counterexample"), dict)

            records.append(
                {
                    "row_id": rid,
                    "mode": mode,
                    "width": sp["width"],
                    "prove_exit_code": p_prv.returncode,
                    "batch_exit_code": p_bat.returncode,
                    "prove_output": j_prv,
                    "batch_output": j_bat,
                }
            )
    return records


def test_cli_10x3_prove_and_batch_matrix(tmp_path: Path) -> None:
    records = evaluate_full_cli_matrix(tmp_path)
    assert len(records) == 30


def test_nonconst_shl_w64_never_proved_equal() -> None:
    """At w=64 as well as w=4, non-constant left shifts (`x << y`) return UNKNOWN (exit 20) under all flag modes."""
    for flags in ([], ["--no-verify-cert"], ["--allow-uncertified"]):
        p = subprocess.run(
            [sys.executable, str(CLI_PATH), "prove", "--obf", "x << y", "--out", "x << y", "--width", "64", *flags],
            capture_output=True,
            text=True,
            timeout=30.0,
            check=False,
        )
        assert p.returncode == 20
        j = json.loads(p.stdout.strip())
        assert j["verdict"] == "UNKNOWN"
        assert j["reason"] == "shl_nonconst"


def test_worker_reap_reports_true_signal_and_exit_code(tmp_path: Path) -> None:
    """Verify `_CliWorkerSlot._reap_dead_worker_reason` waits on child and distinguishes signal vs exit code."""
    slot = cli_mod._CliWorkerSlot(0, tmp_path)
    try:
        assert slot.proc is not None
        os.killpg(slot.proc.pid, signal.SIGABRT)
        r_sig = slot._reap_dead_worker_reason()
        assert r_sig == f"worker_died:signal_{int(signal.SIGABRT)}"
    finally:
        slot.close()

    # Also test a normal non-zero exit code via a one-liner child subprocess assigned to slot.proc
    p_exit = subprocess.Popen(
        [sys.executable, "-c", "import sys; sys.exit(7)"],
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
        stderr=subprocess.DEVNULL,
        start_new_session=True,
    )
    slot.proc = p_exit
    try:
        r_code = slot._reap_dead_worker_reason()
        assert r_code == "worker_died:exit_7"
    finally:
        slot.close()


def test_worker_reap_killed_by_parent_after_eof(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    """Child closes stdout without exiting -> parent kills after wait timeout and reports killed_by_parent_after_eof."""
    monkeypatch.setattr(cli_mod, "WORKER_REAP_WAIT_TIMEOUT_S", 0.25)
    slot = cli_mod._CliWorkerSlot(0, tmp_path)
    slot.close()

    p_hang = subprocess.Popen(
        [sys.executable, "-c", "import os, sys, time; sys.stdout.close(); os.close(1); time.sleep(60)"],
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
        stderr=subprocess.DEVNULL,
        start_new_session=True,
    )
    assert p_hang.stdout is not None
    assert p_hang.stdout.read() == b""
    hang_pid = p_hang.pid
    slot.proc = p_hang
    try:
        reason = slot._reap_dead_worker_reason()
        assert reason == "worker_died:killed_by_parent_after_eof"
        assert p_hang.poll() is not None
        with pytest.raises(ProcessLookupError):
            os.kill(hang_pid, 0)
    finally:
        slot.close()


def test_worker_reap_self_sigkill(tmp_path: Path) -> None:
    """Child sends SIGKILL to itself -> reported as worker_died:signal_9."""
    slot = cli_mod._CliWorkerSlot(0, tmp_path)
    slot.close()

    p_self_kill = subprocess.Popen(
        [sys.executable, "-c", "import os, signal; os.kill(os.getpid(), signal.SIGKILL)"],
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
        stderr=subprocess.DEVNULL,
        start_new_session=True,
    )
    slot.proc = p_self_kill
    try:
        reason = slot._reap_dead_worker_reason()
        assert reason == f"worker_died:signal_{int(signal.SIGKILL)}"
        assert reason == "worker_died:signal_9"
    finally:
        slot.close()


def test_worker_reap_status_unavailable_when_proc_none(tmp_path: Path) -> None:
    """slot.proc is None -> reported as worker_died:status_unavailable (no fabricated exit_0 or signal_9)."""
    slot = cli_mod._CliWorkerSlot(0, tmp_path)
    slot.close()
    assert slot.proc is None
    assert slot._reap_dead_worker_reason() == "worker_died:status_unavailable"
