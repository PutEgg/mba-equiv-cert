#!/usr/bin/env python3
"""Evaluate the standalone Python and Node.js certificate checkers on the 117-case
adversarial review suite (pre-fix baseline reproduction and post-fix regression summary).

All inputs are copied into an isolated temporary directory outside the repository before
invoking the checkers so the source attempt directory is never modified. Child checker
processes run under a 4 GiB RLIMIT_AS cap and explicit wall-clock timeout.
"""

from __future__ import annotations

import argparse
import datetime
import hashlib
import json
from pathlib import Path
import re
import resource
import shutil
import subprocess
import sys
import tempfile
import time
from typing import Any, Dict, List, Optional

TAG_RE = re.compile(r"\[([A-Z][A-Z0-9_]+)\]")

ROOT = Path(__file__).resolve().parent.parent
PY_CHECKER = ROOT / "tools" / "verify_cert_standalone.py"
JS_CHECKER = ROOT / "tools" / "verify_cert_standalone.mjs"
SPEC_FILE = ROOT / "docs" / "CERTIFICATE_FORMAT.md"

USE_EQ_FLAG_PY_IDS = frozenset({"1_13", "2_08"})
CUSTOM_TIMEOUT_BY_ID: Dict[str, float] = {
    "6_13": 15.0,
    "7_10": 3.0,
}


def _sha256_file(p: Path) -> str:
    h = hashlib.sha256()
    with p.open("rb") as f:
        while True:
            b = f.read(1 << 20)
            if not b:
                break
            h.update(b)
    return h.hexdigest()


def _set_child_rlimit() -> None:
    cap = 4 * 1024 * 1024 * 1024
    try:
        resource.setrlimit(resource.RLIMIT_AS, (cap, cap))
    except Exception:
        pass


def _run_checker(cmd: List[str], timeout_s: float, apply_rlimit: bool = True) -> Dict[str, Any]:
    t0 = time.perf_counter()
    try:
        p = subprocess.run(
            cmd,
            capture_output=True,
            timeout=timeout_s,
            preexec_fn=_set_child_rlimit if apply_rlimit else None,
        )
        ms = round((time.perf_counter() - t0) * 1000.0, 1)
        return {
            "exit_code": p.returncode,
            "stdout": p.stdout.decode("utf-8", errors="replace"),
            "stderr": p.stderr.decode("utf-8", errors="replace"),
            "timeout": False,
            "ms": ms,
        }
    except subprocess.TimeoutExpired as exc:
        ms = round((time.perf_counter() - t0) * 1000.0, 1)
        return {
            "exit_code": -9,
            "stdout": (exc.stdout or b"").decode("utf-8", errors="replace"),
            "stderr": (exc.stderr or b"").decode("utf-8", errors="replace"),
            "timeout": True,
            "ms": ms,
        }


def classify_outcome(res: Dict[str, Any], is_batch: bool, exit_code_only: bool = False) -> str:
    if res["timeout"]:
        return "TIMEOUT"
    if exit_code_only:
        if "Traceback" in res["stderr"] or "RecursionError" in res["stderr"]:
            return f"CRASH(exit={res['exit_code']})"
        return f"EXIT_CODE({res['exit_code']})"
    if not is_batch:
        if res["exit_code"] == 0:
            try:
                j = json.loads(res["stdout"].strip())
                if j.get("ok") is True and "error" in j:
                    return "ACCEPT"
            except Exception:
                pass
            return "EXIT0_BAD_JSON"
        if res["exit_code"] == 2:
            return "CLI_ERR(2)"
        if "Traceback" in res["stderr"] or "RecursionError" in res["stderr"] or not res["stdout"].strip():
            return f"CRASH(exit={res['exit_code']})"
        try:
            j = json.loads(res["stdout"].strip())
            if j.get("ok") is False and isinstance(j.get("error"), str):
                return "REJECT"
        except Exception:
            return f"CRASH(exit={res['exit_code']})"
        return f"OTHER(exit={res['exit_code']})"

    out_lines = [ln for ln in res["stdout"].splitlines() if ln.strip()]
    if res["exit_code"] != 0 or "Traceback" in res["stderr"]:
        return f"CRASH(exit={res['exit_code']},lines={len(out_lines)})"
    verdicts: List[str] = []
    try:
        for ln in out_lines:
            j = json.loads(ln)
            if not isinstance(j.get("ok"), bool):
                return f"CRASH(exit={res['exit_code']},lines={len(out_lines)})"
            verdicts.append("ACCEPT" if j["ok"] else "REJECT")
    except Exception:
        return f"CRASH(exit={res['exit_code']},lines={len(out_lines)})"
    return "BATCH[" + ",".join(verdicts) + "]"


def _is_abnormal(verdict: str) -> bool:
    return (
        verdict == "TIMEOUT"
        or verdict.startswith("CRASH")
        or verdict.startswith("EXIT0_BAD_JSON")
        or verdict.startswith("OTHER")
    )


def _extract_tag(res: Dict[str, Any], verdict: str) -> Optional[str]:
    if verdict in ("ACCEPT", "BATCH[ACCEPT]", "BATCH[ACCEPT,ACCEPT]"):
        return None
    if verdict == "CLI_ERR(2)":
        return "UNTAGGED"
    for ln in res["stdout"].splitlines():
        ln = ln.strip()
        if not ln:
            continue
        try:
            obj = json.loads(ln)
            err = obj.get("error")
            if isinstance(err, str) and err:
                m = TAG_RE.search(err)
                return m.group(1) if m else "UNTAGGED"
        except Exception:
            pass
    blob = (res["stderr"] or "") + "\n" + (res["stdout"] or "")
    m = TAG_RE.search(blob)
    return m.group(1) if m else "UNTAGGED"


def _materialize_runtime_files(work_cdir: Path, meta: Dict[str, Any]) -> None:
    rg = meta.get("runtime_generate")
    if not rg:
        return
    if rg.get("recipe") != "prefix_plus_trailing_spaces_newline":
        raise RuntimeError(f"Unsupported runtime_generate recipe: {rg.get('recipe')}")
    raw = rg["prefix"].encode("utf-8") + (b" " * int(rg["trailing_spaces"])) + b"\n"
    if len(raw) != int(rg["expected_bytes"]):
        raise RuntimeError(f"Generated size mismatch: {len(raw)} != {rg['expected_bytes']}")
    got_sha = hashlib.sha256(raw).hexdigest()
    if got_sha != rg["expected_sha256"]:
        raise RuntimeError(f"Generated SHA-256 mismatch: {got_sha} != {rg['expected_sha256']}")
    (work_cdir / rg["filename"]).write_bytes(raw)


def evaluate_directory(src_attempts_dir: Path, py_exe: str, node_exe: str, mode: str) -> Dict[str, Any]:
    case_dirs = sorted([d for d in src_attempts_dir.iterdir() if d.is_dir()])
    records: List[Dict[str, Any]] = []

    with tempfile.TemporaryDirectory(prefix="cert_adv_eval_") as tmp_s:
        tmp_root = Path(tmp_s)
        for cdir in case_dirs:
            cid = cdir.name
            work_cdir = tmp_root / cid
            work_cdir.mkdir(parents=True, exist_ok=True)
            for fn in ("input.json", "case.json", "cert.json", "cert.json.gz", "batch.jsonl", "batch.jsonl.gz"):
                sp = cdir / fn
                if sp.exists():
                    shutil.copy2(sp, work_cdir / fn)

            meta: Dict[str, Any] = {}
            if (work_cdir / "case.json").exists():
                meta = json.loads((work_cdir / "case.json").read_text(encoding="utf-8"))
            elif (work_cdir / "input.json").exists():
                meta = json.loads((work_cdir / "input.json").read_text(encoding="utf-8"))

            _materialize_runtime_files(work_cdir, meta)

            is_batch = bool(
                meta.get("is_batch", False)
                or (work_cdir / "batch.jsonl").exists()
                or (work_cdir / "batch.jsonl.gz").exists()
            )
            exit_code_only = bool(meta.get("exit_code_only", False))
            default_t = float(meta.get("timeout_s", 10.0)) if mode == "regression" else CUSTOM_TIMEOUT_BY_ID.get(cid, 8.0)
            timeout_s = default_t

            if "cli_args" in meta:
                cpath = str(
                    work_cdir / ("cert.json.gz" if (work_cdir / "cert.json.gz").exists() else "cert.json")
                )
                argv = [str(a).replace("<CERT>", cpath) for a in meta["cli_args"]]
                py_cmd = [py_exe, str(PY_CHECKER), *argv]
                js_cmd = [node_exe, str(JS_CHECKER), *argv]
                cat = meta.get("category", "CLI")
                pair_equal = meta.get("pair_equal", "yes")
                width = meta.get("width", 4)
            elif is_batch:
                bf_name = meta.get("batch_file") or (
                    "batch.jsonl.gz" if (work_cdir / "batch.jsonl.gz").exists() else "batch.jsonl"
                )
                bpath = str(work_cdir / bf_name)
                py_cmd = [py_exe, str(PY_CHECKER), "--batch-jsonl", bpath]
                js_cmd = [node_exe, str(JS_CHECKER), "--batch-jsonl", bpath]
                cat = meta.get("category", "3-JSON" if cid.startswith("3_") else "6-Rule2")
                pair_equal = meta.get("pair_equal", "batch")
                width = meta.get("width", 64)
            else:
                cpath = str(
                    work_cdir / ("cert.json.gz" if (work_cdir / "cert.json.gz").exists() else "cert.json")
                )
                obf = str(meta["obf"])
                out = str(meta["out"])
                raw_w = meta["width"]
                width = raw_w
                w_str = str(raw_w)
                cat = meta["category"]
                pair_equal = meta["pair_equal"]

                use_eq = (cid in USE_EQ_FLAG_PY_IDS) and (mode == "pre-fix-repro")
                if use_eq:
                    py_cmd = [py_exe, str(PY_CHECKER), f"--obf={obf}", f"--out={out}", "--width", w_str, "--cert", cpath]
                else:
                    py_cmd = [py_exe, str(PY_CHECKER), "--obf", obf, "--out", out, "--width", w_str, "--cert", cpath]
                js_cmd = [node_exe, str(JS_CHECKER), "--obf", obf, "--out", out, "--width", w_str, "--cert", cpath]

            # Note: Node.js V8 needs >4 GiB virtual address space reservation (mmap cage), so RLIMIT_AS is applied only to Python.
            r_py = _run_checker(py_cmd, timeout_s=timeout_s, apply_rlimit=True)
            r_js = _run_checker(js_cmd, timeout_s=timeout_s, apply_rlimit=False)
            v_py = classify_outcome(r_py, is_batch=is_batch, exit_code_only=exit_code_only)
            v_js = classify_outcome(r_js, is_batch=is_batch, exit_code_only=exit_code_only)
            t_py = _extract_tag(r_py, v_py)
            t_js = _extract_tag(r_js, v_js)

            rec: Dict[str, Any] = {
                "id": cid,
                "category": cat,
                "width": width,
                "pair_equal": pair_equal,
                "is_batch": is_batch,
                "py_verdict": v_py,
                "js_verdict": v_js,
                "py_tag": t_py,
                "js_tag": t_js,
                "py_ms": r_py["ms"],
                "js_ms": r_js["ms"],
            }
            if "expected_post_fix" in meta:
                rec["expected_post_fix"] = meta["expected_post_fix"]
            if "rule_note" in meta:
                rec["rule_note"] = meta["rule_note"]
            if "tightening_class" in meta:
                rec["tightening_class"] = meta["tightening_class"]
            records.append(rec)

    nonequal_tags = {"no", "no(QF_BV)", "no(dec)", "undef", "invalid"}
    accepted_nonequal_both = [
        r["id"]
        for r in records
        if r["pair_equal"] in nonequal_tags and r["py_verdict"] == "ACCEPT" and r["js_verdict"] == "ACCEPT"
    ]
    accepted_nonequal_py_only = [
        r["id"]
        for r in records
        if r["pair_equal"] in nonequal_tags and r["py_verdict"] == "ACCEPT" and r["js_verdict"] != "ACCEPT"
    ]
    accepted_nonequal_js_only = [
        r["id"]
        for r in records
        if r["pair_equal"] in nonequal_tags and r["js_verdict"] == "ACCEPT" and r["py_verdict"] != "ACCEPT"
    ]
    accepted_nonequal_any = sorted(
        set(accepted_nonequal_both) | set(accepted_nonequal_py_only) | set(accepted_nonequal_js_only)
    )
    divergences = [r["id"] for r in records if r["py_verdict"] != r["js_verdict"]]
    tag_diffs = [r["id"] for r in records if r["py_tag"] != r["js_tag"]]
    py_crashes_or_timeouts = [r["id"] for r in records if _is_abnormal(r["py_verdict"])]
    js_crashes_or_timeouts = [r["id"] for r in records if _is_abnormal(r["js_verdict"])]

    categories = sorted({r["category"] for r in records})
    attack_categories = [c for c in categories if not c.startswith("0-")]

    return {
        "total_cases": len(records),
        "total_categories": len(categories),
        "attack_categories_count": len(attack_categories),
        "baseline_seeds_count": sum(1 for r in records if r["category"].startswith("0-")),
        "adversarial_cases_count": sum(1 for r in records if not r["category"].startswith("0-")),
        "accepted_nonequal_total": len(accepted_nonequal_any),
        "accepted_nonequal_both_count": len(accepted_nonequal_both),
        "accepted_nonequal_py_only_count": len(accepted_nonequal_py_only),
        "accepted_nonequal_js_only_count": len(accepted_nonequal_js_only),
        "accepted_nonequal_ids": {
            "both": accepted_nonequal_both,
            "py_only": accepted_nonequal_py_only,
            "js_only": accepted_nonequal_js_only,
        },
        "divergence_count": len(divergences),
        "divergence_ids": divergences,
        "tag_diff_count": len(tag_diffs),
        "tag_diff_ids": tag_diffs,
        "py_crash_or_timeout_count": len(py_crashes_or_timeouts),
        "py_crash_or_timeout_ids": py_crashes_or_timeouts,
        "js_crash_or_timeout_count": len(js_crashes_or_timeouts),
        "js_crash_or_timeout_ids": js_crashes_or_timeouts,
        "cases": records,
    }


def main() -> int:
    ap = argparse.ArgumentParser(description="Run 117-case adversarial certificate checker evaluation.")
    ap.add_argument("--mode", choices=("pre-fix-repro", "regression"), required=True)
    ap.add_argument("--attempts-dir", type=str, required=True)
    ap.add_argument("--ref-summary-json", type=str, default=None)
    ap.add_argument("--out-json", type=str, required=True)
    ap.add_argument("--require-clean-git", action="store_true")
    args = ap.parse_args()

    head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    dirty = bool(subprocess.check_output(["git", "status", "--porcelain"], cwd=ROOT, text=True).strip())
    if args.require_clean_git and dirty:
        sys.stderr.write("ERROR: git working tree is dirty; commit before running with --require-clean-git.\n")
        return 1

    t0 = time.perf_counter()
    before_shas = {
        "docs/CERTIFICATE_FORMAT.md": _sha256_file(SPEC_FILE),
        "tools/verify_cert_standalone.py": _sha256_file(PY_CHECKER),
        "tools/verify_cert_standalone.mjs": _sha256_file(JS_CHECKER),
    }

    node_exe = shutil.which("node")
    if not node_exe:
        sys.stderr.write("ERROR: node executable not found in PATH.\n")
        return 1

    eval_res = evaluate_directory(Path(args.attempts_dir).resolve(), sys.executable, node_exe, args.mode)

    after_shas = {
        "docs/CERTIFICATE_FORMAT.md": _sha256_file(SPEC_FILE),
        "tools/verify_cert_standalone.py": _sha256_file(PY_CHECKER),
        "tools/verify_cert_standalone.mjs": _sha256_file(JS_CHECKER),
    }
    assert before_shas == after_shas, "Target checker files changed during evaluation!"

    ref_comparison: Optional[Dict[str, Any]] = None
    if args.ref_summary_json:
        ref_doc = json.loads(Path(args.ref_summary_json).read_text(encoding="utf-8"))
        ref_by_id = {r["id"]: r for r in ref_doc["results"]}
        mismatches: List[Dict[str, Any]] = []
        for rec in eval_res["cases"]:
            rr = ref_by_id.get(rec["id"])
            if rr is None or rr["py"] != rec["py_verdict"] or rr["js"] != rec["js_verdict"]:
                mismatches.append(
                    {
                        "id": rec["id"],
                        "got_py": rec["py_verdict"],
                        "exp_py": rr["py"] if rr else None,
                        "got_js": rec["js_verdict"],
                        "exp_js": rr["js"] if rr else None,
                    }
                )
        ref_comparison = {
            "reference_total_attempts": ref_doc["total_attempts"],
            "exact_verdict_matches": len(eval_res["cases"]) - len(mismatches),
            "mismatch_count": len(mismatches),
            "mismatches": mismatches,
        }
        if mismatches:
            sys.stderr.write(f"ERROR: Pre-fix reproduction disagreed on {len(mismatches)} cases: {mismatches[:5]}\n")
            return 1

    if args.mode == "regression":
        post_failures: List[str] = []
        if eval_res["accepted_nonequal_total"] != 0:
            post_failures.append(f"accepted_nonequal_total={eval_res['accepted_nonequal_total']}")
        if eval_res["divergence_count"] != 0:
            post_failures.append(f"divergence_count={eval_res['divergence_count']}: {eval_res['divergence_ids']}")
        if eval_res["py_crash_or_timeout_count"] != 0 or eval_res["js_crash_or_timeout_count"] != 0:
            post_failures.append(
                f"crashes/timeouts py={eval_res['py_crash_or_timeout_ids']} js={eval_res['js_crash_or_timeout_ids']}"
            )
        for rec in eval_res["cases"]:
            exp_pf = rec.get("expected_post_fix")
            if exp_pf and (rec["py_verdict"] != exp_pf or rec["js_verdict"] != exp_pf):
                post_failures.append(
                    f"case {rec['id']}: expected {exp_pf}, got py={rec['py_verdict']} js={rec['js_verdict']}"
                )
        if post_failures:
            sys.stderr.write(f"ERROR: Post-fix regression failed:\n  " + "\n  ".join(post_failures[:20]) + "\n")
            return 1

    out_doc: Dict[str, Any] = {
        "mode": args.mode,
        "provenance": {
            "git_head": head,
            "git_dirty": dirty,
            "elapsed_s": round(time.perf_counter() - t0, 2),
            "generated_at_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(timespec="seconds"),
            "target_sha256": before_shas,
        },
        "summary": {k: v for k, v in eval_res.items() if k != "cases"},
        "cases": eval_res["cases"],
    }
    if ref_comparison is not None:
        out_doc["reference_comparison"] = ref_comparison

    out_p = Path(args.out_json)
    out_p.parent.mkdir(parents=True, exist_ok=True)
    out_p.write_text(json.dumps(out_doc, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(
        f"[{args.mode}] {eval_res['total_cases']} cases in {out_doc['provenance']['elapsed_s']}s: "
        f"accepted_nonequal={eval_res['accepted_nonequal_total']} "
        f"(both={eval_res['accepted_nonequal_both_count']}, js_only={eval_res['accepted_nonequal_js_only_count']}), "
        f"divergences={eval_res['divergence_count']}, "
        f"py_crashes_or_timeouts={eval_res['py_crash_or_timeout_count']}, "
        f"js_crashes_or_timeouts={eval_res['js_crash_or_timeout_count']}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
