#!/usr/bin/env python3
"""DIRECTIVE_06 §4.4: Cross-verification between Python TCB and blind Node.js TCB.

Compares `tools/verify_cert_standalone.py` against `node tools/verify_cert_standalone.mjs`
across:
  1. All 90,336 honest J2 certificates across all 20 `.jsonl.gz` shards (`results/j2/certs/`).
  2. All 183 honest J1 dev certificates + 2,342 J1 §3.5.4 tamper certificates
     (512 semantic tampers + 1,830 randomized structural/semantic tampers, seed 20261204).

Uses streaming `--batch-jsonl -` pipes across `--workers` parallel worker pairs so
multi-gigabyte uncompressed shards never buffer in RAM.
Requires 0 disagreements (`disagreement_count == 0`).
"""

from __future__ import annotations

import argparse
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor, as_completed
import datetime
import gzip
import hashlib
import json
import os
from pathlib import Path
import random
import subprocess
import sys
import time
from typing import Any, Dict, List, Optional, Tuple

os.environ["RAYON_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"

ROOT = Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from scripts.build_splits_and_classify import iter_dataset_rows
from scripts.run_j1_eval import (
    _load_dev_rows_with_exprs,
    _random_tamper_cert,
    mutate_const_for_binding_tamper,
    tamper_in_range_state_swaps,
    tamper_paired_const_and_u00,
    tamper_paired_const_and_u00_consistent_dag,
)
from src.joint.dispatcher import prove_joint_pair

PY_TCB = ROOT / "tools" / "verify_cert_standalone.py"
MJS_TCB = ROOT / "tools" / "verify_cert_standalone.mjs"
J2_DIR = ROOT / "results" / "j2"
MANIFEST_REPO = ROOT / "data" / "third_party" / "MANIFEST.json"
OUT_JSON = ROOT / "results" / "d06" / "sec4_4_dual_verifier_summary.json"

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


def _track2_root() -> Path:
    env_p = os.environ.get("MBA_TRACK2_ROOT")
    if env_p:
        return Path(env_p)
    return ROOT.parent / "mba_neurosym_lab"


def _sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        while True:
            blk = f.read(1 << 20)
            if not blk:
                break
            h.update(blk)
    return h.hexdigest()


def _provenance() -> dict:
    head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    porcelain = subprocess.check_output(["git", "status", "--porcelain"], cwd=ROOT, text=True).strip()
    j1_commit = subprocess.check_output(["git", "rev-parse", "j1-frozen^{commit}"], cwd=ROOT, text=True).strip()
    diff_src = subprocess.check_output(["git", "diff", j1_commit, "--", "src/"], cwd=ROOT, text=True)
    node_ver = subprocess.check_output(["node", "--version"], cwd=ROOT, text=True).strip()
    return {
        "git_head": head,
        "git_dirty": bool(porcelain),
        "j1_frozen_commit": j1_commit,
        "src_diff_vs_j1_frozen_bytes": len(diff_src),
        "python_version": sys.version.split()[0],
        "node_version": node_ver,
        "py_tcb_sha256": _sha256_file(PY_TCB),
        "mjs_tcb_sha256": _sha256_file(MJS_TCB),
        "script_sha256": _sha256_file(Path(__file__).resolve()),
    }


def _load_avg() -> dict:
    la = os.getloadavg()
    return {
        "timestamp_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(timespec="seconds"),
        "load_1m": round(la[0], 3),
        "load_5m": round(la[1], 3),
        "load_15m": round(la[2], 3),
    }


def build_j2_cert_lookup() -> Dict[str, List[Tuple[int, str, str, str, int, str]]]:
    """Map `certs/<shard_name>` -> sorted list of `(line_no, qid, obf, out, width, cert_type)`."""
    t2 = _track2_root()
    deploy_full = t2 / "results" / "deploy_queries_v1_split_global.jsonl"
    hardsets_dir = t2 / "results" / "hardsets_v1"

    # 1. Suite A source expressions
    a_exprs: Dict[str, Tuple[str, str, int]] = {}
    with deploy_full.open(encoding="utf-8") as f:
        for ln in f:
            r = json.loads(ln)
            if r.get("split") == "test":
                a_exprs[r["qid"]] = (r["obf"], r["out"], int(r.get("width", 64)))

    # 2. Suite B source expressions
    b_exprs: Dict[str, Tuple[str, str, int]] = {}
    for ds in HARDSET_NAMES:
        with (hardsets_dir / f"{ds}.jsonl").open(encoding="utf-8") as f:
            for ln in f:
                r = json.loads(ln)
                if r["status"] == "ok" and r["out_parseable"]:
                    b_exprs[r["qid"]] = (r["obf"], r["out"], int(r.get("width", 64)))

    # 3. Suite C source expressions (only load rows needed by j2_suite_c.jsonl with cert_path)
    c_needed: Dict[Tuple[str, int], Tuple[str, str, str]] = {}
    with (J2_DIR / "j2_suite_c.jsonl").open(encoding="utf-8") as f:
        for ln in f:
            r = json.loads(ln)
            cp = r.get("cert_path")
            if cp:
                c_needed[(r["dataset_id"], int(r["row_idx"]))] = (r["qid"], cp, r["cert_type"])

    mf = json.loads(MANIFEST_REPO.read_text(encoding="utf-8"))
    by_shard: Dict[str, List[Tuple[int, str, str, str, int, str]]] = defaultdict(list)

    for ds_entry in mf["datasets"]:
        ds_id = ds_entry["dataset_id"]
        w = int(ds_entry.get("bitwidth", 64))
        for ridx, obf, gt in iter_dataset_rows(ds_entry):
            hit = c_needed.get((ds_id, ridx))
            if hit is not None:
                qid, cp, ctype = hit
                sh_rel, ln_s = cp.split("#")
                by_shard[sh_rel].append((int(ln_s), qid, obf, gt, w, ctype))

    for suite_file, expr_map in (
        ("j2_suite_a.jsonl", a_exprs),
        ("j2_suite_b.jsonl", b_exprs),
    ):
        with (J2_DIR / suite_file).open(encoding="utf-8") as f:
            for ln in f:
                r = json.loads(ln)
                cp = r.get("cert_path")
                if cp:
                    sh_rel, ln_s = cp.split("#")
                    obf, out_e, w = expr_map[r["qid"]]
                    by_shard[sh_rel].append((int(ln_s), r["qid"], obf, out_e, w, r["cert_type"]))

    for sh_rel in by_shard:
        by_shard[sh_rel].sort(key=lambda x: x[0])
    return by_shard


class _StreamingBatchProc:
    def __init__(self, cmd: List[str]) -> None:
        env = dict(os.environ)
        env["PYTHONUNBUFFERED"] = "1"
        self.proc = subprocess.Popen(
            cmd,
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            encoding="utf-8",
            bufsize=1,
            env=env,
        )

    def check_one(self, payload_line: str) -> Tuple[bool, Optional[str]]:
        assert self.proc.stdin is not None and self.proc.stdout is not None
        self.proc.stdin.write(payload_line + "\n")
        self.proc.stdin.flush()
        out_ln = self.proc.stdout.readline()
        if not out_ln:
            err_txt = self.proc.stderr.read() if self.proc.stderr else ""
            raise RuntimeError(f"Verifier stream terminated unexpectedly: {err_txt[:500]}")
        resp = json.loads(out_ln)
        return bool(resp["ok"]), resp.get("error")

    def close(self) -> None:
        if self.proc.stdin:
            try:
                self.proc.stdin.close()
            except Exception:
                pass
        try:
            self.proc.wait(timeout=15.0)
        except Exception:
            self.proc.kill()
            self.proc.wait()


def verify_one_j2_shard(
    shard_rel: str,
    expected_sha: str,
    expected_n: int,
    meta_rows: List[Tuple[int, str, str, str, int, str]],
) -> dict:
    t0 = time.perf_counter()
    shard_path = J2_DIR / shard_rel
    act_sha = _sha256_file(shard_path)
    if act_sha != expected_sha:
        raise RuntimeError(f"Shard SHA-256 mismatch for {shard_rel}: {act_sha} != {expected_sha}")
    if len(meta_rows) != expected_n:
        raise RuntimeError(f"Shard count mismatch for {shard_rel}: {len(meta_rows)} != {expected_n}")

    py_proc = _StreamingBatchProc([sys.executable, str(PY_TCB), "--batch-jsonl", "-"])
    mjs_proc = _StreamingBatchProc(["node", str(MJS_TCB), "--batch-jsonl", "-"])

    py_ok_cnt = 0
    mjs_ok_cnt = 0
    disag_cnt = 0
    disagreements: List[dict] = []
    honest_rejections: List[dict] = []
    by_cert_type = Counter()
    py_ms_total = 0.0
    mjs_ms_total = 0.0

    try:
        with gzip.open(shard_path, "rt", encoding="utf-8") as gf:
            for idx, raw_cert_line in enumerate(gf, start=1):
                cert_str = raw_cert_line.strip()
                ln_no, qid, obf, out_e, w, ctype = meta_rows[idx - 1]
                if ln_no != idx:
                    raise RuntimeError(f"Shard line alignment error in {shard_rel}: {ln_no} != {idx}")
                by_cert_type[ctype] += 1
                batch_line = json.dumps(
                    {"id": qid, "obf": obf, "out": out_e, "width": w, "cert_json": cert_str},
                    separators=(",", ":"),
                    ensure_ascii=False,
                )
                tp0 = time.perf_counter()
                py_ok, py_err = py_proc.check_one(batch_line)
                py_ms_total += (time.perf_counter() - tp0) * 1000.0

                tm0 = time.perf_counter()
                mjs_ok, mjs_err = mjs_proc.check_one(batch_line)
                mjs_ms_total += (time.perf_counter() - tm0) * 1000.0

                if py_ok:
                    py_ok_cnt += 1
                if mjs_ok:
                    mjs_ok_cnt += 1
                if py_ok != mjs_ok:
                    disag_cnt += 1
                    if len(disagreements) < 25:
                        disagreements.append(
                            {
                                "shard": shard_rel,
                                "line": idx,
                                "qid": qid,
                                "cert_type": ctype,
                                "py_ok": py_ok,
                                "py_err": py_err,
                                "mjs_ok": mjs_ok,
                                "mjs_err": mjs_err,
                            }
                        )
                if (not py_ok) or (not mjs_ok):
                    if len(honest_rejections) < 25:
                        honest_rejections.append(
                            {
                                "shard": shard_rel,
                                "line": idx,
                                "qid": qid,
                                "cert_type": ctype,
                                "py_ok": py_ok,
                                "py_err": py_err,
                                "mjs_ok": mjs_ok,
                                "mjs_err": mjs_err,
                            }
                        )
    finally:
        py_proc.close()
        mjs_proc.close()

    return {
        "shard": shard_rel,
        "n_certs": expected_n,
        "py_accepted": py_ok_cnt,
        "mjs_accepted": mjs_ok_cnt,
        "disagreements_count": disag_cnt,
        "disagreement_samples": disagreements,
        "honest_rejection_samples": honest_rejections,
        "by_cert_type": dict(sorted(by_cert_type.items())),
        "py_stream_ms": round(py_ms_total, 2),
        "mjs_stream_ms": round(mjs_ms_total, 2),
        "wall_s": round(time.perf_counter() - t0, 2),
    }


def run_j1_tamper_dual_check() -> dict:
    """Re-generate exact J1 §3.5.4 honest + semantic/random tampered certs (seed 20261204) and compare."""
    t0 = time.perf_counter()
    dev_rows = _load_dev_rows_with_exprs()
    rng = random.Random(20261204)

    in_rows = [r for r in dev_rows if r["row_class"] == "IN"]
    out_rows = [r for r in dev_rows if r["row_class"] == "OUT"]
    rng.shuffle(in_rows)
    rng.shuffle(out_rows)

    collected: Dict[str, List[Tuple[str, str, int, Dict[str, Any]]]] = defaultdict(list)
    targets = {
        "A6_CARRY_AUTOMATON_POTENTIAL": 50,
        "RULE1_SYNTACTIC_MINTERM_POLY": 50,
        "RULE1_ATOM_SIMP_MINTERM_POLY": 25,
        "RULE2_FALLING_FACTORIAL": 50,
    }
    stateful_a6_count = 0
    for r in in_rows:
        if len(collected["A6_CARRY_AUTOMATON_POTENTIAL"]) >= 50 and stateful_a6_count >= 15:
            break
        res = prove_joint_pair(r["obf"], r["gt"], w=64, timeout_s=5.0, emit_cert=True)
        if res.verdict == "PROVED_EQUAL" and res.cert_obj is not None and res.cert_type == "A6_CARRY_AUTOMATON_POTENTIAL":
            has_ms = any(len(ly) >= 2 for a in res.cert_obj["atoms"] for ly in a["outs"])
            if len(collected["A6_CARRY_AUTOMATON_POTENTIAL"]) < 50:
                collected[res.cert_type].append((r["obf"], r["gt"], 64, res.cert_obj))
                if has_ms:
                    stateful_a6_count += 1
            elif has_ms and stateful_a6_count < 15:
                collected[res.cert_type].append((r["obf"], r["gt"], 64, res.cert_obj))
                stateful_a6_count += 1

    for r in out_rows:
        if all(
            len(collected[k]) >= targets[k]
            for k in ("RULE1_SYNTACTIC_MINTERM_POLY", "RULE1_ATOM_SIMP_MINTERM_POLY", "RULE2_FALLING_FACTORIAL")
        ):
            break
        res = prove_joint_pair(r["obf"], r["gt"], w=64, timeout_s=5.0, emit_cert=True)
        if res.verdict == "PROVED_EQUAL" and res.cert_obj is not None and res.cert_type in targets:
            if len(collected[res.cert_type]) < targets[res.cert_type]:
                collected[res.cert_type].append((r["obf"], r["gt"], 64, res.cert_obj))

    py_proc = _StreamingBatchProc([sys.executable, str(PY_TCB), "--batch-jsonl", "-"])
    mjs_proc = _StreamingBatchProc(["node", str(MJS_TCB), "--batch-jsonl", "-"])

    honest_checked = 0
    honest_both_ok = 0
    semantic_checked = Counter()
    semantic_both_rej = Counter()
    random_checked = Counter()
    random_both_rej = Counter()
    disagreements: List[dict] = []
    unexpected_accepts: List[dict] = []

    def _dual(case_id: str, obf_s: str, out_s: str, w_i: int, cert_d: Dict[str, Any], expect_ok: bool) -> Tuple[bool, bool]:
        ln = json.dumps({"id": case_id, "obf": obf_s, "out": out_s, "width": w_i, "cert": cert_d}, separators=(",", ":"))
        pok, perr = py_proc.check_one(ln)
        mok, merr = mjs_proc.check_one(ln)
        if pok != mok:
            disagreements.append(
                {"case_id": case_id, "expect_ok": expect_ok, "py_ok": pok, "py_err": perr, "mjs_ok": mok, "mjs_err": merr}
            )
        if expect_ok and (not pok or not mok):
            unexpected_accepts.append(
                {"case_id": case_id, "issue": "honest_rejected", "py_ok": pok, "py_err": perr, "mjs_ok": mok, "mjs_err": merr}
            )
        elif (not expect_ok) and (pok or mok):
            unexpected_accepts.append(
                {"case_id": case_id, "issue": "tamper_accepted", "py_ok": pok, "py_err": perr, "mjs_ok": mok, "mjs_err": merr}
            )
        return pok, mok

    try:
        for ctype, items in sorted(collected.items()):
            for idx, (obf, gt, w, cert) in enumerate(items):
                honest_checked += 1
                pok, mok = _dual(f"dev_honest:{ctype}:{idx}", obf, gt, w, cert, True)
                if pok and mok:
                    honest_both_ok += 1

                for side, (m_obf, m_gt) in (
                    ("obf", (mutate_const_for_binding_tamper(obf), gt)),
                    ("out", (obf, mutate_const_for_binding_tamper(gt))),
                ):
                    semantic_checked["cross_expr_binding"] += 1
                    pok, mok = _dual(f"sem_bind_{side}:{ctype}:{idx}", m_obf, m_gt, w, cert, False)
                    if (not pok) and (not mok):
                        semantic_both_rej["cross_expr_binding"] += 1

                for swap_kind, tc in tamper_in_range_state_swaps(cert, rng):
                    semantic_checked[swap_kind] += 1
                    pok, mok = _dual(f"sem_{swap_kind}:{ctype}:{idx}", obf, gt, w, tc, False)
                    if (not pok) and (not mok):
                        semantic_both_rej[swap_kind] += 1

                pc = tamper_paired_const_and_u00(cert)
                if pc is not None:
                    semantic_checked["paired_const_u00_direct"] += 1
                    pok, mok = _dual(f"sem_paired_direct:{ctype}:{idx}", obf, gt, w, pc, False)
                    if (not pok) and (not mok):
                        semantic_both_rej["paired_const_u00_direct"] += 1

                p_dag = tamper_paired_const_and_u00_consistent_dag(obf, gt, w, cert)
                if p_dag is not None:
                    m_obf, m_gt, tc = p_dag
                    semantic_checked["paired_const_u00_consistent_dag"] += 1
                    pok, mok = _dual(f"sem_paired_dag:{ctype}:{idx}", m_obf, m_gt, w, tc, False)
                    if (not pok) and (not mok):
                        semantic_both_rej["paired_const_u00_consistent_dag"] += 1

                for t_i in range(10):
                    tc = _random_tamper_cert(cert, rng)
                    random_checked[ctype] += 1
                    pok, mok = _dual(f"rand_tamper:{ctype}:{idx}:{t_i}", obf, gt, w, tc, False)
                    if (not pok) and (not mok):
                        random_both_rej[ctype] += 1

        # Also test strict JSON float / boolean / NaN spoofing edge cases directly on raw lines
        edge_raw_lines = [
            '{"id":"edge_bool_width","obf":"x","out":"x","width":64,"cert":{"cert_type":"RULE2_FALLING_FACTORIAL","width":true,"var_names":["x"],"monomial_poly":[],"ff_terms":[]}}',
            '{"id":"edge_float_width","obf":"x","out":"x","width":64,"cert":{"cert_type":"RULE2_FALLING_FACTORIAL","width":64.0,"var_names":["x"],"monomial_poly":[],"ff_terms":[]}}',
            '{"id":"edge_exp_coeff","obf":"x","out":"x","width":64,"cert":{"cert_type":"RULE2_FALLING_FACTORIAL","width":64,"var_names":["x"],"monomial_poly":[{"exps":[1],"coeff":1e2}],"ff_terms":[]}}',
        ]
        edge_both_rej = 0
        for eln in edge_raw_lines:
            pok, perr = py_proc.check_one(eln)
            mok, merr = mjs_proc.check_one(eln)
            if pok != mok:
                disagreements.append({"case_id": eln[:40], "py_ok": pok, "py_err": perr, "mjs_ok": mok, "mjs_err": merr})
            if (not pok) and (not mok):
                edge_both_rej += 1
    finally:
        py_proc.close()
        mjs_proc.close()

    return {
        "elapsed_s": round(time.perf_counter() - t0, 2),
        "dev_honest_checked": honest_checked,
        "dev_honest_both_accepted": honest_both_ok,
        "semantic_tamper_checked_total": sum(semantic_checked.values()),
        "semantic_tamper_both_rejected_total": sum(semantic_both_rej.values()),
        "semantic_tamper_by_kind_checked": dict(sorted(semantic_checked.items())),
        "semantic_tamper_by_kind_both_rejected": dict(sorted(semantic_both_rej.items())),
        "random_tamper_checked_total": sum(random_checked.values()),
        "random_tamper_both_rejected_total": sum(random_both_rej.values()),
        "random_tamper_by_type_checked": dict(sorted(random_checked.items())),
        "random_tamper_by_type_both_rejected": dict(sorted(random_both_rej.items())),
        "strict_json_edge_cases_checked": len(edge_raw_lines),
        "strict_json_edge_cases_both_rejected": edge_both_rej,
        "disagreement_count": len(disagreements),
        "disagreements": disagreements,
        "unexpected_outcomes": unexpected_accepts,
    }


def main() -> int:
    ap = argparse.ArgumentParser(description="DIRECTIVE_06 §4.4 dual-verifier comparison.")
    ap.add_argument("--workers", type=int, default=8, help="Parallel shard workers (default: 8)")
    ap.add_argument("--require-clean-git", action="store_true", help="Fail if git status is dirty")
    args = ap.parse_args()

    if not MJS_TCB.exists():
        raise RuntimeError(f"Missing Node.js verifier: {MJS_TCB}")

    prov = _provenance()
    if args.require_clean_git and prov["git_dirty"]:
        raise RuntimeError("Working tree is dirty; commit before running with --require-clean-git!")
    if prov["src_diff_vs_j1_frozen_bytes"] != 0:
        raise RuntimeError("src/ differs from j1-frozen!")

    la_start = _load_avg()
    t0 = time.perf_counter()

    certs_mf = json.loads((J2_DIR / "certs_manifest.json").read_text(encoding="utf-8"))
    shard_entries = certs_mf["shards"]
    print(f"Building J2 certificate expression lookup across {len(shard_entries)} shards...", flush=True)
    by_shard = build_j2_cert_lookup()

    total_mapped = sum(len(v) for v in by_shard.values())
    if total_mapped != int(certs_mf["total_verified_certificates"]):
        raise RuntimeError(f"Mapped {total_mapped} certs != manifest {certs_mf['total_verified_certificates']}")

    print(f"Running parallel dual-verifier check on {total_mapped} J2 certificates ({args.workers} workers)...", flush=True)
    shard_results: List[dict] = []
    with ThreadPoolExecutor(max_workers=args.workers) as ex:
        futs = {
            ex.submit(
                verify_one_j2_shard,
                sh["shard"],
                sh["sha256"],
                int(sh["n_certs"]),
                by_shard[sh["shard"]],
            ): sh["shard"]
            for sh in shard_entries
        }
        for fut in as_completed(futs):
            sr = fut.result()
            shard_results.append(sr)
            print(
                f"  [J2 {sr['shard']}] n={sr['n_certs']} py_ok={sr['py_accepted']} "
                f"mjs_ok={sr['mjs_accepted']} disag={len(sr['disagreement_samples'])} ({sr['wall_s']}s)",
                flush=True,
            )

    shard_results.sort(key=lambda x: x["shard"])
    j2_total = sum(s["n_certs"] for s in shard_results)
    j2_py_acc = sum(s["py_accepted"] for s in shard_results)
    j2_mjs_acc = sum(s["mjs_accepted"] for s in shard_results)
    j2_disag = sum(int(s["disagreements_count"]) for s in shard_results)
    j2_by_type = Counter()
    for s in shard_results:
        for k, v in s["by_cert_type"].items():
            j2_by_type[k] += v

    print("Running J1 §3.5.4 honest + semantic/random tamper dual-verifier check...", flush=True)
    tamper_res = run_j1_tamper_dual_check()

    total_disagreements = j2_disag + tamper_res["disagreement_count"]
    all_pass = (
        j2_total == 90336
        and j2_py_acc == 90336
        and j2_mjs_acc == 90336
        and total_disagreements == 0
        and tamper_res["dev_honest_both_accepted"] == tamper_res["dev_honest_checked"]
        and tamper_res["semantic_tamper_both_rejected_total"] == tamper_res["semantic_tamper_checked_total"]
        and tamper_res["random_tamper_both_rejected_total"] == tamper_res["random_tamper_checked_total"]
        and tamper_res["strict_json_edge_cases_both_rejected"] == tamper_res["strict_json_edge_cases_checked"]
    )

    summary = {
        "stage": "DIRECTIVE_06_sec4_4_dual_verifier_comparison",
        "provenance": prov,
        "load_avg_start": la_start,
        "load_avg_end": _load_avg(),
        "elapsed_s": round(time.perf_counter() - t0, 2),
        "second_implementation_inputs": {
            "files_given_to_second_implementer": [
                "CERTIFICATE_FORMAT.md (byte-identical to docs/CERTIFICATE_FORMAT.md, sha256=1d717d68de7b70ab0f24e6597b3fe85309ab42d3254cd59e2c8747c6c226a226)",
                "sample_certs_20.jsonl (20 synthetic samples: 16 valid + 4 tampered, sha256=0b7ebdb39f644b92b0eaa3062670b320e2e983873d5eae411f0724443368d468)",
            ],
            "prover_or_verifier_source_provided": False,
        },
        "j2_honest_certificates": {
            "total_checked": j2_total,
            "python_tcb_accepted": j2_py_acc,
            "nodejs_tcb_accepted": j2_mjs_acc,
            "disagreement_count": j2_disag,
            "by_cert_type": dict(sorted(j2_by_type.items())),
            "per_shard": shard_results,
        },
        "j1_s3_5_4_honest_and_tampers": tamper_res,
        "grand_totals": {
            "total_certificate_checks": (
                j2_total
                + tamper_res["dev_honest_checked"]
                + tamper_res["semantic_tamper_checked_total"]
                + tamper_res["random_tamper_checked_total"]
                + tamper_res["strict_json_edge_cases_checked"]
            ),
            "total_disagreements": total_disagreements,
            "all_checks_passed": all_pass,
        },
    }

    OUT_JSON.parent.mkdir(parents=True, exist_ok=True)
    OUT_JSON.write_text(json.dumps(summary, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(
        f"DONE in {summary['elapsed_s']}s: total_checks={summary['grand_totals']['total_certificate_checks']}, "
        f"total_disagreements={total_disagreements}, all_pass={all_pass}"
    )
    return 0 if all_pass else 1


if __name__ == "__main__":
    raise SystemExit(main())
