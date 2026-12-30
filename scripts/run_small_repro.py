#!/usr/bin/env python3
"""Small-scale (< 10 min; typically ~10–25 seconds) end-to-end reproduction script (DIRECTIVE_06 §4.5).

Works BOTH out-of-the-box in a clean Release Candidate export (using ONLY bundled `MIT`
`MBA-Obfuscator` pairs + first-party synthetic test cases in `benchmarks/permissive_repro_sample.jsonl`)
AND optionally (`--include-external-if-present`) on stratified samples of Suites A, B, and C
when upstream datasets are locally present.

Verifies:
  1. Unified CLI `batch` proving across all 6 certified `cert_type` values:
       - `A6_CARRY_AUTOMATON_POTENTIAL`
       - `RULE1_SYNTACTIC_MINTERM_POLY`
       - `RULE1_ATOM_SIMP_MINTERM_POLY`
       - `RULE2_FALLING_FACTORIAL`
       - `N1_LAYERED_SUBMODULE`
       - `EQUATIONAL_PROOF_TREE`
     plus `REFUTED` counterexample confirmation and `UNKNOWN` handling.
  2. 100% acceptance & 0 disagreements between BOTH standalone zero-dependency verifiers:
       - `tools/verify_cert_standalone.py` (Python stdlib TCB)
       - `node tools/verify_cert_standalone.mjs` (Node.js zero-npm TCB)
  3. 100% rejection & 0 disagreements on tampered certificates across all 6 certificate types.
"""

from __future__ import annotations

import argparse
from collections import Counter
import copy
import gzip
import json
from pathlib import Path
import random
import shutil
import subprocess
import sys
import tempfile
import time
from typing import Any, Dict, List

ROOT = Path(__file__).resolve().parent.parent
CLI_PATH = ROOT / "scripts" / "mba_equiv_cli.py"
PY_TCB = ROOT / "tools" / "verify_cert_standalone.py"
MJS_TCB = ROOT / "tools" / "verify_cert_standalone.mjs"
PERM_SAMPLE = ROOT / "benchmarks" / "permissive_repro_sample.jsonl"

REQUIRED_CERT_TYPES = {
    "A6_CARRY_AUTOMATON_POTENTIAL",
    "RULE1_SYNTACTIC_MINTERM_POLY",
    "RULE1_ATOM_SIMP_MINTERM_POLY",
    "RULE2_FALLING_FACTORIAL",
    "N1_LAYERED_SUBMODULE",
    "EQUATIONAL_PROOF_TREE",
}


def _tamper_cert_minimal(cert: Dict[str, Any]) -> Dict[str, Any]:
    c = copy.deepcopy(cert)
    ct = c["cert_type"]
    mask = (1 << int(c["width"])) - 1
    if ct == "A6_CARRY_AUTOMATON_POTENTIAL":
        c["diff_weighted"]["K"] = (int(c["diff_weighted"]["K"]) + 1) & mask
        c["potential"]["K"] = (int(c["potential"]["K"]) + 1) & mask
        c["potential"]["U"][0][0] = (int(c["potential"]["U"][0][0]) - 1) & mask
    elif ct in ("RULE1_SYNTACTIC_MINTERM_POLY", "RULE1_ATOM_SIMP_MINTERM_POLY"):
        c["expanded_poly"] = [[[], 1]]
    elif ct == "RULE2_FALLING_FACTORIAL":
        if c["ff_terms"]:
            c["ff_terms"][0]["v2_sum"] = int(c["ff_terms"][0]["v2_sum"]) + 1
        else:
            c["width"] = int(c["width"]) + 1
    elif ct == "N1_LAYERED_SUBMODULE":
        c["layers"][0]["gens"] = []
        if c == cert:
            c["layers"] = []
    elif ct == "EQUATIONAL_PROOF_TREE":
        c["root_step"] = len(c["steps"])
    else:
        raise ValueError("Untested certificate family: " + ct)
    return c


def _collect_optional_external_samples() -> List[dict]:
    """If full Suite A / B / C files exist locally, sample 20 rows from each suite."""
    extra: List[dict] = []
    rng = random.Random(20261206)
    t2_root = ROOT.parent / "mba_neurosym_lab"

    dep_dedup = t2_root / "results" / "deploy_queries_v1_split_global_dedup.jsonl"
    if dep_dedup.exists():
        rows_a = [
            json.loads(ln)
            for ln in dep_dedup.read_text(encoding="utf-8").splitlines()
            if ln.strip()
        ]
        rows_a = [r for r in rows_a if r.get("split") == "test" and r.get("simplifier_status") == "ok"]
        for r in rng.sample(rows_a, min(20, len(rows_a))):
            extra.append(
                {
                    "qid": f"ext_suiteA:{r['qid']}",
                    "suite": "SuiteA_ExternalSample",
                    "obf": r["obf"],
                    "out": r["out"],
                    "width": int(r.get("width", 64)),
                    "expected_verdict": None,
                }
            )

    hs_dir = t2_root / "results" / "hardsets_v1"
    if hs_dir.exists():
        rows_b: List[dict] = []
        for p in sorted(hs_dir.glob("*.jsonl")):
            for ln in p.read_text(encoding="utf-8").splitlines():
                if not ln.strip():
                    continue
                r = json.loads(ln)
                if r.get("status") == "ok" and r.get("out_parseable"):
                    rows_b.append(r)
        for r in rng.sample(rows_b, min(20, len(rows_b))):
            extra.append(
                {
                    "qid": f"ext_suiteB:{r['qid']}",
                    "suite": "SuiteB_ExternalSample",
                    "obf": r["obf"],
                    "out": r["out"],
                    "width": int(r.get("width", 64)),
                    "expected_verdict": None,
                }
            )

    splits_p = ROOT / "data" / "third_party" / "splits.jsonl"
    if splits_p.exists():
        if str(ROOT) not in sys.path:
            sys.path.insert(0, str(ROOT))
        from scripts.build_splits_and_classify import iter_dataset_rows

        mf = json.loads((ROOT / "data" / "third_party" / "MANIFEST.json").read_text(encoding="utf-8"))
        test_keys = []
        for ln in splits_p.read_text(encoding="utf-8").splitlines():
            r = json.loads(ln)
            if r["split"] == "test":
                test_keys.append((r["dataset_id"], int(r["row_idx"])))
        chosen_c = set(rng.sample(test_keys, min(20, len(test_keys))))
        for ds in mf["datasets"]:
            if not (ROOT / ds["path"]).exists():
                continue
            for ridx, obf_s, gt_s in iter_dataset_rows(ds):
                if (ds["dataset_id"], ridx) in chosen_c:
                    extra.append(
                        {
                            "qid": f"ext_suiteC:{ds['dataset_id']}#{ridx}",
                            "suite": "SuiteC_ExternalSample",
                            "obf": obf_s,
                            "out": gt_s,
                            "width": int(ds.get("bitwidth", 64)),
                            "expected_verdict": None,
                        }
                    )
    return extra


def main() -> int:
    ap = argparse.ArgumentParser(description="Small-scale (<10 min) end-to-end reproduction & dual-TCB check.")
    ap.add_argument("--workers", type=int, default=4, help="Worker processes for CLI batch (default: 4)")
    ap.add_argument("--timeout-s", type=float, default=5.0, help="Per-pair timeout in seconds (default: 5.0)")
    ap.add_argument(
        "--include-external-if-present",
        action="store_true",
        help="Also sample 20 rows each from Suites A, B, and C if upstream files are present locally",
    )
    args = ap.parse_args()

    t0 = time.perf_counter()
    if not PERM_SAMPLE.exists():
        sys.stderr.write(f"Missing {PERM_SAMPLE}\n")
        return 2

    queries = [json.loads(ln) for ln in PERM_SAMPLE.read_text(encoding="utf-8").splitlines() if ln.strip()]
    if args.include_external_if_present:
        queries.extend(_collect_optional_external_samples())

    work_dir = Path(tempfile.mkdtemp(prefix="mba_small_repro_"))
    try:
        in_jsonl = work_dir / "queries.jsonl"
        out_jsonl = work_dir / "verdicts.jsonl"
        certs_gz = work_dir / "certs.jsonl.gz"
        in_jsonl.write_text(
            "\n".join(json.dumps(q, separators=(",", ":"), ensure_ascii=False) for q in queries) + "\n",
            encoding="utf-8",
        )

        # 1. Run `mba_equiv_cli.py batch`
        cmd_batch = [
            sys.executable,
            str(CLI_PATH),
            "batch",
            "--input",
            str(in_jsonl),
            "--output",
            str(out_jsonl),
            "--workers",
            str(args.workers),
            "--timeout-s",
            str(args.timeout_s),
            "--cert-jsonl-gz",
            str(certs_gz),
        ]
        p_bat = subprocess.run(cmd_batch, capture_output=True, text=True, check=False)
        if p_bat.returncode != 0:
            sys.stderr.write(f"CLI batch failed ({p_bat.returncode}):\n{p_bat.stderr}\n")
            return 1

        out_rows = [json.loads(ln) for ln in out_jsonl.read_text(encoding="utf-8").splitlines() if ln.strip()]
        if [q["qid"] for q in queries] != [r["qid"] for r in out_rows]:
            raise ValueError("Mismatched output order or count")

        by_verdict = Counter(r["verdict"] for r in out_rows)
        by_cert_type = Counter(r["cert_type"] for r in out_rows if r.get("cert_type"))
        by_suite = Counter(f"{q['suite']}:{r['verdict']}" for q, r in zip(queries, out_rows))

        for q, r in zip(queries, out_rows):
            if "expected_type" in q and r.get("cert_type") != q["expected_type"]:
                raise ValueError("Wrong certificate family on " + q["qid"])
            if r["verdict"] == "PROVED_EQUAL" and (not r.get("cert_path") or not r.get("certified")):
                raise ValueError("Missing certificate for " + q["qid"])
            exp_v = q.get("expected_verdict")
            if exp_v is not None and r["verdict"] != exp_v:
                sys.stderr.write(f"Unexpected verdict on {q['qid']}: expected {exp_v}, got {r}\n")
                return 1

        missing_cts = REQUIRED_CERT_TYPES - set(by_cert_type.keys())
        if missing_cts:
            sys.stderr.write(f"Small repro did not cover required cert_types: {missing_cts}\n")
            return 1

        # 2. Cross-verify all emitted certificates + tampered controls via BOTH Python TCB and Node.js TCB
        cert_lines = gzip.decompress(certs_gz.read_bytes()).decode("utf-8").splitlines()
        dual_batch = work_dir / "dual_check.jsonl.gz"
        expected_ok_map: Dict[str, bool] = {}

        with gzip.open(dual_batch, "wt", encoding="utf-8") as gf:
            for q, r in zip(queries, out_rows):
                if r["verdict"] == "PROVED_EQUAL" and r.get("cert_path"):
                    line_idx = int(r["cert_path"].split("#")[1]) - 1
                    c_str = cert_lines[line_idx]
                    hid = f"honest:{q['qid']}"
                    expected_ok_map[hid] = True
                    gf.write(
                        json.dumps(
                            {"id": hid, "obf": q["obf"], "out": q["out"], "width": q["width"], "cert_json": c_str},
                            separators=(",", ":"),
                            ensure_ascii=False,
                        )
                        + "\n"
                    )
                    tid = f"tamper:{q['qid']}"
                    expected_ok_map[tid] = False
                    t_obj = _tamper_cert_minimal(json.loads(c_str))
                    gf.write(
                        json.dumps(
                            {"id": tid, "obf": q["obf"], "out": q["out"], "width": q["width"], "cert": t_obj},
                            separators=(",", ":"),
                            ensure_ascii=False,
                        )
                        + "\n"
                    )

        p_py = subprocess.run(
            [sys.executable, str(PY_TCB), "--batch-jsonl", str(dual_batch)],
            capture_output=True,
            text=True,
            check=True,
        )
        p_mjs = subprocess.run(
            ["node", str(MJS_TCB), "--batch-jsonl", str(dual_batch)],
            capture_output=True,
            text=True,
            check=True,
        )

        py_res = {r["id"]: bool(r["ok"]) for r in (json.loads(l) for l in p_py.stdout.splitlines() if l.strip())}
        mjs_res = {r["id"]: bool(r["ok"]) for r in (json.loads(l) for l in p_mjs.stdout.splitlines() if l.strip())}

        disagreements = [k for k in expected_ok_map if py_res.get(k) != mjs_res.get(k)]
        wrong = [k for k, exp in expected_ok_map.items() if py_res.get(k) != exp or mjs_res.get(k) != exp]
        if disagreements or wrong:
            sys.stderr.write(f"Dual-verifier mismatch! disagreements={disagreements[:5]} wrong={wrong[:5]}\n")
            return 1

        elapsed_s = round(time.perf_counter() - t0, 2)
        summary = {
            "status": "PASS",
            "elapsed_s": elapsed_s,
            "queries_run": len(queries),
            "verdicts": dict(sorted(by_verdict.items())),
            "cert_types_covered": dict(sorted(by_cert_type.items())),
            "suite_breakdown": dict(sorted(by_suite.items())),
            "dual_tcb_checks": len(expected_ok_map),
            "dual_tcb_disagreements": len(disagreements),
        }
        print(json.dumps(summary, indent=2, ensure_ascii=False))
        return 0
    finally:
        shutil.rmtree(work_dir, ignore_errors=True)


if __name__ == "__main__":
    raise SystemExit(main())
