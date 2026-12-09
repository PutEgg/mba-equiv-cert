#!/usr/bin/env python3
"""Recompute row-level audit summaries from existing logged evaluation JSONLs:
  1. `results/d06/d06c_sec1_1_simplifier_output_audit.json`:
     Five-way partition of simplifier outputs across Suite A (deduplicated 11,926,
     pre-dedup status=='ok' 12,492, all file rows 12,506) and Suite B (B1 12,011,
     B2 11,420), under both the 7-baseline configuration union and the 5-SMT solver
     union, plus baseline refutation checks.
  2. `results/d06/d06c_sec1_2_a4_only_reasons.json`:
     Certified-stage reason distributions, maximum per-stage latencies, dataset breakdowns,
     and structural buckets for rows proved by uncertified `A4` where none of the four
     certified stages proved equivalence (`84` in Suite A, `278` in Suite B1 / `277` in B2,
     `16` in Suite C out-of-fragment, `0` in Suite C in-fragment).
  3. `results/d06/d06c_sec1_8_subset_baselines.json`:
     Per-dataset certified rates (included vs. excluded datasets) and 10-second baseline
     solve rates (`bitwuzla`, `z3`, and 5-SMT union) on the origin-licensed redistributable
     subsets of Suites A (`5,228` rows), B1 (`8,983` rows), and B2 (`8,523` rows) alongside
     the corresponding full-suite figures.

Read-only over existing `results/j2/*.jsonl` and `results/d06/sec2_2_*.jsonl` logs; never
invokes any prover or SMT solver.
"""

from __future__ import annotations

import argparse
from collections import Counter
import datetime
import json
from pathlib import Path
import subprocess
import sys
import time
from typing import Any, Dict, Iterable, List, Tuple

ROOT = Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from scripts.build_redistributable_bench_data import (
    SUITE_A_ALLOWED,
    SUITE_A_EXCLUDED,
    SUITE_B_ALLOWED,
    SUITE_B_EXCLUDED,
)

ALL_7_CONFIGS: Tuple[str, ...] = (
    "z3",
    "z3_intblast",
    "bitwuzla",
    "cvc5",
    "cvc5_iand",
    "proofcert_nosmt",
    "proofcert_full",
)
ALL_5_SMTS: Tuple[str, ...] = (
    "z3",
    "z3_intblast",
    "bitwuzla",
    "cvc5",
    "cvc5_iand",
)
CERT_STAGE_KEYS: Tuple[str, ...] = (
    "A6_cert",
    "RULE1_SYNTACTIC",
    "RULE1_ATOM_SIMP",
    "RULE2_FF",
)


def _pct(num: int, den: int) -> float:
    return round(100.0 * num / den, 2) if den > 0 else 0.0


def _git_provenance(require_clean: bool) -> Dict[str, Any]:
    head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    dirty_str = subprocess.check_output(["git", "status", "--porcelain"], cwd=ROOT, text=True).strip()
    dirty = bool(dirty_str)
    if require_clean and dirty:
        raise RuntimeError(f"Git working tree is dirty:\n{dirty_str}")
    return {
        "git_head": head,
        "git_dirty": dirty,
        "generated_at_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(timespec="seconds"),
    }


def _load_jsonl(path: Path) -> List[Dict[str, Any]]:
    rows: List[Dict[str, Any]] = []
    with path.open(encoding="utf-8") as f:
        for ln in f:
            s = ln.strip()
            if s:
                rows.append(json.loads(s))
    return rows


def _partition_simplifier_rows(rows: Iterable[Dict[str, Any]]) -> Dict[str, Any]:
    rows_l = list(rows)
    n = len(rows_l)
    cert_proved = 0
    uncert_only_proved = 0
    refuted = 0
    undecided = 0
    undecided_7_proved = 0
    undecided_7_none = 0
    undecided_5smt_proved = 0
    undecided_5smt_none = 0
    refuted_qids: List[str] = []
    baseline_refutations: List[Dict[str, Any]] = []

    for r in rows_l:
        v = r["verdict"]
        v7 = r["v7"]
        b_ref = [cfg for cfg in ALL_7_CONFIGS if v7.get(cfg) == "REFUTED"]
        if b_ref:
            baseline_refutations.append(
                {
                    "qid": r["qid"],
                    "our_verdict": v,
                    "refuting_configs": b_ref,
                    "refuting_configs_count": len(b_ref),
                }
            )

        if v == "PROVED_EQUAL":
            if r["j1_certified_nosmt"]:
                cert_proved += 1
            else:
                uncert_only_proved += 1
        elif v == "REFUTED":
            refuted += 1
            refuted_qids.append(r["qid"])
        else:
            undecided += 1
            if any(v7.get(cfg) == "PROVED_EQUAL" for cfg in ALL_7_CONFIGS):
                undecided_7_proved += 1
            else:
                undecided_7_none += 1
            if any(v7.get(cfg) == "PROVED_EQUAL" for cfg in ALL_5_SMTS):
                undecided_5smt_proved += 1
            else:
                undecided_5smt_none += 1

    total_proved = cert_proved + uncert_only_proved
    assert total_proved + refuted + undecided == n
    assert undecided_7_proved + undecided_7_none == undecided
    assert undecided_5smt_proved + undecided_5smt_none == undecided

    return {
        "n_rows": n,
        "certified_proved": cert_proved,
        "certified_proved_pct": _pct(cert_proved, n),
        "uncertified_only_proved": uncert_only_proved,
        "uncertified_only_proved_pct": _pct(uncert_only_proved, n),
        "total_proved": total_proved,
        "total_proved_pct": _pct(total_proved, n),
        "refuted": refuted,
        "refuted_qids": refuted_qids,
        "undecided": undecided,
        "undecided_pct": _pct(undecided, n),
        "seven_baseline_configs": {
            "configs": list(ALL_7_CONFIGS),
            "undecided_proved_by_at_least_one": undecided_7_proved,
            "undecided_by_all_methods": undecided_7_none,
        },
        "five_smt_configs": {
            "configs": list(ALL_5_SMTS),
            "undecided_proved_by_at_least_one": undecided_5smt_proved,
            "undecided_by_all_methods": undecided_5smt_none,
        },
        "baseline_refutations_count": len(baseline_refutations),
        "baseline_refutations": baseline_refutations,
    }


def compute_sec1_1(j2_a: List[Dict[str, Any]], j2_b: List[Dict[str, Any]], prov: Dict[str, Any]) -> Dict[str, Any]:
    a_dedup_ok = [r for r in j2_a if r.get("in_dedup") and r.get("simplifier_status") == "ok"]
    a_pre_dedup_ok = [r for r in j2_a if r.get("simplifier_status") == "ok"]
    a_all = j2_a
    b1 = j2_b
    b2 = [r for r in j2_b if r.get("out_differs_from_obf")]

    p_a_dedup = _partition_simplifier_rows(a_dedup_ok)
    p_a_ok = _partition_simplifier_rows(a_pre_dedup_ok)
    p_a_all = _partition_simplifier_rows(a_all)
    p_b1 = _partition_simplifier_rows(b1)
    p_b2 = _partition_simplifier_rows(b2)
    p_ab1 = _partition_simplifier_rows(a_dedup_ok + b1)

    return {
        "section": "Simplifier_Output_Audit_Suites_A_and_B",
        "provenance": dict(prov),
        "baseline_config_definitions": {
            "seven_baseline_configs": {
                "names": list(ALL_7_CONFIGS),
                "description": (
                    "Five 10-second SMT solver configurations (z3, z3_intblast, bitwuzla, cvc5, cvc5_iand) "
                    "plus two configurations of the earlier uncertified prototype checker (proofcert_nosmt without SMT, "
                    "and proofcert_full with up to two Bitwuzla fallback calls within 10 s); no ROBDD configuration is included."
                ),
            },
            "five_smt_configs": {
                "names": list(ALL_5_SMTS),
                "description": "Five 10-second SMT solver configurations only (z3, z3_intblast, bitwuzla, cvc5, cvc5_iand).",
            },
        },
        "combined_suite_a_dedup_plus_b1": p_ab1,
        "slices": {
            "suite_a_dedup_ok": p_a_dedup,
            "suite_a_pre_dedup_ok": p_a_ok,
            "suite_a_all_rows": p_a_all,
            "suite_b1_all": p_b1,
            "suite_b2_out_differs": p_b2,
        },
    }


def _summarize_a4_only_slice(
    rows: List[Dict[str, Any]],
    dataset_key: str,
    bucket_key: str,
) -> Dict[str, Any]:
    selected: List[Dict[str, Any]] = []
    for r in rows:
        st = r["stages"]
        if st["A4"]["verdict"] == "PROVED_EQUAL" and all(
            st[c]["verdict"] != "PROVED_EQUAL" for c in CERT_STAGE_KEYS
        ):
            selected.append(r)

    ds_counts = Counter(str(r.get(dataset_key, r["qid"].split(":")[0])) for r in selected)
    bucket_counts = Counter(str(r.get(bucket_key, "unknown")) for r in selected)

    per_stage: Dict[str, Any] = {}
    for sk in CERT_STAGE_KEYS:
        rc = Counter(str(r["stages"][sk]["reason"]) for r in selected)
        max_ms = round(max((float(r["stages"][sk]["ms"]) for r in selected), default=0.0), 3)
        per_stage[sk] = {
            "reasons": dict(sorted(rc.items(), key=lambda kv: (-kv[1], kv[0]))),
            "max_ms": max_ms,
        }

    state_cap_qids = [
        r["qid"] for r in selected if r["stages"]["A6_cert"].get("reason") == "state_cap"
    ]

    return {
        "a4_only_count": len(selected),
        "by_dataset": dict(sorted(ds_counts.items(), key=lambda kv: (-kv[1], kv[0]))),
        "by_structural_bucket": dict(sorted(bucket_counts.items(), key=lambda kv: (-kv[1], kv[0]))),
        "certified_stage_outcomes": per_stage,
        "a6_state_cap_qids": state_cap_qids,
    }


def compute_sec1_2(prov: Dict[str, Any]) -> Dict[str, Any]:
    s22_a = _load_jsonl(ROOT / "results" / "d06" / "sec2_2_suite_a.jsonl")
    s22_b = _load_jsonl(ROOT / "results" / "d06" / "sec2_2_suite_b.jsonl")
    s22_b2 = [r for r in s22_b if r.get("out_differs_from_obf")]
    s22_c_in = _load_jsonl(ROOT / "results" / "d06" / "sec2_2_suite_c_in.jsonl")
    s22_c_out = _load_jsonl(ROOT / "results" / "d06" / "sec2_2_suite_c_out.jsonl")

    # Attach dataset to s22_a from qid prefix (`<dataset>:<row_idx>:<tool>`)
    for r in s22_a:
        r.setdefault("dataset", r["qid"].split(":", 1)[0])

    return {
        "section": "Uncertified_A4_Only_Certified_Stage_Reasons",
        "provenance": dict(prov),
        "slices": {
            "suite_a_dedup": _summarize_a4_only_slice(s22_a, "dataset", "track4_bucket"),
            "suite_b1": _summarize_a4_only_slice(s22_b, "dataset", "track4_bucket"),
            "suite_b2": _summarize_a4_only_slice(s22_b2, "dataset", "track4_bucket"),
            "suite_c_in": _summarize_a4_only_slice(s22_c_in, "dataset_id", "dataset_id"),
            "suite_c_out": _summarize_a4_only_slice(s22_c_out, "dataset_id", "route"),
        },
    }


def _eval_slice_solvers(rows: List[Dict[str, Any]]) -> Dict[str, Any]:
    n = len(rows)
    cert = sum(1 for r in rows if r["j1_certified_nosmt"])
    tot = sum(1 for r in rows if r["j1_total_nosmt"])
    bz = sum(1 for r in rows if r["v7"].get("bitwuzla") == "PROVED_EQUAL")
    z3 = sum(1 for r in rows if r["v7"].get("z3") == "PROVED_EQUAL")
    vbs5 = sum(
        1 for r in rows if any(r["v7"].get(cfg) == "PROVED_EQUAL" for cfg in ALL_5_SMTS)
    )
    return {
        "n_rows": n,
        "certified_proved": cert,
        "certified_pct": _pct(cert, n),
        "total_nosmt_proved": tot,
        "total_nosmt_pct": _pct(tot, n),
        "bitwuzla_10s_proved": bz,
        "bitwuzla_10s_pct": _pct(bz, n),
        "z3_10s_proved": z3,
        "z3_10s_pct": _pct(z3, n),
        "vbs_5smt_10s_proved": vbs5,
        "vbs_5smt_10s_pct": _pct(vbs5, n),
    }


def _per_dataset_rates(rows: List[Dict[str, Any]], ds_names: Iterable[str]) -> Dict[str, Any]:
    by_ds: Dict[str, List[Dict[str, Any]]] = {d: [] for d in ds_names}
    for r in rows:
        ds = r["dataset"]
        if ds in by_ds:
            by_ds[ds].append(r)
    out: Dict[str, Any] = {}
    for ds in sorted(by_ds, key=lambda k: (_pct(sum(1 for x in by_ds[k] if x["j1_certified_nosmt"]), len(by_ds[k])), k)):
        out[ds] = _eval_slice_solvers(by_ds[ds])
    return out


def compute_sec1_8(j2_a: List[Dict[str, Any]], j2_b: List[Dict[str, Any]], prov: Dict[str, Any]) -> Dict[str, Any]:
    a_dedup = [r for r in j2_a if r.get("in_dedup") and r.get("simplifier_status") == "ok"]
    a_inc = [r for r in a_dedup if r["dataset"] in SUITE_A_ALLOWED]
    a_exc = [r for r in a_dedup if r["dataset"] in SUITE_A_EXCLUDED]

    b1_all = j2_b
    b1_inc = [r for r in b1_all if r["dataset"] in SUITE_B_ALLOWED]
    b1_exc = [r for r in b1_all if r["dataset"] in SUITE_B_EXCLUDED]

    b2_all = [r for r in j2_b if r.get("out_differs_from_obf")]
    b2_inc = [r for r in b2_all if r["dataset"] in SUITE_B_ALLOWED]
    b2_exc = [r for r in b2_all if r["dataset"] in SUITE_B_EXCLUDED]

    return {
        "section": "Redistributable_Subset_vs_Full_Suite_Baselines",
        "provenance": dict(prov),
        "suite_a": {
            "total_datasets": len(SUITE_A_ALLOWED) + len(SUITE_A_EXCLUDED),
            "included_datasets_count": len(SUITE_A_ALLOWED),
            "excluded_datasets_count": len(SUITE_A_EXCLUDED),
            "subset_included": _eval_slice_solvers(a_inc),
            "excluded_complement": _eval_slice_solvers(a_exc),
            "full_suite": _eval_slice_solvers(a_dedup),
            "per_dataset_included": _per_dataset_rates(a_dedup, SUITE_A_ALLOWED.keys()),
            "per_dataset_excluded": _per_dataset_rates(a_dedup, SUITE_A_EXCLUDED.keys()),
        },
        "suite_b1": {
            "total_datasets": len(SUITE_B_ALLOWED) + len(SUITE_B_EXCLUDED),
            "included_datasets_count": len(SUITE_B_ALLOWED),
            "excluded_datasets_count": len(SUITE_B_EXCLUDED),
            "subset_included": _eval_slice_solvers(b1_inc),
            "excluded_complement": _eval_slice_solvers(b1_exc),
            "full_suite": _eval_slice_solvers(b1_all),
            "per_dataset_included": _per_dataset_rates(b1_all, SUITE_B_ALLOWED.keys()),
            "per_dataset_excluded": _per_dataset_rates(b1_all, SUITE_B_EXCLUDED.keys()),
        },
        "suite_b2": {
            "subset_included": _eval_slice_solvers(b2_inc),
            "excluded_complement": _eval_slice_solvers(b2_exc),
            "full_suite": _eval_slice_solvers(b2_all),
        },
    }


def main() -> int:
    ap = argparse.ArgumentParser(description="Recompute row-level audit summaries (D06C §§1.1, 1.2, 1.8).")
    ap.add_argument("--require-clean-git", action="store_true")
    args = ap.parse_args()

    t0 = time.perf_counter()
    prov = _git_provenance(args.require_clean_git)

    j2_a = _load_jsonl(ROOT / "results" / "j2" / "j2_suite_a.jsonl")
    j2_b = _load_jsonl(ROOT / "results" / "j2" / "j2_suite_b.jsonl")

    s11 = compute_sec1_1(j2_a, j2_b, prov)
    s12 = compute_sec1_2(prov)
    s18 = compute_sec1_8(j2_a, j2_b, prov)

    out_dir = ROOT / "results" / "d06"
    out_dir.mkdir(parents=True, exist_ok=True)
    (out_dir / "d06c_sec1_1_simplifier_output_audit.json").write_text(
        json.dumps(s11, indent=2, ensure_ascii=False) + "\n", encoding="utf-8"
    )
    (out_dir / "d06c_sec1_2_a4_only_reasons.json").write_text(
        json.dumps(s12, indent=2, ensure_ascii=False) + "\n", encoding="utf-8"
    )
    (out_dir / "d06c_sec1_8_subset_baselines.json").write_text(
        json.dumps(s18, indent=2, ensure_ascii=False) + "\n", encoding="utf-8"
    )

    ab = s11["combined_suite_a_dedup_plus_b1"]
    print(
        f"[§1.1] A+B1={ab['n_rows']}: cert={ab['certified_proved']}, uncert_only={ab['uncertified_only_proved']}, "
        f"total_proved={ab['total_proved']}, refuted={ab['refuted']}, undecided={ab['undecided']} "
        f"(7-cfg: {ab['seven_baseline_configs']['undecided_proved_by_at_least_one']} / "
        f"{ab['seven_baseline_configs']['undecided_by_all_methods']}; "
        f"5-smt: {ab['five_smt_configs']['undecided_proved_by_at_least_one']} / "
        f"{ab['five_smt_configs']['undecided_by_all_methods']})"
    )
    print(
        f"[§1.2] A4-only: A={s12['slices']['suite_a_dedup']['a4_only_count']}, "
        f"B1={s12['slices']['suite_b1']['a4_only_count']}, "
        f"B2={s12['slices']['suite_b2']['a4_only_count']}, "
        f"C_in={s12['slices']['suite_c_in']['a4_only_count']}, "
        f"C_out={s12['slices']['suite_c_out']['a4_only_count']}"
    )
    sa_sub = s18["suite_a"]["subset_included"]
    sb1_sub = s18["suite_b1"]["subset_included"]
    sb2_sub = s18["suite_b2"]["subset_included"]
    print(
        f"[§1.8] SubA({sa_sub['n_rows']}): cert={sa_sub['certified_proved']} ({sa_sub['certified_pct']}%), "
        f"bz={sa_sub['bitwuzla_10s_proved']} ({sa_sub['bitwuzla_10s_pct']}%), "
        f"z3={sa_sub['z3_10s_proved']} ({sa_sub['z3_10s_pct']}%), "
        f"vbs5={sa_sub['vbs_5smt_10s_proved']} ({sa_sub['vbs_5smt_10s_pct']}%)"
    )
    print(
        f"[§1.8] SubB1({sb1_sub['n_rows']}): cert={sb1_sub['certified_proved']} ({sb1_sub['certified_pct']}%), "
        f"bz={sb1_sub['bitwuzla_10s_proved']} ({sb1_sub['bitwuzla_10s_pct']}%), "
        f"z3={sb1_sub['z3_10s_proved']} ({sb1_sub['z3_10s_pct']}%), "
        f"vbs5={sb1_sub['vbs_5smt_10s_proved']} ({sb1_sub['vbs_5smt_10s_pct']}%); "
        f"SubB2({sb2_sub['n_rows']}): cert={sb2_sub['certified_proved']}, bz={sb2_sub['bitwuzla_10s_proved']}, "
        f"z3={sb2_sub['z3_10s_proved']}, vbs5={sb2_sub['vbs_5smt_10s_proved']} "
        f"(elapsed={time.perf_counter()-t0:.2f}s)"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
