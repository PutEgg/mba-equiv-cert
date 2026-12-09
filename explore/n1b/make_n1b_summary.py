#!/usr/bin/env python3
"""Aggregate all N1b verification results into explore/n1b/results/n1b_summary.json and print HANDOFF tables."""

from __future__ import annotations

import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent.parent
sys.path.insert(0, str(ROOT))

from explore.n1b.run_n1b_dev_full import _git_info

RES = ROOT / "explore" / "n1b" / "results"


def _load(name: str) -> dict:
    return json.loads((RES / name).read_text(encoding="utf-8"))


def main() -> int:
    r_full = _load("n1b_dev_full_summary.json")
    r_25 = _load("n1b_2_5_howell_vs_echelon.json")
    r_26 = _load("n1b_2_6_real_small_width_summary.json")
    r_27 = _load("n1b_2_7_mut64_summary.json")
    head, dirty = _git_info()

    ok_24 = r_full["section_2_4_falling_factorial_crosscheck"]["pass"]
    ok_25 = r_25["all_pass"]
    ok_26 = r_26["pass"]
    ok_27 = r_27["pass"]
    ok_probes = r_full["probe_10k_failures"] == 0
    t4_pct = r_full["section_2_3_four_tiers"]["tier4_pct_of_eligible"]

    if not (ok_24 and ok_25 and ok_26 and ok_27 and ok_probes):
        gate = "FAIL_STOP_REPORT"
    elif t4_pct >= 10.0:
        gate = "PASS_ENTER_SEC3_SCHEDULE"
    else:
        gate = "PASS_SMALL_INCREMENT_UNDER_10PCT"

    summary = {
        "task": "N1b_followup_verification",
        "git_head": head,
        "git_dirty": dirty,
        "gate_2_8_verdict": gate,
        "checks": {
            "2_4_falling_factorial_pass": ok_24,
            "2_5_howell_vs_echelon_pass": ok_25,
            "2_6_real_small_width_pass": ok_26,
            "2_7_mut64_pass": ok_27,
            "probe_10k_zero_failures": ok_probes,
        },
        "eligible_total": r_full["eligible_total"],
        "tier4_only_N1_count": r_full["section_2_3_four_tiers"]["tier4_only_N1"],
        "tier4_only_N1_pct": t4_pct,
        "source_git_heads": {
            "n1b_dev_full": r_full["git_head"],
            "n1b_2_5": r_25["git_head"],
            "n1b_2_6": r_26["git_head"],
            "n1b_2_7": r_27["git_head"],
        },
        "all_source_git_dirty_false": all(
            not x["git_dirty"] for x in (r_full, r_25, r_26, r_27)
        ),
    }
    (RES / "n1b_summary.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")

    # Print verbatim Table 2.2 (Four Categories)
    c = r_full["section_2_2_four_categories"]
    cat_labels = [
        ("1_pure_poly", "1. 纯多项式"),
        ("2_poly_plus_var_bitwise", "2. 多项式+只含变量按位原子"),
        ("3_poly_plus_arith_bitwise", "3. 多项式+含算术按位原子"),
    ]
    print("### TABLE_2_2")
    print("| 类别 | 行数 | 证出 | 未知(原因) | 维数(中/p90/最大) | 耗时ms(中/p90/最大) | 指针 |")
    print("| --- | ---: | ---: | --- | --- | --- | --- |")
    for key, label in cat_labels:
        d = c[key]
        unk_str = f"{d['unknown']}" if d["unknown"] == 0 else f"{d['unknown']} ({d['unknown_reasons']})"
        dm = d["dim_dist"]
        tm = d["ms_dist"]
        print(
            f"| {label} | {d['n_rows']} | {d['proved_equal']} | {unk_str} | "
            f"{dm['median']}/{dm['p90']}/{dm['max']} | {tm['median']}/{tm['p90']}/{tm['max']} | "
            f"`explore/n1b/results/n1b_dev_full_summary.json#section_2_2_four_categories` |"
        )
    print(
        f"| 4. 乘积在按位内(范围外仅计数) | {c['4_mul_inside_bitwise']['n_rows']} | - | - | - | - | "
        f"`explore/n1b/results/n1b_dev_full_summary.json#section_2_2_four_categories` |"
    )

    # Print verbatim Table 2.3 (Four Tiers)
    t = r_full["section_2_3_four_tiers"]
    n_el = r_full["eligible_total"]
    print("\n### TABLE_2_3")
    print("| 最早证出档位 (基数=1338合格行) | 行数 | 占比 | 指针 |")
    print("| --- | ---: | ---: | --- |")
    for key, label in [
        ("tier1_expanded_poly_zero", "1. 按位原子展开后多项式直接为零"),
        ("tier2_falling_factorial", "2. 下降阶乘判零证出"),
        ("tier3_A4x", "3. A4x 证出"),
        ("tier4_only_N1", "4. 仅本方法证出 (净增量)"),
        ("unproved", "未证出"),
    ]:
        cnt = t[key]
        pct = round(100.0 * cnt / n_el, 2)
        print(f"| {label} | {cnt} | {pct:.2f}% | `explore/n1b/results/n1b_dev_full_summary.json#section_2_3_four_tiers` |")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
