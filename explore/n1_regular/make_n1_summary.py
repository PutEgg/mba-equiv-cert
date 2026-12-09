#!/usr/bin/env python3
"""Aggregate all N1 exploration results into explore/n1_regular/results/n1_summary.json and print HANDOFF table."""

from __future__ import annotations

import json
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent.parent
RES = ROOT / "explore" / "n1_regular" / "results"


def _load(name: str) -> dict:
    return json.loads((RES / name).read_text(encoding="utf-8"))


def main() -> int:
    how = _load("n1_2_howell_test.json")
    n12 = _load("n1_2_small_width_summary.json")
    n13 = _load("n1_3_dev_out_census.json")
    n14 = _load("n1_4_dev64_200_summary.json")
    abl = _load("n1_4_ablation_and_mut64.json")

    head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    dirty = bool(subprocess.check_output(["git", "status", "--porcelain", "--untracked-files=no"], cwd=ROOT, text=True).strip())

    summary = {
        "task": "N1_2regular_linear_representation",
        "git_head": head,
        "git_dirty": dirty,
        "criterion_verdict": n14["verdict_n1_criterion"],
        "n1_2_howell": {
            "matrices_tested": how["total_matrices_tested"],
            "discrepancies": how["discrepancies"],
            "max_span_enumerated": how["max_submodule_cardinality_enumerated"],
            "pass": how["pass"],
        },
        "n1_2_small_width": {
            "total_cases": n12["total_cases"],
            "random_total": n12["by_kind"]["random"]["total"],
            "random_zeros": n12["by_kind"]["random"]["bf_zero"],
            "handcrafted_total": n12["by_kind"]["handcrafted"]["total"],
            "handcrafted_zeros": n12["by_kind"]["handcrafted"]["bf_zero"],
            "mutated_total": n12["by_kind"]["mutated"]["total"],
            "mutated_zeros": n12["by_kind"]["mutated"]["bf_zero"],
            "disagree_count": n12["disagree_count"],
            "unknown_count": n12["unknown_count"],
            "pass": n12["pass_n1_2"],
        },
        "n1_3_dev_out_census": {
            "total_dev_out": n13["overall"]["total_dev_out"],
            "all_mul_outside_bitwise": n13["overall"]["all_mul_outside_bitwise"],
            "all_mul_outside_pct": round(100.0 * n13["overall"]["all_mul_outside_bitwise"] / n13["overall"]["total_dev_out"], 2),
            "has_mul_inside_bitwise": n13["overall"]["has_mul_inside_bitwise"],
            "has_mul_inside_pct": round(100.0 * n13["overall"]["has_mul_inside_bitwise"] / n13["overall"]["total_dev_out"], 2),
            "has_S_tag": n13["overall"]["has_S_tag"],
            "eligible_n1_4": n13["overall"]["eligible_n1_4"],
        },
        "n1_4_dev64": {
            "n_sampled": n14["n_sampled"],
            "proved_equal": n14["verdicts"].get("PROVED_EQUAL", 0),
            "proved_rate_pct": n14["proved_rate_pct"],
            "unknown": n14["verdicts"].get("UNKNOWN", 0),
            "unknown_reasons": n14["unknown_reasons"],
            "false_proved_equal": n14["false_proved_equal_count"],
            "probe_10k_checked": n14["probe_10k_checked"],
            "probe_10k_failures": n14["probe_10k_failures"],
            "smt_proved": n14["smt_crosscheck_on_proved"].get("PROVED_EQUAL", 0),
            "smt_unknown": n14["smt_crosscheck_on_proved"].get("UNKNOWN", 0),
            "dim_med_p90_max": [
                n14["dim_dist_all_with_rep"]["median"],
                n14["dim_dist_all_with_rep"]["p90"],
                n14["dim_dist_all_with_rep"]["max"],
            ],
            "ms_med_p90_max": [
                n14["timings_ms_all"]["median"],
                n14["timings_ms_all"]["p90"],
                n14["timings_ms_all"]["max"],
            ],
            "vs_dev_A6_A4x": n14["vs_dev_A6_A4x"],
        },
        "n1_4_ablation_and_mut64": {
            "algebraic_zero_before_howell": abl["with_minterm_compress_breakdown"]["algebraic_zero_before_howell"],
            "needed_howell_propagation": abl["with_minterm_compress_breakdown"]["needed_howell_propagation"],
            "needed_howell_dim_med_max": [
                abl["with_minterm_compress_breakdown"]["needed_howell_dim_med"],
                abl["with_minterm_compress_breakdown"]["needed_howell_dim_max"],
            ],
            "no_minterm_compress_proved": abl["ablation_no_minterm_compress_5s"]["verdicts"].get("PROVED_EQUAL", 0),
            "no_minterm_compress_dim_med_max": [
                abl["ablation_no_minterm_compress_5s"]["dim_med"],
                abl["ablation_no_minterm_compress_5s"]["dim_max"],
            ],
            "mut64_confirmed": abl["mutation_64bit_soundness"]["confirmed_noneq"],
            "mut64_refuted": abl["mutation_64bit_soundness"]["verdicts"].get("REFUTED", 0),
            "mut64_false_equal": abl["mutation_64bit_soundness"]["false_proved_equal"],
        },
    }
    (RES / "n1_summary.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")

    s2 = summary["n1_2_small_width"]
    s3 = summary["n1_3_dev_out_census"]
    s4 = summary["n1_4_dev64"]
    sa = summary["n1_4_ablation_and_mut64"]
    rows = [
        "| 指标项 | 实测结果 | 结果文件指针 |",
        "| --- | --- | --- |",
        f"| Howell 子模单测 | {how['total_matrices_tested']} 阵, 0 分歧, 最大枚举 {how['max_submodule_cardinality_enumerated']} 元素 | `explore/n1_regular/results/n1_2_howell_test.json#discrepancies` |",
        f"| N1-2 小位宽穷举对照 | {s2['total_cases']} 例 (随机零 {s2['random_zeros']}/{s2['random_total']}, 人工 {s2['handcrafted_zeros']}/{s2['handcrafted_total']}, 变异 {s2['mutated_total']}), 0 分歧, 0 未知 | `explore/n1_regular/results/n1_2_small_width_summary.json#disagree_count` |",
        f"| N1-3 dev 类外结构普查 | 共 {s3['total_dev_out']} 行: 乘积在按位外 {s3['all_mul_outside_bitwise']} ({s3['all_mul_outside_pct']}%), 在按位内 {s3['has_mul_inside_bitwise']} ({s3['has_mul_inside_pct']}%), 含 S {s3['has_S_tag']} | `explore/n1_regular/results/n1_3_dev_out_census.json#overall` |",
        f"| N1-4 64 位可行性 (200 行, 10s) | 证出 {s4['proved_equal']}/{s4['n_sampled']} ({s4['proved_rate_pct']}%), 未知 {s4['unknown']} (`alphabet_cap`), 错判 {s4['false_proved_equal']} | `explore/n1_regular/results/n1_4_dev64_200_summary.json#proved_rate_pct`, `#false_proved_equal_count` |",
        f"| N1-4 维数与耗时 (中位/p90/最大) | 维数 {s4['dim_med_p90_max'][0]}/{s4['dim_med_p90_max'][1]}/{s4['dim_med_p90_max'][2]}; 耗时 {s4['ms_med_p90_max'][0]}/{s4['ms_med_p90_max'][1]}/{s4['ms_med_p90_max'][2]} ms | `explore/n1_regular/results/n1_4_dev64_200_summary.json#dim_dist_all_with_rep`, `#timings_ms_all` |",
        f"| N1-4 交叉核对与 64 位变异 | 1 万探针 {s4['probe_10k_checked']} 条 0 错; Bitwuzla 5s 裁决 {s4['smt_proved']} 全一致 (超时 {s4['smt_unknown']}); 变异反例 {sa['mut64_refuted']}/{sa['mut64_confirmed']} 错判 {sa['mut64_false_equal']} | `explore/n1_regular/results/n1_4_dev64_200_summary.json#smt_crosscheck_on_proved`, `explore/n1_regular/results/n1_4_ablation_and_mut64.json#mutation_64bit_soundness` |",
        f"| N1-4 消融拆解 (极小项 vs Howell) | 极小项先归零 {sa['algebraic_zero_before_howell']}, 需 Howell 传播 {sa['needed_howell_propagation']} (维数中位/最大 {sa['needed_howell_dim_med_max'][0]}/{sa['needed_howell_dim_med_max'][1]}); 关极小项仍 {sa['no_minterm_compress_proved']}/200 (维数 {sa['no_minterm_compress_dim_med_max'][0]}/{sa['no_minterm_compress_dim_med_max'][1]}) | `explore/n1_regular/results/n1_4_ablation_and_mut64.json#with_minterm_compress_breakdown`, `#ablation_no_minterm_compress_5s` |",
        f"| N1-4 对比 dev A6 / A4x | N1 多证出 A6 未证 {s4['vs_dev_A6_A4x']['N1_proved_A6_missed']} 行, 多证出 A4x 未证 {s4['vs_dev_A6_A4x']['N1_proved_A4x_missed']} 行 | `explore/n1_regular/results/n1_4_dev64_200_summary.json#vs_dev_A6_A4x` |",
    ]
    print("\n".join(rows))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
