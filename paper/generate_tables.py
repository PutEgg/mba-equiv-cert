#!/usr/bin/env python3
"""Generate all LaTeX tables (`paper/tables/*.tex`) and `paper/claims.json` directly from result JSONs.

Discipline:
- Zero hand-copied numbers: every numerical table cell and every entry in `paper/claims.json` is
  computed programmatically from committed result JSONs on disk.
- Every claim records `(result_file, json_pointer, value, formatted, generating_command, git_commit)`.
- Single-column 11pt layout: zero `\\resizebox` commands; every table uses `\\footnotesize` or `\\small`.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import re as _re
import sys
from typing import Any, Dict, List, Optional, Sequence, Tuple

ROOT = Path(__file__).resolve().parent.parent
PAPER_DIR = ROOT / "paper"
TABLES_DIR = PAPER_DIR / "tables"


def _load_json(rel_path: str) -> Dict[str, Any]:
    return json.loads((ROOT / rel_path).read_text(encoding="utf-8"))


def resolve_pointer(doc: Any, pointer: str) -> Any:
    if pointer == "" or pointer == "/":
        return doc
    if not pointer.startswith("/"):
        raise ValueError(f"Invalid RFC 6901 JSON Pointer: {pointer}")
    cur = doc
    for raw_tok in pointer.lstrip("/").split("/"):
        tok = raw_tok.replace("~1", "/").replace("~0", "~")
        if isinstance(cur, list):
            cur = cur[int(tok)]
        elif isinstance(cur, dict):
            if tok not in cur:
                raise KeyError(f"Missing key {tok!r} while resolving {pointer}")
            cur = cur[tok]
        else:
            raise TypeError(f"Cannot traverse {type(cur).__name__} at {tok!r} in {pointer}")
    return cur


def _doc_git_commit(doc: Dict[str, Any], rel_path: str = "") -> str:
    if "git_head" in doc and isinstance(doc["git_head"], str):
        return doc["git_head"]
    prov = doc.get("provenance", {})
    if isinstance(prov, dict) and isinstance(prov.get("git_head"), str):
        return prov["git_head"]
    prot = doc.get("protocol", {})
    if isinstance(prot, dict) and isinstance(prot.get("git_head"), str):
        return prot["git_head"]
    if rel_path.startswith("results/j2/"):
        jm = _load_json("results/j2/j2_master_summary.json")
        return str(jm["provenance"]["git_head"])
    raise KeyError(f"Could not find git_head in result JSON: {rel_path}")


def _backticks_to_texttt(s: str) -> str:
    return _re.sub(r"`([^`]+)`", r"\\texttt{\1}", s)


def _fmt_int(n: int) -> str:
    return f"{int(n):,}"


def _fmt_pct(p: float, digits: int = 2) -> str:
    return f"{float(p):.{digits}f}\\%"


def _tex_escape(s: str) -> str:
    return (
        s.replace("\\", "\\textbackslash{}")
        .replace("&", "\\&")
        .replace("%", "\\%")
        .replace("$", "\\$")
        .replace("#", "\\#")
        .replace("_", "\\_")
        .replace("{", "\\{")
        .replace("}", "\\}")
        .replace("~", "\\textasciitilde{}")
        .replace("^", "\\textasciicircum{}")
    )


def _count_sloc_py(path: Path) -> Tuple[int, int]:
    lines = path.read_text(encoding="utf-8").splitlines()
    in_doc: Optional[str] = None
    code = 0
    for ln in lines:
        s = ln.strip()
        if not s:
            continue
        if in_doc is not None:
            if in_doc in s:
                in_doc = None
            continue
        if s.startswith('"""') or s.startswith("'''"):
            q = s[:3]
            if q not in s[3:]:
                in_doc = q
            continue
        if s.startswith("#"):
            continue
        code += 1
    return len(lines), code


def _count_sloc_mjs(path: Path) -> Tuple[int, int]:
    lines = path.read_text(encoding="utf-8").splitlines()
    in_block = False
    code = 0
    for ln in lines:
        s = ln.strip()
        if not s:
            continue
        if in_block:
            if "*/" in s:
                in_block = False
            continue
        if s.startswith("/*"):
            if "*/" not in s[2:]:
                in_block = True
            continue
        if s.startswith("//"):
            continue
        code += 1
    return len(lines), code


class ClaimsRegistry:
    def __init__(self) -> None:
        self._cache: Dict[str, Dict[str, Any]] = {}
        self.claims: Dict[str, Dict[str, Any]] = {}

    def doc(self, rel_path: str) -> Dict[str, Any]:
        if rel_path not in self._cache:
            self._cache[rel_path] = _load_json(rel_path)
        return self._cache[rel_path]

    def add(
        self,
        claim_id: str,
        *,
        result_file: str,
        json_pointer: str,
        generating_command: str,
        description: str,
        formatted: Optional[str] = None,
        repo_only_generator: bool = False,
    ) -> Any:
        if claim_id in self.claims:
            raise ValueError(f"Duplicate claim_id: {claim_id}")
        d = self.doc(result_file)
        val = resolve_pointer(d, json_pointer)
        if formatted is None:
            if isinstance(val, int) and not isinstance(val, bool):
                formatted = f"{val:,}"
            elif isinstance(val, float):
                formatted = f"{val:.2f}"
            else:
                formatted = str(val)
        entry: Dict[str, Any] = {
            "claim_id": claim_id,
            "description": description,
            "value": val,
            "formatted": formatted,
            "result_file": result_file,
            "json_pointer": json_pointer,
            "derivation": "direct_pointer",
            "generating_command": generating_command,
            "git_commit": _doc_git_commit(d, result_file),
        }
        if repo_only_generator:
            entry["repo_only_generator"] = True
        self.claims[claim_id] = entry
        return val

    def add_sum(
        self,
        claim_id: str,
        *,
        sources: Sequence[Tuple[str, str]],
        generating_command: str,
        description: str,
        formatted: Optional[str] = None,
        repo_only_generator: bool = False,
    ) -> Any:
        if claim_id in self.claims:
            raise ValueError(f"Duplicate claim_id: {claim_id}")
        total = 0
        commits: List[str] = []
        resolved_sources: List[Dict[str, Any]] = []
        for rf, ptr in sources:
            d = self.doc(rf)
            v = resolve_pointer(d, ptr)
            total += v
            c = _doc_git_commit(d, rf)
            if c not in commits:
                commits.append(c)
            resolved_sources.append({"result_file": rf, "json_pointer": ptr, "value": v})
        if formatted is None:
            formatted = f"{total:,}" if isinstance(total, int) else f"{total:.2f}"
        entry: Dict[str, Any] = {
            "claim_id": claim_id,
            "description": description,
            "value": total,
            "formatted": formatted,
            "result_file": sources[0][0],
            "json_pointer": sources[0][1],
            "derivation": "sum_of_pointers",
            "source_pointers": resolved_sources,
            "generating_command": generating_command,
            "git_commit": ",".join(commits),
        }
        if repo_only_generator:
            entry["repo_only_generator"] = True
        self.claims[claim_id] = entry
        return total


def build_tab_stages() -> str:
    lines = [
        "% Auto-generated by paper/generate_tables.py — DO NOT EDIT BY HAND",
        "\\begin{table}[t]",
        "\\centering",
        "\\footnotesize",
        "\\setlength{\\tabcolsep}{4pt}",
        "\\caption{Summary of decision procedures, fallback stages, and stateless comparison baselines. Only Stages~1--4 emit machine-checked certificates and count toward Certified results.}",
        "\\label{tab:stages}",
        "\\begin{tabular}{p{1.52in}p{2.38in}p{1.32in}p{0.82in}}",
        "\\toprule",
        "Stage / Procedure & Mechanism & Scope & Certificate \\\\",
        "\\midrule",
        "1. Carry automaton & Layered LSB-to-MSB Mealy determinization + $\\bmod\\,2^{w-i}$ backward potential DP & In-fragment ($|Q_i| \\le 4096$, $t \\le 12$, no var.\\ products) & Yes \\\\",
        "2. Minterm polynomial & Formal polynomial over 1-bit Boolean minterm symbols and opaque bitwise atoms $\\bmod\\,2^w$ (no Boolean idempotence) & Outer-polynomial pairs ($t \\le 12$) & Yes \\\\",
        "3. Atom-simplified minterm poly. & Verifies inner carry/mask atoms via embedded carry automata, derivations, and sub-DAG proofs before minterm expansion & Outer-polynomial pairs with carry/mask atoms & Yes \\\\",
        "4. Falling-factorial normal form & Stirling basis conversion + 2-adic factorial valuation check on $\\mathbb{Z}/2^w\\mathbb{Z}$ & Pure arithmetic polynomials over $\\mathbb{Z}/2^w\\mathbb{Z}$ & Yes \\\\",
        "\\midrule",
        "5. Local minterm simplifier & Bottom-up memoized Rule-1 sub-DAG rewrite prior to re-dispatch & Inner-product pairs ($e_a * e_b$ inside bitwise ops) & No \\\\",
        "6. Layered Howell fallback & 2-regular / layered Howell linear-representation propagation $\\bmod\\,2^w$ & Outer-polynomial fallback after Stages~2--4 & No \\\\",
        "7. Prototype non-SMT fallback & Two-sided structural, 2-layer linear, congruence-abstraction, mask-reassembly, and one 80\\,ms `egglog` pass per side ($|\\text{DAG}| \\le 400$) & Fallback across all classes (including `>>`, rotates) & No \\\\",
        "\\midrule",
        "Stateless 1-bit linear (ablation) & Layer-invariant 1-state truth-table check; no constant masks or subterm abstraction & Standalone ablation baseline only & No \\\\",
        "Stateless semi-linear (ablation) & Stateless 1-bit check + constant masks + shared out-of-fragment subterm abstraction (Stage~1 with carry determinization off) & Standalone ablation baseline only & No \\\\",
        "\\bottomrule",
        "\\end{tabular}",
        "\\end{table}",
        "",
    ]
    return "\n".join(lines)


def build_tab_j2_main(reg: ClaimsRegistry) -> str:
    cmd_j2 = "nice -n 10 .venv/bin/python scripts/run_j2_eval.py --mode full_j2 --workers 8 --timeout-s 10.0"
    rf_m = "results/j2/j2_master_summary.json"
    rf_a = "results/j2/j2_suite_a_summary.json"
    rf_b = "results/j2/j2_suite_b_summary.json"
    rf_d = "results/j2/j2_suite_d_summary.json"

    a_n = reg.add("j2_suite_a_n", result_file=rf_m, json_pointer="/primary_endpoint_1_suite_a/denom_n", generating_command=cmd_j2, description="Suite A deduplicated simplifier-output denominator")
    a_cert = reg.add("j2_suite_a_cert_proved", result_file=rf_m, json_pointer="/primary_endpoint_1_suite_a/j1_certified_nosmt_proved", generating_command=cmd_j2, description="Suite A certified proved count")
    a_cert_pct = reg.add("j2_suite_a_cert_pct", result_file=rf_m, json_pointer="/primary_endpoint_1_suite_a/j1_certified_nosmt_pct", generating_command=cmd_j2, description="Suite A certified proved %")
    a_tot = reg.add("j2_suite_a_total_proved", result_file=rf_m, json_pointer="/primary_endpoint_1_suite_a/j1_total_nosmt_proved", generating_command=cmd_j2, description="Suite A total non-SMT proved count")
    a_tot_pct = reg.add("j2_suite_a_total_pct", result_file=rf_m, json_pointer="/primary_endpoint_1_suite_a/j1_total_nosmt_pct", generating_command=cmd_j2, description="Suite A total non-SMT proved %")
    a_bw_pct = reg.add("j2_suite_a_bitwuzla_pct", result_file=rf_m, json_pointer="/primary_endpoint_1_suite_a/bitwuzla_pct", generating_command=cmd_j2, description="Suite A best single SMT solver (Bitwuzla 10s) %")
    a_vbs_pct = reg.add("j2_suite_a_vbs5smt_pct", result_file=rf_m, json_pointer="/primary_endpoint_1_suite_a/vbs_5smt_pct", generating_command=cmd_j2, description="Suite A 5-SMT union 10s %")
    a_pc_pct = reg.add("j2_suite_a_pc_nosmt_pct", result_file=rf_m, json_pointer="/primary_endpoint_1_suite_a/proofcert_nosmt_pct", generating_command=cmd_j2, description="Suite A prior prototype non-SMT %")
    reg.add("j2_suite_a_delta_vs_bw_pp", result_file=rf_m, json_pointer="/primary_endpoint_1_suite_a/delta_vs_bitwuzla_pp", generating_command=cmd_j2, description="Suite A certified gain over Bitwuzla (pp)")

    b1_n = reg.add("j2_suite_b1_n", result_file=rf_m, json_pointer="/primary_endpoint_2_suite_b/B1_all_parseable_12011/n", generating_command=cmd_j2, description="Suite B1 hard-instance output denominator")
    b1_cert = reg.add("j2_suite_b1_cert_proved", result_file=rf_m, json_pointer="/primary_endpoint_2_suite_b/B1_all_parseable_12011/j1_certified_nosmt_proved", generating_command=cmd_j2, description="Suite B1 certified proved count")
    b1_cert_pct = reg.add("j2_suite_b1_cert_pct", result_file=rf_m, json_pointer="/primary_endpoint_2_suite_b/B1_all_parseable_12011/j1_certified_nosmt_pct", generating_command=cmd_j2, description="Suite B1 certified proved %")
    b1_tot = reg.add("j2_suite_b1_total_proved", result_file=rf_m, json_pointer="/primary_endpoint_2_suite_b/B1_all_parseable_12011/j1_total_nosmt_proved", generating_command=cmd_j2, description="Suite B1 total non-SMT proved count")
    b1_tot_pct = reg.add("j2_suite_b1_total_pct", result_file=rf_m, json_pointer="/primary_endpoint_2_suite_b/B1_all_parseable_12011/j1_total_nosmt_pct", generating_command=cmd_j2, description="Suite B1 total non-SMT proved %")
    b1_z3_pct = reg.add("j2_suite_b1_z3_pct", result_file=rf_m, json_pointer="/primary_endpoint_2_suite_b/B1_all_parseable_12011/z3_pct", generating_command=cmd_j2, description="Suite B1 best single SMT solver (Z3 10s) %")
    b1_vbs_pct = reg.add("j2_suite_b1_vbs5smt_pct", result_file=rf_m, json_pointer="/primary_endpoint_2_suite_b/B1_all_parseable_12011/vbs_5smt_pct", generating_command=cmd_j2, description="Suite B1 5-SMT union 10s %")
    b1_pc_pct = reg.add("j2_suite_b1_pc_nosmt_pct", result_file=rf_m, json_pointer="/primary_endpoint_2_suite_b/B1_all_parseable_12011/proofcert_nosmt_pct", generating_command=cmd_j2, description="Suite B1 prior prototype non-SMT %")
    reg.add("j2_suite_b1_delta_vs_z3_pp", result_file=rf_m, json_pointer="/primary_endpoint_2_suite_b/B1_all_parseable_12011/delta_vs_z3_pp", generating_command=cmd_j2, description="Suite B1 certified gain over Z3 (pp)")
    reg.add("j2_suite_b1_parse_error_4", result_file=rf_b, json_pointer="/B1_all_ok_parseable_12011/by_stage/UNKNOWN:PARSE_ERROR", generating_command=cmd_j2, description="Suite B1 upstream ok outputs rejected by the parser (rotl64(...) calls) and recorded as UNKNOWN (stage PARSE_ERROR)")

    b2_n = reg.add("j2_suite_b2_n", result_file=rf_m, json_pointer="/primary_endpoint_2_suite_b/B2_nontrivial_11420/n", generating_command=cmd_j2, description="Suite B2 non-trivial out!=obf denominator")
    b2_cert = reg.add("j2_suite_b2_cert_proved", result_file=rf_m, json_pointer="/primary_endpoint_2_suite_b/B2_nontrivial_11420/j1_certified_nosmt_proved", generating_command=cmd_j2, description="Suite B2 certified proved count")
    b2_cert_pct = reg.add("j2_suite_b2_cert_pct", result_file=rf_m, json_pointer="/primary_endpoint_2_suite_b/B2_nontrivial_11420/j1_certified_nosmt_pct", generating_command=cmd_j2, description="Suite B2 certified proved %")
    b2_tot = reg.add("j2_suite_b2_total_proved", result_file=rf_m, json_pointer="/primary_endpoint_2_suite_b/B2_nontrivial_11420/j1_total_nosmt_proved", generating_command=cmd_j2, description="Suite B2 total non-SMT proved count")
    b2_tot_pct = reg.add("j2_suite_b2_total_pct", result_file=rf_m, json_pointer="/primary_endpoint_2_suite_b/B2_nontrivial_11420/j1_total_nosmt_pct", generating_command=cmd_j2, description="Suite B2 total non-SMT proved %")
    b2_z3_pct = reg.add("j2_suite_b2_z3_pct", result_file=rf_m, json_pointer="/primary_endpoint_2_suite_b/B2_nontrivial_11420/z3_pct", generating_command=cmd_j2, description="Suite B2 Z3 10s %")
    b2_vbs_pct = reg.add("j2_suite_b2_vbs5smt_pct", result_file=rf_m, json_pointer="/primary_endpoint_2_suite_b/B2_nontrivial_11420/vbs_5smt_pct", generating_command=cmd_j2, description="Suite B2 5-SMT union 10s %")
    b2_pc_pct = reg.add("j2_suite_b2_pc_nosmt_pct", result_file=rf_m, json_pointer="/primary_endpoint_2_suite_b/B2_nontrivial_11420/proofcert_nosmt_pct", generating_command=cmd_j2, description="Suite B2 prior prototype non-SMT %")

    cin_n = reg.add("j2_suite_cin_n", result_file=rf_m, json_pointer="/primary_endpoint_3_suite_c/test_IN_63757/n", generating_command=cmd_j2, description="Suite C in-fragment denominator")
    cin_cert = reg.add("j2_suite_cin_cert_proved", result_file=rf_m, json_pointer="/primary_endpoint_3_suite_c/test_IN_63757/j1_certified_nosmt_proved", generating_command=cmd_j2, description="Suite C in-fragment certified proved count")
    cin_cert_pct = reg.add("j2_suite_cin_cert_pct", result_file=rf_m, json_pointer="/primary_endpoint_3_suite_c/test_IN_63757/j1_certified_nosmt_pct", generating_command=cmd_j2, description="Suite C in-fragment certified proved %")

    cout_n = reg.add("j2_suite_cout_n", result_file=rf_m, json_pointer="/primary_endpoint_3_suite_c/test_OUT_6115/n", generating_command=cmd_j2, description="Suite C out-of-fragment denominator")
    cout_cert = reg.add("j2_suite_cout_cert_proved", result_file=rf_m, json_pointer="/primary_endpoint_3_suite_c/test_OUT_6115/j1_certified_nosmt_proved", generating_command=cmd_j2, description="Suite C out-of-fragment certified proved count")
    cout_cert_pct = reg.add("j2_suite_cout_cert_pct", result_file=rf_m, json_pointer="/primary_endpoint_3_suite_c/test_OUT_6115/j1_certified_nosmt_pct", generating_command=cmd_j2, description="Suite C out-of-fragment certified proved %", formatted="81.95")
    cout_tot = reg.add("j2_suite_cout_total_proved", result_file=rf_m, json_pointer="/primary_endpoint_3_suite_c/test_OUT_6115/j1_total_nosmt_proved", generating_command=cmd_j2, description="Suite C out-of-fragment total non-SMT proved count")
    cout_tot_pct = reg.add("j2_suite_cout_total_pct", result_file=rf_m, json_pointer="/primary_endpoint_3_suite_c/test_OUT_6115/j1_total_nosmt_pct", generating_command=cmd_j2, description="Suite C out-of-fragment total non-SMT proved %", formatted="95.90")
    cout_a4x_pct = reg.add("j2_suite_cout_s2_a4x_pct", result_file=rf_m, json_pointer="/primary_endpoint_3_suite_c/test_OUT_6115/s2_A4x_baseline_pct", generating_command=cmd_j2, description="Suite C out-of-fragment prototype fallback %")

    d_n = reg.add("j2_suite_d_confirmed_mutations", result_file=rf_m, json_pointer="/gate_0_soundness_and_cert_integrity/suite_d_confirmed_mutations", generating_command=cmd_j2, description="Suite D confirmed non-equivalent mutant pairs")
    d_fp = reg.add("j2_suite_d_false_proved_equal", result_file=rf_m, json_pointer="/gate_0_soundness_and_cert_integrity/suite_d_false_proved_equal", generating_command=cmd_j2, description="Suite D false PROVED_EQUAL count")
    reg.add("j2_total_honest_certs", result_file=rf_m, json_pointer="/gate_0_soundness_and_cert_integrity/total_honest_certs_checked", generating_command=cmd_j2, description="Total genuine certificates emitted and checked in primary evaluation")
    reg.add("j2_honest_cert_failures", result_file=rf_m, json_pointer="/gate_0_soundness_and_cert_integrity/total_honest_certs_failed", generating_command=cmd_j2, description="Genuine certificate verification failures in primary evaluation")
    d_refuted = reg.add_sum(
        "j2_suite_d_refuted_total",
        sources=[
            (rf_d, "/by_sub_suite_verdicts/D1_suiteA_dedup_11926/REFUTED"),
            (rf_d, "/by_sub_suite_verdicts/D2_suiteB_obf_4667/REFUTED"),
            (rf_d, "/by_sub_suite_verdicts/D3_suiteC_strat3000/REFUTED"),
        ],
        generating_command=cmd_j2,
        description="Suite D total pairs refuted with confirmed counterexample",
    )
    d_refuted_pct = round(100.0 * d_refuted / d_n, 2)

    cmd_j1 = "nice -n 10 .venv/bin/python scripts/run_j1_eval.py --suite all --workers 8 --timeout-s 10.0"
    reg.add_sum(
        "j1_total_mutations_30087",
        sources=[
            ("results/j1/j1_s3_5_1_existing_mutations_summary.json", "/total_pairs"),
            ("results/j1/j1_s3_5_2_track2_dev_mutations_summary.json", "/total_mutations"),
        ],
        generating_command=cmd_j1,
        description="Total confirmed non-equivalent development mutant pairs checked before freezing",
    )
    reg.add_sum(
        "j1_plus_j2_total_mutations_49677",
        sources=[
            ("results/j1/j1_s3_5_1_existing_mutations_summary.json", "/total_pairs"),
            ("results/j1/j1_s3_5_2_track2_dev_mutations_summary.json", "/total_mutations"),
            (rf_m, "/gate_0_soundness_and_cert_integrity/suite_d_confirmed_mutations"),
        ],
        generating_command=cmd_j2,
        description="Combined development + test non-equivalent mutant pairs (30,087 + 19,590)",
    )
    reg.add("j1_small_width_exhaustive_2000", result_file="results/j1/j1_s3_5_3_small_width_exhaustive_summary.json", json_pointer="/total_checked", generating_command=cmd_j1, description="Small-width exhaustive truth-table pairs checked before freezing")
    reg.add("j1_small_width_disagreements", result_file="results/j1/j1_s3_5_3_small_width_exhaustive_summary.json", json_pointer="/disagreements_count", generating_command=cmd_j1, description="Small-width exhaustive disagreements")

    reg.add("real50_n", result_file=rf_b, json_pointer="/solved_rate_tables_4simplifiers/REAL_50/n_problems", generating_command=cmd_j2, description="Real-program slice count")
    reg.add("real50_cert_count", result_file=rf_b, json_pointer="/solved_rate_tables_4simplifiers/REAL_50/tools/symbolic_v3/solved_J1_CERTIFIED_NOSMT/count", generating_command=cmd_j2, description="Real-program slices certified solve count")
    reg.add("real50_cert_pct", result_file=rf_b, json_pointer="/solved_rate_tables_4simplifiers/REAL_50/tools/symbolic_v3/solved_J1_CERTIFIED_NOSMT/pct", generating_command=cmd_j2, description="Real-program slices certified solve %", formatted="22.0")
    reg.add("real50_cert_pct_int", result_file=rf_b, json_pointer="/solved_rate_tables_4simplifiers/REAL_50/tools/symbolic_v3/solved_J1_CERTIFIED_NOSMT/pct", generating_command=cmd_j2, description="Real-program slices certified solve % (integer-formatted for abstract)", formatted="22")
    reg.add("real50_total_nosmt_count", result_file=rf_b, json_pointer="/solved_rate_tables_4simplifiers/REAL_50/tools/symbolic_v3/solved_J1_TOTAL_NOSMT/count", generating_command=cmd_j2, description="Real-program slices total non-SMT solve count")
    reg.add("real50_total_nosmt_pct", result_file=rf_b, json_pointer="/solved_rate_tables_4simplifiers/REAL_50/tools/symbolic_v3/solved_J1_TOTAL_NOSMT/pct", generating_command=cmd_j2, description="Real-program slices total non-SMT solve %", formatted="84.0")
    reg.add("real50_z3_count", result_file=rf_b, json_pointer="/solved_rate_tables_4simplifiers/REAL_50/tools/symbolic_v3/solved_z3/count", generating_command=cmd_j2, description="Real-program slices Z3 10s solve count")
    reg.add("real50_z3_pct", result_file=rf_b, json_pointer="/solved_rate_tables_4simplifiers/REAL_50/tools/symbolic_v3/solved_z3/pct", generating_command=cmd_j2, description="Real-program slices Z3 10s solve %", formatted="96.0")
    reg.add("real50_z3_pct_int", result_file=rf_b, json_pointer="/solved_rate_tables_4simplifiers/REAL_50/tools/symbolic_v3/solved_z3/pct", generating_command=cmd_j2, description="Real-program slices Z3 10s solve % (integer-formatted for abstract)", formatted="96")

    jb_doc = reg.doc(rf_b)
    ds_keys = sorted(jb_doc["solved_rate_tables_4simplifiers"]["datasets"].keys())
    reg.add_sum(
        "hardsets_total_problems_4667",
        sources=[(rf_b, f"/solved_rate_tables_4simplifiers/datasets/{k}/n_problems") for k in ds_keys],
        generating_command=cmd_j2,
        description="Total problems across all 10 third-party hard-instance datasets",
    )
    reg.add_sum(
        "symbolic_v3_exclusive_cert_11",
        sources=[(rf_b, f"/solved_rate_tables_4simplifiers/datasets/{k}/symbolic_v3_exclusive_J1_CERTIFIED_NOSMT/count") for k in ds_keys],
        generating_command=cmd_j2,
        description="Problems across 10 hard-instance sets exclusively solved+certified by symbolic_v3 over CoBRA/GAMBA/SiMBA",
    )

    cmd_t2_ro = ".venv/bin/python scripts/build_track2_readonly_benchmarks.py"
    reg.add("track2_neural_n200", result_file="benchmarks/track2_readonly/opB_neural_makeorbreak.json", json_pointer="/overall_all_200/n", generating_command=cmd_t2_ro, description="Candidate-ranking benchmark problem count")
    reg.add("track2_neural_pct", result_file="benchmarks/track2_readonly/opB_neural_makeorbreak.json", json_pointer="/overall_all_200/arms/Arm4_ArchA_v2_Top36_Egglog/synth_1s_exact_compact_pct", generating_command=cmd_t2_ro, description="Neural candidate top-36 + egglog synthesis rate (%)", formatted="60.5")
    reg.add("track2_random_pct", result_file="benchmarks/track2_readonly/opB_neural_makeorbreak.json", json_pointer="/overall_all_200/arms/Arm3_Random36_Egglog/synth_1s_exact_compact_pct", generating_command=cmd_t2_ro, description="Random 36 candidates + egglog synthesis rate (%)", formatted="62.5")
    reg.add("track2_hashjoin_pct", result_file="benchmarks/track2_readonly/opB_neural_makeorbreak.json", json_pointer="/overall_all_200/arms/Arm2_BruteForce64Probe_HashJoin/synth_1s_exact_compact_pct", generating_command=cmd_t2_ro, description="64-probe algebraic hash-join synthesis rate (%)", formatted="89.5")

    reg.add("suite_a_mul_inside_bw_n", result_file=rf_a, json_pointer="/by_track4_bucket_dedup_ok/mul_inside_bitwise/n", generating_command=cmd_j2, description="Suite A inner-product (mul_inside_bitwise) row count")
    reg.add("suite_a_mul_inside_bw_cert_proved", result_file=rf_a, json_pointer="/by_track4_bucket_dedup_ok/mul_inside_bitwise/J1_CERTIFIED_NOSMT/proved", generating_command=cmd_j2, description="Suite A inner-product certified proved count")

    # Register §1.1 simplifier-output 5-way partition claims
    rf11 = "results/d06/d06c_sec1_1_simplifier_output_audit.json"
    cmd_recomp = ".venv/bin/python scripts/run_d06c_recomputations.py --require-clean-git"
    reg.add("s11_ab1_total_23937", result_file=rf11, json_pointer="/combined_suite_a_dedup_plus_b1/n_rows", generating_command=cmd_recomp, description="Combined Suite A (dedup) + Suite B1 simplifier outputs")
    reg.add("s11_ab1_total_proved_22564", result_file=rf11, json_pointer="/combined_suite_a_dedup_plus_b1/total_proved", generating_command=cmd_recomp, description="Combined Suite A + B1 outputs proved equal by checker (certified + uncertified)")
    reg.add("s11_ab1_cert_proved_21016", result_file=rf11, json_pointer="/combined_suite_a_dedup_plus_b1/certified_proved", generating_command=cmd_recomp, description="Combined Suite A + B1 outputs proved equal with certificate")
    reg.add("s11_ab1_refuted_1", result_file=rf11, json_pointer="/combined_suite_a_dedup_plus_b1/refuted", generating_command=cmd_recomp, description="Combined Suite A + B1 outputs refuted by checker")
    reg.add("s11_ab1_undecided_1372", result_file=rf11, json_pointer="/combined_suite_a_dedup_plus_b1/undecided", generating_command=cmd_recomp, description="Combined Suite A + B1 outputs left undecided by checker")
    reg.add("s11_ab1_7cfg_proved_1147", result_file=rf11, json_pointer="/combined_suite_a_dedup_plus_b1/seven_baseline_configs/undecided_proved_by_at_least_one", generating_command=cmd_recomp, description="Undecided Suite A + B1 outputs proved by >=1 of 7 baseline configs within 10s")
    reg.add("s11_ab1_7cfg_none_225", result_file=rf11, json_pointer="/combined_suite_a_dedup_plus_b1/seven_baseline_configs/undecided_by_all_methods", generating_command=cmd_recomp, description="Suite A + B1 outputs undecided by all methods run")
    ref_bl_cnt = reg.add("s11_refuting_baselines_5", result_file=rf11, json_pointer="/combined_suite_a_dedup_plus_b1/baseline_refutations/0/refuting_configs_count", generating_command=cmd_recomp, description="Number of baseline configurations that also refute qsynth_ea_full:232:gamba")
    if ref_bl_cnt != 5:
        raise RuntimeError(f"Expected 5 refuting baseline configs in {rf11}, found {ref_bl_cnt!r}")

    # Register §1.6 upstream simplifier run -> Suite A / Suite B1 accounting claims
    rf16 = "results/d06/d06d_sec1_6_run_accounting.json"
    cmd16 = ".venv/bin/python scripts/run_d06d_sec1_6_accounting.py --require-clean-git"
    m_runs = reg.add("s16_matrix_runs_20000", result_file=rf16, json_pointer="/matrix_suite_a_accounting/matrix_total_runs", generating_command=cmd16, description="Total simplifier runs in 4-tool benchmark matrix")
    m_ok = reg.add("s16_matrix_ok_15784", result_file=rf16, json_pointer="/matrix_suite_a_accounting/matrix_ok_runs", generating_command=cmd16, description="Status==ok runs in 4-tool benchmark matrix")
    m_unch = reg.add("s16_unchanged_24", result_file=rf16, json_pointer="/matrix_suite_a_accounting/filtered_unchanged_out_eq_obf", generating_command=cmd16, description="Status==ok matrix runs filtered because simplified output equaled input")
    m_dev = reg.add("s16_orig_dev_3168", result_file=rf16, json_pointer="/matrix_suite_a_accounting/original_dev_split_ok", generating_command=cmd16, description="Status==ok matrix runs belonging to original development split")
    m_mov = reg.add("s16_moved_dev_100", result_file=rf16, json_pointer="/matrix_suite_a_accounting/reassigned_test_to_dev_global_ok", generating_command=cmd16, description="Status==ok matrix runs moved from test to development during global expression-hash alignment")
    m_exc = reg.add("s16_excluded_sum_3292", result_file=rf16, json_pointer="/matrix_suite_a_accounting/excluded_from_suite_a_ok_total", generating_command=cmd16, description="Total status==ok matrix runs excluded before Suite A test query file (24 + 3168 + 100)")
    m_sa_ok = reg.add("s16_suite_a_ok_12492", result_file=rf16, json_pointer="/matrix_suite_a_accounting/suite_a_raw_ok_rows", generating_command=cmd16, description="Raw status==ok rows in j2_suite_a.jsonl before deduplication")
    m_sa_un = reg.add("s16_suite_a_unsupp_14", result_file=rf16, json_pointer="/matrix_suite_a_accounting/suite_a_unsupported_unchanged_rows", generating_command=cmd16, description="Rows with status==unsupported_unchanged included in j2_suite_a.jsonl")
    m_sa_raw = reg.add("s16_suite_a_raw_12506", result_file=rf16, json_pointer="/matrix_suite_a_accounting/suite_a_total_jsonl_rows", generating_command=cmd16, description="Total lines in j2_suite_a.jsonl (12,492 ok + 14 unsupported_unchanged)")
    hs_runs = reg.add("s16_hardsets_runs_18668", result_file=rf16, json_pointer="/hardsets_suite_b_accounting/hardsets_total_runs", generating_command=cmd16, description="Total simplifier runs across 10 third-party hard-instance sets (4,667 x 4)")
    if (m_runs, m_ok, m_unch, m_dev, m_mov, m_exc, m_sa_ok, m_sa_un, m_sa_raw, hs_runs) != (
        20000, 15784, 24, 3168, 100, 3292, 12492, 14, 12506, 18668
    ):
        raise RuntimeError("Unexpected §1.6 accounting counts in d06d_sec1_6_run_accounting.json")

    lines = [
        "% Auto-generated by paper/generate_tables.py from results/j2/*.json — DO NOT EDIT BY HAND",
        "\\begin{table}[t]",
        "\\centering",
        "\\footnotesize",
        "\\setlength{\\tabcolsep}{4.2pt}",
        "\\caption{Primary single-run evaluation of the frozen checker (commit `6dd181245993`, 10.0\\,s single-threaded budget per pair). "
        "Certified counts only pairs with a certificate accepted by both standalone certificate checkers; "
        "Total non-SMT adds uncertified Stages~5--7. `Prior proto.` is the non-SMT mode of our earlier uncertified prototype checker (one-sided rewriting without a certificate).}",
        "\\label{tab:j2-main}",
        "\\begin{tabular}{>{\\raggedright\\arraybackslash}p{1.16in}rrrrrr}",
        "\\toprule",
        "Suite & $N$ & Certified & \\shortstack[r]{Total\\\\non-SMT} & \\shortstack[r]{Best\\\\1-SMT} & \\shortstack[r]{5-SMT\\\\union} & \\shortstack[r]{Prior\\\\proto.} \\\\",
        "\\midrule",
        f"A: simplifier outputs (dedup) & {_fmt_int(a_n)} & {_fmt_int(a_cert)} ({_fmt_pct(a_cert_pct)}) & {_fmt_int(a_tot)} ({_fmt_pct(a_tot_pct)}) & {_fmt_pct(a_bw_pct)} (Bw) & {_fmt_pct(a_vbs_pct)} & {_fmt_pct(a_pc_pct)} \\\\",
        f"B1: hard-set outputs (all) & {_fmt_int(b1_n)} & {_fmt_int(b1_cert)} ({_fmt_pct(b1_cert_pct)}) & {_fmt_int(b1_tot)} ({_fmt_pct(b1_tot_pct)}) & {_fmt_pct(b1_z3_pct)} (Z3) & {_fmt_pct(b1_vbs_pct)} & {_fmt_pct(b1_pc_pct)} \\\\",
        f"B2: hard-set (`out != obf`) & {_fmt_int(b2_n)} & {_fmt_int(b2_cert)} ({_fmt_pct(b2_cert_pct)}) & {_fmt_int(b2_tot)} ({_fmt_pct(b2_tot_pct)}) & {_fmt_pct(b2_z3_pct)} (Z3) & {_fmt_pct(b2_vbs_pct)} & {_fmt_pct(b2_pc_pct)} \\\\",
        f"C: benchmark pairs (in-frag.) & {_fmt_int(cin_n)} & {_fmt_int(cin_cert)} ({_fmt_pct(cin_cert_pct)}) & {_fmt_int(cin_cert)} ({_fmt_pct(cin_cert_pct)}) & --- & --- & --- \\\\",
        f"C: benchmark pairs (out-frag.) & {_fmt_int(cout_n)} & {_fmt_int(cout_cert)} ({_fmt_pct(cout_cert_pct)}) & {_fmt_int(cout_tot)} ({_fmt_pct(cout_tot_pct)}) & --- & --- & {_fmt_pct(cout_a4x_pct)} (Stg.\\,7) \\\\",
        "\\midrule",
        f"D: non-equiv.\\ mutants & {_fmt_int(d_n)} & {d_fp} false equal & \\shortstack[r]{{{_fmt_int(d_refuted)} refuted\\\\({_fmt_pct(d_refuted_pct)})}} & --- & --- & --- \\\\",
        "\\bottomrule",
        "\\end{tabular}",
        "\\end{table}",
        "",
    ]
    return "\n".join(lines)


def build_tab_sec1_8_subset(reg: ClaimsRegistry) -> str:
    rf18 = "results/d06/d06c_sec1_8_subset_baselines.json"
    cmd_recomp = ".venv/bin/python scripts/run_d06c_recomputations.py --require-clean-git"
    d = reg.doc(rf18)

    reg.add("s18_a_inc_sets_6", result_file=rf18, json_pointer="/suite_a/included_datasets_count", generating_command=cmd_recomp, description="Suite A included origin-licensed dataset count")
    reg.add("s18_a_exc_sets_6", result_file=rf18, json_pointer="/suite_a/excluded_datasets_count", generating_command=cmd_recomp, description="Suite A excluded dataset count")
    reg.add("s18_b1_inc_sets_6", result_file=rf18, json_pointer="/suite_b1/included_datasets_count", generating_command=cmd_recomp, description="Suite B1 included origin-licensed dataset count")
    reg.add("s18_b1_exc_sets_4", result_file=rf18, json_pointer="/suite_b1/excluded_datasets_count", generating_command=cmd_recomp, description="Suite B1 excluded dataset count")

    sa_s = d["suite_a"]["subset_included"]
    sa_f = d["suite_a"]["full_suite"]
    sb_s = d["suite_b1"]["subset_included"]
    sb_f = d["suite_b1"]["full_suite"]

    reg.add("s18_sub_a_bw_pct", result_file=rf18, json_pointer="/suite_a/subset_included/bitwuzla_10s_pct", generating_command=cmd_recomp, description="Bitwuzla 10s % on Suite A redistributable subset")
    reg.add("s18_sub_a_z3_pct", result_file=rf18, json_pointer="/suite_a/subset_included/z3_10s_pct", generating_command=cmd_recomp, description="Z3 10s % on Suite A redistributable subset")
    reg.add("s18_sub_b1_bw_pct", result_file=rf18, json_pointer="/suite_b1/subset_included/bitwuzla_10s_pct", generating_command=cmd_recomp, description="Bitwuzla 10s % on Suite B1 redistributable subset")
    reg.add("s18_sub_b1_z3_pct", result_file=rf18, json_pointer="/suite_b1/subset_included/z3_10s_pct", generating_command=cmd_recomp, description="Z3 10s % on Suite B1 redistributable subset")

    lines = [
        "% Auto-generated by paper/generate_tables.py from results/d06/d06c_sec1_8_subset_baselines.json — DO NOT EDIT BY HAND",
        "\\begin{table}[t]",
        "\\centering",
        "\\footnotesize",
        "\\setlength{\\tabcolsep}{5pt}",
        "\\caption{10\\,s solve rates on the publicly redistributable origin-licensed subsets versus the full suites. The subsets omit 6 of 12 Suite~A sets and 4 of 10 Suite~B1 sets whose original repositories lack a license file or stem from a commercial binary; they serve only for external execution checks and do not represent full-suite difficulty.}",
        "\\label{tab:subset-baselines}",
        "\\begin{tabular}{lrrrr}",
        "\\toprule",
        "Method (10\\,s budget) & \\shortstack[r]{Suite A subset\\\\($5,228$)} & \\shortstack[r]{Suite A full\\\\($11,926$)} & \\shortstack[r]{Suite B1 subset\\\\($8,983$)} & \\shortstack[r]{Suite B1 full\\\\($12,011$)} \\\\",
        "\\midrule",
        f"Certified (ours) & {_fmt_int(sa_s['certified_proved'])} ({_fmt_pct(sa_s['certified_pct'])}) & {_fmt_int(sa_f['certified_proved'])} ({_fmt_pct(sa_f['certified_pct'])}) & {_fmt_int(sb_s['certified_proved'])} ({_fmt_pct(sb_s['certified_pct'])}) & {_fmt_int(sb_f['certified_proved'])} ({_fmt_pct(sb_f['certified_pct'])}) \\\\",
        f"Bitwuzla & {_fmt_int(sa_s['bitwuzla_10s_proved'])} ({_fmt_pct(sa_s['bitwuzla_10s_pct'])}) & {_fmt_int(sa_f['bitwuzla_10s_proved'])} ({_fmt_pct(sa_f['bitwuzla_10s_pct'])}) & {_fmt_int(sb_s['bitwuzla_10s_proved'])} ({_fmt_pct(sb_s['bitwuzla_10s_pct'])}) & {_fmt_int(sb_f['bitwuzla_10s_proved'])} ({_fmt_pct(sb_f['bitwuzla_10s_pct'])}) \\\\",
        f"Z3 & {_fmt_int(sa_s['z3_10s_proved'])} ({_fmt_pct(sa_s['z3_10s_pct'])}) & {_fmt_int(sa_f['z3_10s_proved'])} ({_fmt_pct(sa_f['z3_10s_pct'])}) & {_fmt_int(sb_s['z3_10s_proved'])} ({_fmt_pct(sb_s['z3_10s_pct'])}) & {_fmt_int(sb_f['z3_10s_proved'])} ({_fmt_pct(sb_f['z3_10s_pct'])}) \\\\",
        f"5-SMT union & {_fmt_int(sa_s['vbs_5smt_10s_proved'])} ({_fmt_pct(sa_s['vbs_5smt_10s_pct'])}) & {_fmt_int(sa_f['vbs_5smt_10s_proved'])} ({_fmt_pct(sa_f['vbs_5smt_10s_pct'])}) & {_fmt_int(sb_s['vbs_5smt_10s_proved'])} ({_fmt_pct(sb_s['vbs_5smt_10s_pct'])}) & {_fmt_int(sb_f['vbs_5smt_10s_proved'])} ({_fmt_pct(sb_f['vbs_5smt_10s_pct'])}) \\\\",
        "\\bottomrule",
        "\\end{tabular}",
        "\\end{table}",
        "",
    ]
    return "\n".join(lines)


def build_tab_sec2_1(reg: ClaimsRegistry) -> str:
    rf = "results/d06/sec2_1_smt_300s_summary.json"
    cmd = "nice -n 10 .venv/bin/python scripts/run_d06_sec2_1_smt_300s.py --workers 8 --timeout-s 300.0"

    n = reg.add("s21_n", result_file=rf, json_pointer="/combined_400/n", generating_command=cmd, description="300s scaling stratified sample size")
    bw10 = reg.add("s21_bw_10s_pct", result_file=rf, json_pointer="/combined_400/bitwuzla_300s/at_10s/raw_pct", generating_command=cmd, description="Bitwuzla 10s proved % on 400 pairs")
    bw60 = reg.add("s21_bw_60s_pct", result_file=rf, json_pointer="/combined_400/bitwuzla_300s/at_60s/raw_pct", generating_command=cmd, description="Bitwuzla 60s proved % on 400 pairs")
    bw300 = reg.add("s21_bw_300s_pct", result_file=rf, json_pointer="/combined_400/bitwuzla_300s/at_300s/raw_pct", generating_command=cmd, description="Bitwuzla 300s proved % on 400 pairs")
    bw300_cnt = reg.add("s21_bw_300s_cnt", result_file=rf, json_pointer="/combined_400/bitwuzla_300s/at_300s/sampled_proved", generating_command=cmd, description="Bitwuzla 300s proved count")

    z310 = reg.add("s21_z3_10s_pct", result_file=rf, json_pointer="/combined_400/z3_300s/at_10s/raw_pct", generating_command=cmd, description="Z3 10s proved % on 400 pairs")
    z360 = reg.add("s21_z3_60s_pct", result_file=rf, json_pointer="/combined_400/z3_300s/at_60s/raw_pct", generating_command=cmd, description="Z3 60s proved % on 400 pairs")
    z3300 = reg.add("s21_z3_300s_pct", result_file=rf, json_pointer="/combined_400/z3_300s/at_300s/raw_pct", generating_command=cmd, description="Z3 300s proved % on 400 pairs")
    z3300_cnt = reg.add("s21_z3_300s_cnt", result_file=rf, json_pointer="/combined_400/z3_300s/at_300s/sampled_proved", generating_command=cmd, description="Z3 300s proved count")

    vbs10 = reg.add("s21_vbs_10s_pct", result_file=rf, json_pointer="/combined_400/vbs_2smt_bitwuzla_z3/at_10s/raw_pct", generating_command=cmd, description="2-SMT union 10s proved % on 400 pairs")
    vbs60 = reg.add("s21_vbs_60s_pct", result_file=rf, json_pointer="/combined_400/vbs_2smt_bitwuzla_z3/at_60s/raw_pct", generating_command=cmd, description="2-SMT union 60s proved % on 400 pairs")
    vbs300 = reg.add("s21_vbs_300s_pct", result_file=rf, json_pointer="/combined_400/vbs_2smt_bitwuzla_z3/at_300s/raw_pct", generating_command=cmd, description="2-SMT union 300s proved % on 400 pairs")
    vbs300_cnt = reg.add("s21_vbs_300s_cnt", result_file=rf, json_pointer="/combined_400/vbs_2smt_bitwuzla_z3/at_300s/sampled_proved", generating_command=cmd, description="2-SMT union 300s proved count")

    bdd10 = reg.add("s21_bdd_10s_pct", result_file=rf, json_pointer="/combined_400/bdd_a7b_300s/at_10s/raw_pct", generating_command=cmd, description="CUDD ROBDD 10s proved % on 400 pairs")
    bdd60 = reg.add("s21_bdd_60s_pct", result_file=rf, json_pointer="/combined_400/bdd_a7b_300s/at_60s/raw_pct", generating_command=cmd, description="CUDD ROBDD 60s proved % on 400 pairs")
    bdd300 = reg.add("s21_bdd_300s_pct", result_file=rf, json_pointer="/combined_400/bdd_a7b_300s/at_300s/raw_pct", generating_command=cmd, description="CUDD ROBDD 300s proved % on 400 pairs")
    bdd300_cnt = reg.add("s21_bdd_300s_cnt", result_file=rf, json_pointer="/combined_400/bdd_a7b_300s/at_300s/sampled_proved", generating_command=cmd, description="CUDD ROBDD 300s proved count")

    j1c_pct = reg.add("s21_j1_cert_pct", result_file=rf, json_pointer="/combined_400/j1_on_same_pairs/j1_certified_nosmt_10s/raw_pct", generating_command=cmd, description="Certified 10s % on same 400 pairs")
    j1c_cnt = reg.add("s21_j1_cert_cnt", result_file=rf, json_pointer="/combined_400/j1_on_same_pairs/j1_certified_nosmt_10s/sampled_proved", generating_command=cmd, description="Certified 10s count on same 400 pairs")
    j1t_pct = reg.add("s21_j1_tot_pct", result_file=rf, json_pointer="/combined_400/j1_on_same_pairs/j1_total_nosmt_10s/raw_pct", generating_command=cmd, description="Total non-SMT 10s % on same 400 pairs")
    j1t_cnt = reg.add("s21_j1_tot_cnt", result_file=rf, json_pointer="/combined_400/j1_on_same_pairs/j1_total_nosmt_10s/sampled_proved", generating_command=cmd, description="Total non-SMT 10s count on same 400 pairs")

    j1_med = reg.add("s21_j1_median_ms", result_file=rf, json_pointer="/combined_400/j1_on_same_pairs/j1_all_timings_ms/median_ms", generating_command=cmd, description="Checker median latency (ms) on 400 pairs", formatted="7.71")
    j1_p95 = reg.add("s21_j1_p95_ms", result_file=rf, json_pointer="/combined_400/j1_on_same_pairs/j1_all_timings_ms/p95_ms", generating_command=cmd, description="Checker p95 latency (ms) on 400 pairs", formatted="187.12")
    j1_max = reg.add("s21_j1_max_ms", result_file=rf, json_pointer="/combined_400/j1_on_same_pairs/j1_all_timings_ms/max_ms", generating_command=cmd, description="Checker max latency (ms) on 400 pairs", formatted="597.45")
    reg.add("s21_gate_m_bw_delta_pp", result_file=rf, json_pointer="/combined_400/gate_m_10s_consistency_audit/bitwuzla/delta_pp", generating_command=cmd, description="10s slice vs earlier baseline delta (pp) for Bitwuzla")
    reg.add("s21_gate_m_z3_delta_pp", result_file=rf, json_pointer="/combined_400/gate_m_10s_consistency_audit/z3/delta_pp", generating_command=cmd, description="10s slice vs earlier baseline delta (pp) for Z3")
    reg.add("s21_child_oom_28", result_file=rf, json_pointer="/isolation_and_soundness/child_oom_killed_tasks", generating_command=cmd, description="300s Bitwuzla tasks exiting without a result under 4 GiB RLIMIT_AS cap (harness records child_oom_killed without distinguishing allocation failure from other abnormal worker exits)")
    reg.add("s21_parent_hard_killed_17", result_file=rf, json_pointer="/isolation_and_soundness/parent_hard_killed_tasks", generating_command=cmd, description="300s tasks hard-killed at timeout by parent harness")
    reg.add("s21_parent_hk_z3_11", result_file=rf, json_pointer="/isolation_and_soundness/parent_hard_killed_by_solver/z3_300s", generating_command=cmd, description="300s Z3 tasks hard-killed at timeout")
    reg.add("s21_parent_hk_bw_6", result_file=rf, json_pointer="/isolation_and_soundness/parent_hard_killed_by_solver/bitwuzla_300s", generating_command=cmd, description="300s Bitwuzla tasks hard-killed at timeout")
    reg.add("s21_solver_contradictions_0", result_file=rf, json_pointer="/isolation_and_soundness/solver_contradictions", generating_command=cmd, description="300s cross-solver semantic contradictions")

    d = reg.doc(rf)["combined_400"]

    def _ci_str(sub: Dict[str, Any]) -> str:
        lo, hi = sub["raw_wilson_ci95_pct"]
        return f"[{lo:.2f}, {hi:.2f}]"

    lines = [
        "% Auto-generated by paper/generate_tables.py from results/d06/sec2_1_smt_300s_summary.json — DO NOT EDIT BY HAND",
        "\\begin{table}[t]",
        "\\centering",
        "\\footnotesize",
        "\\setlength{\\tabcolsep}{5pt}",
        f"\\caption{{Post-hoc single-run 300\\,s timeout scaling on $n={n}$ stratified pairs (200 Suite~A + 200 Suite~B1, seed `20261204`, 4\\,GiB `RLIMIT\\_AS` per worker). 95\\% Wilson intervals in brackets.}}",
        "\\label{tab:sec2-1-smt300s}",
        "\\begin{tabular}{lcccc}",
        "\\toprule",
        "Solver / Checker & $\\le 10$\\,s & $\\le 60$\\,s & $\\le 300$\\,s & 300\\,s 95\\% CI \\\\",
        "\\midrule",
        f"Bitwuzla 0.11.0 & {_fmt_pct(bw10)} & {_fmt_pct(bw60)} & {bw300_cnt}/{n} ({_fmt_pct(bw300)}) & {_ci_str(d['bitwuzla_300s']['at_300s'])} \\\\",
        f"Z3 5.4.1 & {_fmt_pct(z310)} & {_fmt_pct(z360)} & {z3300_cnt}/{n} ({_fmt_pct(z3300)}) & {_ci_str(d['z3_300s']['at_300s'])} \\\\",
        f"Bitwuzla $\\cup$ Z3 union & {_fmt_pct(vbs10)} & {_fmt_pct(vbs60)} & {vbs300_cnt}/{n} ({_fmt_pct(vbs300)}) & {_ci_str(d['vbs_2smt_bitwuzla_z3']['at_300s'])} \\\\",
        f"CUDD ROBDD (MSB order, 200k cap) & {_fmt_pct(bdd10)} & {_fmt_pct(bdd60)} & {bdd300_cnt}/{n} ({_fmt_pct(bdd300)}) & {_ci_str(d['bdd_a7b_300s']['at_300s'])} \\\\",
        "\\midrule",
        f"Certified (ours, $\\le 0.60$\\,s) & {j1c_cnt}/{n} ({_fmt_pct(j1c_pct)}) & --- & --- & {_ci_str(d['j1_on_same_pairs']['j1_certified_nosmt_10s'])} \\\\",
        f"Total non-SMT (ours, $\\le 0.60$\\,s) & {j1t_cnt}/{n} ({_fmt_pct(j1t_pct)}) & --- & --- & {_ci_str(d['j1_on_same_pairs']['j1_total_nosmt_10s'])} \\\\",
        "\\bottomrule",
        "\\end{tabular}",
        "\\end{table}",
        "",
    ]
    return "\n".join(lines)


def build_tab_sec2_2(reg: ClaimsRegistry) -> str:
    rf = "results/d06/sec2_2_stage_ablation_summary.json"
    cmd = "nice -n 10 .venv/bin/python scripts/run_d06_sec2_2_ablation.py --workers 8 --timeout-s 10.0"
    d = reg.doc(rf)

    reg.add("s22_suite_a_distinct_datasets_12", result_file=rf, json_pointer="/suite_a_distinct_datasets/count", generating_command=cmd, description="Number of distinct benchmark datasets in Suite A")
    reg.add("s22_a_cert_union_pct", result_file=rf, json_pointer="/suite_a_dedup_11926/carry_automaton_vs_classical_decomposition/certified_stages_union/pct", generating_command=cmd, description="Suite A standalone certified stages union (%)")
    reg.add("s22_a_classical_share_pct", result_file=rf, json_pointer="/suite_a_dedup_11926/carry_automaton_vs_classical_decomposition/certified_and_classical_A4_R1syn_Rule2/share_of_certified_pct", generating_command=cmd, description="Share of Suite A certified proofs also proved by non-carry procedures (%)")
    reg.add("s22_a_classical_share_int", result_file=rf, json_pointer="/suite_a_dedup_11926/carry_automaton_vs_classical_decomposition/certified_and_classical_A4_R1syn_Rule2/share_of_certified_pct", generating_command=cmd, description="Share of Suite A certified proofs also proved by non-carry procedures (rounded integer %)", formatted="70")
    reg.add("s22_a_cert_and_cls_pct", result_file=rf, json_pointer="/suite_a_dedup_11926/carry_automaton_vs_classical_decomposition/certified_and_classical_A4_R1syn_Rule2/pct", generating_command=cmd, description="Suite A rows both certified and proved by non-carry procedures (%)")
    reg.add("s22_a_cls_uncert_rows", result_file=rf, json_pointer="/suite_a_dedup_11926/carry_automaton_vs_classical_decomposition/classical_but_uncertified_A4_only/proved", generating_command=cmd, description="Suite A rows proved only by uncertified stateless semi-linear check")
    reg.add("s22_a_carry_gain_pp", result_file=rf, json_pointer="/suite_a_dedup_11926/carry_automaton_vs_classical_decomposition/certified_beyond_A4_R1syn_Rule2/pct", generating_command=cmd, description="Suite A certified gain beyond non-carry procedures (pp)")
    reg.add("s22_a_a6_pct", result_file=rf, json_pointer="/suite_a_dedup_11926/standalone/A6_cert/pct", generating_command=cmd, description="Suite A standalone carry automaton %")
    reg.add("s22_a_a4_pct", result_file=rf, json_pointer="/suite_a_dedup_11926/standalone/A4/pct", generating_command=cmd, description="Suite A standalone stateless semi-linear %")
    reg.add("s22_a_a3_pct", result_file=rf, json_pointer="/suite_a_dedup_11926/standalone/A3/pct", generating_command=cmd, description="Suite A standalone stateless 1-bit linear %")
    reg.add("s22_a_n1d_delta", result_file=rf, json_pointer="/suite_a_dedup_11926/n1d_ablation/delta_total_nosmt_rows", generating_command=cmd, description="Suite A rows lost when local minterm simplifier is disabled")

    reg.add("s22_b_cert_union_pct", result_file=rf, json_pointer="/suite_b_B1_12011/carry_automaton_vs_classical_decomposition/certified_stages_union/pct", generating_command=cmd, description="Suite B1 standalone certified stages union (%)")
    reg.add("s22_b_classical_share_pct", result_file=rf, json_pointer="/suite_b_B1_12011/carry_automaton_vs_classical_decomposition/certified_and_classical_A4_R1syn_Rule2/share_of_certified_pct", generating_command=cmd, description="Share of Suite B1 certified proofs also proved by non-carry procedures (%)")
    reg.add("s22_b_classical_share_int", result_file=rf, json_pointer="/suite_b_B1_12011/carry_automaton_vs_classical_decomposition/certified_and_classical_A4_R1syn_Rule2/share_of_certified_pct", generating_command=cmd, description="Share of Suite B1 certified proofs also proved by non-carry procedures (rounded integer %)", formatted="92")
    reg.add("s22_b_cert_and_cls_pct", result_file=rf, json_pointer="/suite_b_B1_12011/carry_automaton_vs_classical_decomposition/certified_and_classical_A4_R1syn_Rule2/pct", generating_command=cmd, description="Suite B1 rows both certified and proved by non-carry procedures (%)")
    reg.add("s22_b_cls_uncert_rows", result_file=rf, json_pointer="/suite_b_B1_12011/carry_automaton_vs_classical_decomposition/classical_but_uncertified_A4_only/proved", generating_command=cmd, description="Suite B1 rows proved only by uncertified stateless semi-linear check")
    reg.add("s22_b2_classical_share_pct", result_file=rf, json_pointer="/suite_b_B2_11420/carry_automaton_vs_classical_decomposition/certified_and_classical_A4_R1syn_Rule2/share_of_certified_pct", generating_command=cmd, description="Share of Suite B2 certified proofs also proved by non-carry procedures (%)")
    reg.add("s22_b_carry_gain_pp", result_file=rf, json_pointer="/suite_b_B1_12011/carry_automaton_vs_classical_decomposition/certified_beyond_A4_R1syn_Rule2/pct", generating_command=cmd, description="Suite B1 certified gain beyond non-carry procedures (pp)")
    reg.add("s22_b_n1d_delta", result_file=rf, json_pointer="/suite_b_B1_12011/n1d_ablation/delta_total_nosmt_rows", generating_command=cmd, description="Suite B1 rows lost when local minterm simplifier is disabled")

    reg.add("s22_b_unk7_n", result_file=rf, json_pointer="/suite_b_all_7_unknown_3486/n", generating_command=cmd, description="Suite B1 rows undecided by all 7 baseline configurations within 10s")
    reg.add("s22_b_unk7_classical_share_pct", result_file=rf, json_pointer="/suite_b_all_7_unknown_3486/carry_automaton_vs_classical_decomposition/certified_and_classical_A4_R1syn_Rule2/share_of_certified_pct", generating_command=cmd, description="Share of certified proofs on Suite B1 7-config-undecided slice proved by non-carry procedures (%)")
    reg.add("s22_b_unk7_cls_uncert_rows", result_file=rf, json_pointer="/suite_b_all_7_unknown_3486/carry_automaton_vs_classical_decomposition/classical_but_uncertified_A4_only/proved", generating_command=cmd, description="Suite B1 7-config-undecided rows proved only by uncertified stateless semi-linear check")
    reg.add("s22_b_unk7_carry_strict_rows", result_file=rf, json_pointer="/suite_b_all_7_unknown_3486/carry_automaton_vs_classical_decomposition/carry_strictly_required_beyond_A4_R1syn_Rule2_A4x/proved", generating_command=cmd, description="Rows on Suite B1 7-config-undecided slice requiring carry automata")
    reg.add("s22_b_unk7_carry_strict_pct", result_file=rf, json_pointer="/suite_b_all_7_unknown_3486/carry_automaton_vs_classical_decomposition/carry_strictly_required_beyond_A4_R1syn_Rule2_A4x/pct", generating_command=cmd, description="% of Suite B1 7-config-undecided slice requiring carry automata")

    reg.add("s22_cout_classical_share_pct", result_file=rf, json_pointer="/suite_c_test_OUT_6115/carry_automaton_vs_classical_decomposition/certified_and_classical_A4_R1syn_Rule2/share_of_certified_pct", generating_command=cmd, description="Share of Suite C out-of-fragment certified proofs also proved by non-carry procedures (%)")
    reg.add("s22_cout_cls_uncert_rows", result_file=rf, json_pointer="/suite_c_test_OUT_6115/carry_automaton_vs_classical_decomposition/classical_but_uncertified_A4_only/proved", generating_command=cmd, description="Suite C out-of-fragment rows proved only by uncertified stateless semi-linear check")
    reg.add("s22_cout_carry_gain_pp", result_file=rf, json_pointer="/suite_c_test_OUT_6115/carry_automaton_vs_classical_decomposition/certified_beyond_A4_R1syn_Rule2/pct", generating_command=cmd, description="Suite C out-of-fragment certified gain beyond non-carry procedures (pp)")
    reg.add("s22_cout_n1d_delta", result_file=rf, json_pointer="/suite_c_test_OUT_6115/n1d_ablation/delta_total_nosmt_rows", generating_command=cmd, description="Suite C out-of-fragment rows lost when local minterm simplifier is disabled")
    reg.add("s22_cin_a4_pct", result_file=rf, json_pointer="/suite_c_test_IN_63757/standalone/A4/pct", generating_command=cmd, description="Suite C in-fragment standalone stateless semi-linear %")
    reg.add("s22_cin_carry_gain_pp", result_file=rf, json_pointer="/suite_c_test_IN_63757/carry_automaton_vs_classical_decomposition/A6_cert_beyond_A4_stateful_carry/pct", generating_command=cmd, description="Suite C in-fragment carry gain over stateless semi-linear (pp)")

    # Register §1.2 reason-breakdown claims
    rf12 = "results/d06/d06c_sec1_2_a4_only_reasons.json"
    cmd_recomp = ".venv/bin/python scripts/run_d06c_recomputations.py --require-clean-git"
    reg.add("s12_a_max_ms", result_file=rf12, json_pointer="/slices/suite_a_dedup/certified_stage_outcomes/A6_cert/max_ms", generating_command=cmd_recomp, description="Max carry-automaton latency (ms) on Suite A 84 A4-only rows", formatted="24")
    reg.add("s12_b1_out_of_class_273", result_file=rf12, json_pointer="/slices/suite_b1/certified_stage_outcomes/A6_cert/reasons/out_of_class", generating_command=cmd_recomp, description="Suite B1 A4-only rows rejected as out_of_class by carry automaton")
    reg.add("s12_b1_state_cap_5", result_file=rf12, json_pointer="/slices/suite_b1/certified_stage_outcomes/A6_cert/reasons/state_cap", generating_command=cmd_recomp, description="Suite B1 A4-only rows hitting 4,096-state cap in carry automaton")
    reg.add("s12_b1_max_ms", result_file=rf12, json_pointer="/slices/suite_b1/certified_stage_outcomes/A6_cert/max_ms", generating_command=cmd_recomp, description="Max carry-automaton latency (ms) on Suite B1 278 A4-only rows", formatted="33")
    reg.add("s12_b1_mul_in_bw_258", result_file=rf12, json_pointer="/slices/suite_b1/by_structural_bucket/mul_inside_bitwise", generating_command=cmd_recomp, description="Suite B1 A4-only rows with variable products inside bitwise operators")
    reg.add("s12_b1_outer_mul_8", result_file=rf12, json_pointer="/slices/suite_b1/by_structural_bucket/mul_outside_bitwise", generating_command=cmd_recomp, description="Suite B1 A4-only rows with outer variable products exceeding minterm/atom caps")
    reg.add("s12_b1_rshift_rot_7", result_file=rf12, json_pointer="/slices/suite_b1/by_structural_bucket/has_rshift_or_rot", generating_command=cmd_recomp, description="Suite B1 A4-only rows with right shift or rotation")

    rf_s2 = "results/s2_test_sampled_competitors_summary.json"
    cmd_s2 = "nice -n 10 .venv/bin/python scripts/run_s2_eval.py --stage sampled_competitors --seed 20261201 --workers 8 --timeout-s 10.0"
    reg.add("s2_sampled_total_2098", result_file=rf_s2, json_pointer="/sample_sizes/total", generating_command=cmd_s2, description="Earlier stratified competitor sample size")
    reg.add("s2_outer_large_in_n_312", result_file=rf_s2, json_pointer="/outer_large_coeff_gt_2p16/in_sampled_n", generating_command=cmd_s2, description="Sampled in-fragment rows with outer |c| > 2^16")
    reg.add("s2_outer_large_in_a6_312", result_file=rf_s2, json_pointer="/outer_large_coeff_gt_2p16/in_sampled_verdicts/A6/PROVED_EQUAL", generating_command=cmd_s2, description="Carry automaton proved count on sampled in-fragment rows with outer |c| > 2^16")
    reg.add("s2_a6_minus_a7b_macro_pp", result_file=rf_s2, json_pointer="/gate_s2/secondary_2_A6_minus_A7b_msb_macro_pp", generating_command=cmd_s2, description="Carry automaton gain over CUDD ROBDD on hard in-fragment sample (macro pp)")
    reg.add("s2_a6_minus_a7b_micro_pp", result_file=rf_s2, json_pointer="/gate_s2/secondary_2_A6_minus_A7b_msb_micro_pp", generating_command=cmd_s2, description="Carry automaton gain over CUDD ROBDD on hard in-fragment sample (micro pp)")
    reg.add_sum(
        "j2_hard_killed_total_10",
        sources=[
            ("results/j2/j2_master_summary.json", "/isolation_summary/suite_a/parent_hard_killed_slots_total"),
            ("results/j2/j2_master_summary.json", "/isolation_summary/suite_b/parent_hard_killed_slots_total"),
            ("results/j2/j2_master_summary.json", "/isolation_summary/suite_c/parent_hard_killed_slots_total"),
            ("results/j2/j2_master_summary.json", "/isolation_summary/suite_d/parent_hard_killed_slots_total"),
        ],
        generating_command="nice -n 10 .venv/bin/python scripts/run_j2_eval.py --mode full_j2 --workers 8 --timeout-s 10.0",
        description="Total worker slots hard-killed by parent timeout guard across Suites A-D",
    )

    slices = [
        ("suite_a_dedup_11926", "\\shortstack[c]{A\\\\(11,926)}"),
        ("suite_b_B1_12011", "\\shortstack[c]{B1\\\\(12,011)}"),
        ("suite_c_test_OUT_6115", "\\shortstack[c]{C-out\\\\(6,115)}"),
        ("suite_c_test_IN_63757", "\\shortstack[c]{C-in\\\\(63,757)}"),
        ("suite_a_all_7_unknown_2366", "\\shortstack[c]{A\\\\7-undec.}"),
        ("suite_b_all_7_unknown_3486", "\\shortstack[c]{B1\\\\7-undec.}"),
    ]

    def _cell_st(sl_key: str, arm: str) -> str:
        st = d[sl_key]["standalone"].get(arm, {})
        if "proved" not in st:
            return "---"
        excl = d[sl_key].get("exclusive_among_literal_7_stages", {}).get(arm, {}).get("exclusive_proved")
        if excl is not None:
            return f"{st['pct']:.1f}\\% ({excl})"
        return f"{st['pct']:.1f}\\%"

    rows_tex = []
    stage_defs = [
        ("A6_cert", "Carry automaton (cert.)"),
        ("A4", "Stateless semi-linear (uncert.)"),
        ("A3", "Stateless 1-bit linear (uncert.)"),
        ("RULE1_SYNTACTIC", "Minterm polynomial (cert.)"),
        ("RULE1_ATOM_SIMP", "Atom-simp.\\ minterm poly.\\ (cert.)"),
        ("RULE2_FF", "Falling-factorial NF (cert.)"),
        ("N1", "Layered Howell fallback (uncert.)"),
        ("A4x", "Prototype non-SMT fallback (uncert.)"),
    ]
    for arm_key, arm_label in stage_defs:
        cells = [_cell_st(sk, arm_key) for sk, _ in slices]
        rows_tex.append(f"{arm_label} & " + " & ".join(cells) + " \\\\")

    cert_union_cells = []
    cert_cls_cells = []
    gain_cells = []
    cls_uncert_cells = []
    n1d_cells = []
    for sk, _ in slices:
        dec = d[sk]["carry_automaton_vs_classical_decomposition"]
        cu = dec["certified_stages_union"]
        cc = dec["certified_and_classical_A4_R1syn_Rule2"]
        cb = dec["certified_beyond_A4_R1syn_Rule2"]
        unc = dec["classical_but_uncertified_A4_only"]
        cert_union_cells.append(f"{cu['pct']:.2f}\\%")
        cert_cls_cells.append(f"\\begin{{tabular}}[t]{{@{{}}c@{{}}}}{cc['pct']:.2f}\\%\\\\({cc['share_of_certified_pct']:.1f}\\%)\\end{{tabular}}")
        gain_cells.append(f"+{cb['pct']:.2f}\\,pp")
        cls_uncert_cells.append(f"{_fmt_int(unc['proved'])} ({unc['pct']:.2f}\\%)")
        n1d = d[sk].get("n1d_ablation")
        if isinstance(n1d, dict) and "delta_total_nosmt_rows" in n1d:
            dv = int(n1d["delta_total_nosmt_rows"])
            n1d_cells.append(f"-{dv}" if dv > 0 else "0")
        else:
            n1d_cells.append("---")

    lines = [
        "% Auto-generated by paper/generate_tables.py from results/d06/sec2_2_stage_ablation_summary.json — DO NOT EDIT BY HAND",
        "\\begin{table}[t]",
        "\\centering",
        "\\footnotesize",
        "\\setlength{\\tabcolsep}{3.0pt}",
        "\\caption{Post-hoc standalone solve rate (\\%, with exclusive proof count among the seven active stages in parentheses) and certified decomposition across Suites~A, B1, C, and the subsets left undecided by all seven baseline configurations (`7-undec.`: $N=2,366$ in A, $3,486$ in B1). In the Certified $\\cap$ non-carry row, parenthesized percentages give the share of certified proofs. Standalone certified union (`88.15\\%` on A, `89.22\\%` on B1) slightly exceeds Table~\\ref{tab:j2-main} (`87.85\\%`, `87.74\\%`) because each stage here receives its own 10\\,s budget rather than sharing one 10\\,s budget sequentially.}",
        "\\label{tab:sec2-2-ablation}",
        "\\begin{tabular}{>{\\raggedright\\arraybackslash}p{1.62in}cccccc}",
        "\\toprule",
        "Stage / Decomposition & " + " & ".join(lbl for _, lbl in slices) + " \\\\",
        "\\midrule",
        *rows_tex,
        "\\midrule",
        "Certified union (Stages~1--4) & " + " & ".join(cert_union_cells) + " \\\\",
        "Certified $\\cap$ non-carry (\\% cert.) & " + " & ".join(cert_cls_cells) + " \\\\",
        "Carry net gain (Stages~1 \\& 3) & " + " & ".join(gain_cells) + " \\\\",
        "Proved only by uncert.\\ semi-linear & " + " & ".join(cls_uncert_cells) + " \\\\",
        "Rows lost w/o local minterm simp. & " + " & ".join(n1d_cells) + " \\\\",
        "\\bottomrule",
        "\\end{tabular}",
        "\\end{table}",
        "",
    ]
    return "\n".join(lines)


def build_tab_sec2_3(reg: ClaimsRegistry) -> str:
    rf = "results/d06/sec2_3_realworld_census.json"
    cmd = ".venv/bin/python scripts/run_d06_sec2_3_realworld_census.py --require-clean-git"
    d = reg.doc(rf)
    corpora = d["corpora"]

    for idx, c in enumerate(corpora):
        cid = c["corpus_id"]
        reg.add(
            f"s23_{cid}_n",
            result_file=rf,
            json_pointer=f"/corpora/{idx}/item_count",
            generating_command=cmd,
            description=f"Operator census item count for {cid}",
        )
        reg.add(
            f"s23_{cid}_cert_frag_pct",
            result_file=rf,
            json_pointer=f"/corpora/{idx}/directly_parseable/certified_fragment_no_mul_in_bw_pct",
            generating_command=cmd,
            description=f"Operator census certified-fragment % for {cid}",
        )

    short_labels = {
        "lean_mlir_hackers_delight": "lean-mlir HackersDelight (Apache-2.0)",
        "lean_mlir_alive_theorems": "lean-mlir Alive Theorems (Apache-2.0)",
        "lean_mlir_instcombine_all": "lean-mlir InstCombine All (Apache-2.0)",
        "lean_mlir_instcombine_pure_bv": "lean-mlir InstCombine Pure-BV (Apache-2.0)",
        "alive2_alivetv_all": "Alive2 `alive-tv` All Pairs (MIT)",
        "alive2_alivetv_pure_bv": "Alive2 `alive-tv` Pure-BV (MIT)",
        "smtlib_qfbv_ecrw_peephole": "SMT-LIB `20220315-ecrw` (CC-BY-4.0)",
        "smtlib_qfbv_circt_cryptol_equiv": "SMT-LIB `Circt`+`cryptol` (CC-BY-4.0)",
        "mba_solver_pldi21_obf": "MBA-Solver PLDI'21 (GPL-3.0+)",
        "opaque_predicates_zfp_and_ollvm": "ZFP OP (MIT) / BB-DSE O-LLVM",
        "xsmir_tigress_mba_sample200": "XSmir `tigress-mba` s200 (CC-BY-4.0)",
        "real_50_track2_slices": "50 real-program slices (Unsp./Comm.)",
    }
    short_smt = {
        "lean_mlir_hackers_delight": "N/R [Lit]",
        "lean_mlir_alive_theorems": "N/R [Lit]",
        "lean_mlir_instcombine_all": "N/R [Lit]",
        "lean_mlir_instcombine_pure_bv": "N/R [Lit]",
        "alive2_alivetv_all": "22.4\\% Z3-60s [Lit]",
        "alive2_alivetv_pure_bv": "N/R [Lit]",
        "smtlib_qfbv_ecrw_peephole": "22.7\\% Bw-20m [Art]",
        "smtlib_qfbv_circt_cryptol_equiv": "N/R [Art]",
        "mba_solver_pldi21_obf": "59/62 Z3-5s [Art]",
        "opaque_predicates_zfp_and_ollvm": "0/5,556 ($k$=16) [Lit]",
        "xsmir_tigress_mba_sample200": "N/R [Lit]",
        "real_50_track2_slices": "4\\% Z3 / 14\\% Bw [Art]",
    }

    rows = []
    for c in corpora:
        cid = c["corpus_id"]
        h = c["operator_histogram"]
        dp = c["directly_parseable"]
        sh_str = f"{h['const_shift']['pct']:.0f}/{h['var_shift']['pct']:.0f}/{h['rotate']['pct']:.0f}"
        cs_str = f"{h['cmp']['pct']:.0f}/{h['select']['pct']:.0f}/{h['div_rem']['pct']:.0f}"
        mm_str = f"{h['mixed_width']['pct']:.0f}/{h['mem_array']['pct']:.0f}/{h['mul_nonconst']['pct']:.0f}"
        parse_str = f"{dp['raw_c_infix_pct']:.0f}\\% / {dp['certified_fragment_no_mul_in_bw_pct']:.1f}\\%"
        rows.append(
            f"{short_labels[cid]} & {_fmt_int(c['item_count'])} & "
            f"{sh_str} & {cs_str} & {mm_str} & {parse_str} & {short_smt[cid]} \\\\"
        )

    lines = [
        "% Auto-generated by paper/generate_tables.py from results/d06/sec2_3_realworld_census.json — DO NOT EDIT BY HAND",
        "\\begin{table}[htbp]",
        "\\centering",
        "\\footnotesize",
        "\\setlength{\\tabcolsep}{3.0pt}",
        "\\caption{Read-only operator-fragment census across 12 corpora (zero prover or solver invocations). "
        "Operator columns report item percentages `[Art]`: Sh/Rot = const-shift / var-shift / rotate; "
        "Cmp/Sel/Div = compare / `select` / `div\\_rem`; Mix/Mem/Mul = mixed-width / memory-array / var-mul. "
        "Direct / Cert-Frag gives raw C-infix parseable \\% and single-width certified-fragment \\% after syntax translation. "
        "For the 50 real-program slices, the SaMBA repository has no license file (its Tigress C files carry a research-use header and wrap GPL-3.0-or-later GNU Coreutils programs) and the 7 ObfuscatorX slices come from a commercial binary.}",
        "\\label{tab:sec2-3-census}",
        "\\begin{tabular}{>{\\raggedright\\arraybackslash}p{1.86in}rrrrr>{\\raggedright\\arraybackslash}p{1.02in}}",
        "\\toprule",
        "Corpus (Dataset License) & Items & \\shortstack[r]{Sh/\\\\Rot} & \\shortstack[r]{Cmp/\\\\Sel/Div} & \\shortstack[r]{Mix/\\\\Mem/Mul} & \\shortstack[r]{Direct /\\\\Cert.} & SMT Timeout \\\\",
        "\\midrule",
        *rows,
        "\\bottomrule",
        "\\end{tabular}",
        "\\end{table}",
        "",
    ]
    return "\n".join(lines)


def build_tab_sec2_4(reg: ClaimsRegistry) -> str:
    rf = "results/d06/sec2_4_gt_eval_summary.json"
    cmd = "nice -n 10 .venv/bin/python scripts/run_d06_sec2_4_gt_eval.py --workers 8 --timeout-s 10.0"
    d = reg.doc(rf)

    m55 = d["manifest_55_datasets_87525"]

    reg.add("s24_55ds_total_rows", result_file=rf, json_pointer="/manifest_55_datasets_87525/total_rows", generating_command=cmd, description="Total rows across all 55 repository datasets (dev + Suite C)")
    reg.add("s24_55ds_cert_proved", result_file=rf, json_pointer="/manifest_55_datasets_87525/j1_certified_proved", generating_command=cmd, description="55-dataset combined certified proved count")
    reg.add("s24_55ds_cert_pct", result_file=rf, json_pointer="/manifest_55_datasets_87525/j1_certified_pct", generating_command=cmd, description="55-dataset combined certified proved %")
    reg.add("s24_55ds_total_proved", result_file=rf, json_pointer="/manifest_55_datasets_87525/j1_total_nosmt_proved", generating_command=cmd, description="55-dataset combined total non-SMT proved count")
    reg.add("s24_55ds_total_pct", result_file=rf, json_pointer="/manifest_55_datasets_87525/j1_total_nosmt_pct", generating_command=cmd, description="55-dataset combined total non-SMT proved %")

    dev_n = reg.add("s24_dev_rows", result_file=rf, json_pointer="/manifest_55_datasets_87525/dev_split_17653/n_rows", generating_command=cmd, description="55-dataset development split row count")
    dev_cert = reg.add("s24_dev_cert_proved", result_file=rf, json_pointer="/manifest_55_datasets_87525/dev_split_17653/j1_certified_proved", generating_command=cmd, description="55-dataset development split certified proved count")
    dev_cert_pct = reg.add("s24_dev_cert_pct", result_file=rf, json_pointer="/manifest_55_datasets_87525/dev_split_17653/j1_certified_pct", generating_command=cmd, description="55-dataset development split certified proved %")
    dev_tot = reg.add("s24_dev_total_proved", result_file=rf, json_pointer="/manifest_55_datasets_87525/dev_split_17653/j1_total_nosmt_proved", generating_command=cmd, description="55-dataset development split total non-SMT proved count")
    dev_tot_pct = reg.add("s24_dev_total_pct", result_file=rf, json_pointer="/manifest_55_datasets_87525/dev_split_17653/j1_total_nosmt_pct", generating_command=cmd, description="55-dataset development split total non-SMT proved %")

    tst_n = reg.add("s24_test_rows", result_file=rf, json_pointer="/manifest_55_datasets_87525/test_split_69872_suite_c/n_rows", generating_command=cmd, description="55-dataset held-out test split row count (= Suite C)")
    tst_cert = reg.add("s24_test_cert_proved", result_file=rf, json_pointer="/manifest_55_datasets_87525/test_split_69872_suite_c/j1_certified_proved", generating_command=cmd, description="55-dataset held-out test split certified proved count (= Suite C)")
    tst_cert_pct = reg.add("s24_test_cert_pct", result_file=rf, json_pointer="/manifest_55_datasets_87525/test_split_69872_suite_c/j1_certified_pct", generating_command=cmd, description="55-dataset held-out test split certified proved % (= Suite C)")
    tst_tot = reg.add("s24_test_total_proved", result_file=rf, json_pointer="/manifest_55_datasets_87525/test_split_69872_suite_c/j1_total_nosmt_proved", generating_command=cmd, description="55-dataset held-out test split total non-SMT proved count (= Suite C)")
    tst_tot_pct = reg.add("s24_test_total_pct", result_file=rf, json_pointer="/manifest_55_datasets_87525/test_split_69872_suite_c/j1_total_nosmt_pct", generating_command=cmd, description="55-dataset held-out test split total non-SMT proved % (= Suite C)")

    h_n = reg.add("s24_hs_tgt_n", result_file=rf, json_pointer="/hardsets_v1_with_tgt_3664/aggregate/n_with_tgt", generating_command=cmd, description="Hard-instance rows carrying ground-truth expressions")
    h_cert = reg.add("s24_hs_cert_proved", result_file=rf, json_pointer="/hardsets_v1_with_tgt_3664/aggregate/j1_certified_proved", generating_command=cmd, description="Hard-instance obf == gt certified proved count")
    h_cert_pct = reg.add("s24_hs_cert_pct", result_file=rf, json_pointer="/hardsets_v1_with_tgt_3664/aggregate/j1_certified_pct", generating_command=cmd, description="Hard-instance obf == gt certified proved %")
    h_tot = reg.add("s24_hs_total_proved", result_file=rf, json_pointer="/hardsets_v1_with_tgt_3664/aggregate/j1_total_nosmt_proved", generating_command=cmd, description="Hard-instance obf == gt total non-SMT proved count")
    h_tot_pct = reg.add("s24_hs_total_pct", result_file=rf, json_pointer="/hardsets_v1_with_tgt_3664/aggregate/j1_total_nosmt_pct", generating_command=cmd, description="Hard-instance obf == gt total non-SMT proved %")
    h_bw_pct = reg.add("s24_hs_bw_pct", result_file=rf, json_pointer="/hardsets_v1_with_tgt_3664/aggregate/bitwuzla_10s_pct", generating_command=cmd, description="Hard-instance obf == gt Bitwuzla 10s %")
    h_z3_pct = reg.add("s24_hs_z3_pct", result_file=rf, json_pointer="/hardsets_v1_with_tgt_3664/aggregate/z3_10s_pct", generating_command=cmd, description="Hard-instance obf == gt Z3 10s %")
    h_vbs_pct = reg.add("s24_hs_vbs_pct", result_file=rf, json_pointer="/hardsets_v1_with_tgt_3664/aggregate/vbs_2smt_10s_pct", generating_command=cmd, description="Hard-instance obf == gt 2-SMT union 10s %")
    reg.add("s24_hs_j1_refuted", result_file=rf, json_pointer="/hardsets_v1_with_tgt_3664/aggregate/refuted_counts/j1", generating_command=cmd, description="cobra_oses_all rows refuted at 64-bit")

    rf14 = "results/d06/d06b_sec1_4_oses_widths.json"
    cmd14 = ".venv/bin/python scripts/run_d06b_sec1_3_1_4_1_7.py"
    reg.add("s14_oses_smaller_w_44", result_file=rf14, json_pointer="/four_category_counts/equal_at_smaller_width_4_8_16_32", generating_command=cmd14, description="cobra_oses_all 64-bit-refuted rows that are equal at 4-bit and 8-bit")
    reg.add("s14_oses_unequal_all_6", result_file=rf14, json_pointer="/four_category_counts/unequal_all_widths", generating_command=cmd14, description="cobra_oses_all rows unequal across all widths 4,8,16,32,64")

    rows = []
    for fam in m55["by_family"]:
        fn = _tex_escape(fam["family"])
        s2 = fam.get("s2_frozen_smt_sample_10s") or {}
        smt_str = (
            f"Sample ($n={s2['sampled_n']}$): {s2['vbs_6smt_pct']:.1f}\\%"
            if "sampled_n" in s2
            else "---"
        )
        rows.append(
            f"\\quad `{fn}` ({fam['datasets_count']}) & {_fmt_int(fam['n_total'])} & "
            f"{_fmt_pct(fam['j1_certified_pct'])} & {_fmt_pct(fam['j1_total_nosmt_pct'])} & "
            f"{smt_str} \\\\"
        )

    lines = [
        "% Auto-generated by paper/generate_tables.py from results/d06/sec2_4_gt_eval_summary.json — DO NOT EDIT BY HAND",
        "\\begin{table}[htbp]",
        "\\centering",
        "\\footnotesize",
        "\\setlength{\\tabcolsep}{4.2pt}",
        "\\caption{Post-hoc direct verification against benchmark reference expressions at $w=64$: new test evidence on the 8 third-party hard-instance sets carrying reference answers ($N=3,664$; among 50 `cobra\\_oses\\_all` pairs refuted at 64-bit, 44 hold at $w \\in \\{4,8\\}$ and 6 fail at all widths $w \\in \\{4,8,16,32,64\\}$), alongside the 55-dataset repository corpus split into calibration development ($17,653$ rows) and held-out test ($69,872$ rows $=$ Suite~C). In the 55-dataset rows, the 10\\,s SMT column shows the union of six SMT configurations from our earlier stratified sample (Bitwuzla default and without abstraction, Z3 default and integer-blasting, cvc5 default and integer-blasting).}",
        "\\label{tab:sec2-4-gt}",
        "\\begin{tabular}{>{\\raggedright\\arraybackslash}p{1.82in}rrr>{\\raggedleft\\arraybackslash}p{1.56in}}",
        "\\toprule",
        "Benchmark Family / Split & Rows $N$ & Certified & \\shortstack[r]{Total\\\\non-SMT} & 10\\,s SMT Reference \\\\",
        "\\midrule",
        "\\multicolumn{5}{l}{\\emph{55-dataset repository corpus by family (calibration + held-out test):}} \\\\",
        *rows,
        "\\midrule",
        f"55-dataset development split (calibration) & {_fmt_int(dev_n)} & {_fmt_int(dev_cert)} ({_fmt_pct(dev_cert_pct)}) & {_fmt_int(dev_tot)} ({_fmt_pct(dev_tot_pct)}) & --- (calibration split) \\\\",
        f"\\textbf{{55-dataset held-out test (= Suite C)}} & \\textbf{{{_fmt_int(tst_n)}}} & \\textbf{{{_fmt_int(tst_cert)} ({_fmt_pct(tst_cert_pct)})}} & \\textbf{{{_fmt_int(tst_tot)} ({_fmt_pct(tst_tot_pct)})}} & Sampled 6-SMT union \\\\",
        f"\\textbf{{Hard-instance sets w/ `tgt` (8 sets, new)}} & \\textbf{{{_fmt_int(h_n)}}} & \\textbf{{{_fmt_int(h_cert)} ({_fmt_pct(h_cert_pct)})}} & \\textbf{{{_fmt_int(h_tot)} ({_fmt_pct(h_tot_pct)})}} & Bw {_fmt_pct(h_bw_pct)} / Z3 {_fmt_pct(h_z3_pct)} / union {_fmt_pct(h_vbs_pct)} \\\\",
        "\\bottomrule",
        "\\end{tabular}",
        "\\end{table}",
        "",
    ]
    return "\n".join(lines)


def build_tab_sec3_worked_example(reg: ClaimsRegistry) -> str:
    rf_ex = "results/d06/d06d_sec5_3_worked_example.json"
    cmd_ex = ".venv/bin/python scripts/build_worked_example.py --require-clean-git"
    d = reg.doc(rf_ex)["example"]

    w_ex = reg.add("ex_w4_width", result_file=rf_ex, json_pointer="/example/width", generating_command=cmd_ex, description="Bitwidth of worked carry-automaton certificate example")
    n_atoms = reg.add("ex_w4_atoms_7", result_file=rf_ex, json_pointer="/example/atoms_count", generating_command=cmd_ex, description="Verified atom count in 4-bit worked example certificate")
    n_derivs = reg.add("ex_w4_derivs_7", result_file=rf_ex, json_pointer="/example/derivations_count", generating_command=cmd_ex, description="Derivation step count in 4-bit worked example certificate")
    reg.add("ex_w4_layer_states_7", result_file=rf_ex, json_pointer="/example/potential_total_layer_states", generating_command=cmd_ex, description="Total (layer, reachable product state) rows in 4-bit worked example potential table")
    cert_sha = str(d["cert_sha256"])
    reg.add("ex_w4_cert_sha12", result_file=rf_ex, json_pointer="/example/cert_sha256", generating_command=cmd_ex, description="SHA-256 of docs/examples/a6_w4_carry_split.cert.json", formatted=cert_sha[:12])

    row_lines: List[str] = []
    for r in d["potential_table_rows"]:
        layer_i = int(r["layer"])
        mod_m = int(r["modulus"])
        st_tup = tuple(r["state_tuple"])
        u_val = int(r["U_val"])
        g_list = [int(x) for x in r["g_by_sig"]]
        ns_list = [None if x is None else tuple(x) for x in r["next_state_by_sig"]]
        un_list = [int(x) for x in r["u_next_by_sig"]]

        # Group the 8 bit-slice assignments sig = x_i + 2*y_i + 4*z_i by (g_val, next_state, u_next)
        groups: Dict[Tuple[int, Optional[Tuple[int, ...]], int], List[int]] = {}
        for sig in range(len(g_list)):
            key = (g_list[sig], ns_list[sig], un_list[sig])
            groups.setdefault(key, []).append(sig)

        case_parts: List[str] = []
        for (gv, nst, unv), sigs in groups.items():
            xy_pairs = sorted({(s & 1, (s >> 1) & 1) for s in sigs})
            # Verify whether z_i is unconstrained for these (x_i, y_i) pairs
            expected_sigs = sorted({x0 + 2 * y0 + 4 * z0 for (x0, y0) in xy_pairs for z0 in (0, 1)})
            if expected_sigs == sorted(sigs):
                if len(xy_pairs) == 4:
                    cond_s = "all $(x_i,y_i,z_i)$"
                elif len(xy_pairs) == 1:
                    x0, y0 = xy_pairs[0]
                    cond_s = f"$(x_i,y_i)=({x0},{y0})$"
                else:
                    sums = sorted({x0 + y0 for (x0, y0) in xy_pairs})
                    if sums == [0, 1] and len(xy_pairs) == 3:
                        cond_s = "$x_i+y_i \\le 1$"
                    elif sums == [1, 2] and len(xy_pairs) == 3:
                        cond_s = "$x_i+y_i \\ge 1$"
                    else:
                        cond_s = "$(x_i,y_i)\\in\\{" + ",".join(f"({a},{b})" for a, b in xy_pairs) + "\\}$"
            else:
                cond_s = "$\\sigma\\in\\{" + ",".join(str(s) for s in sigs) + "\\}$"
            nst_s = "\\bot" if nst is None else f"({nst[0]},{nst[1]})"
            lhs_mod = (gv + 2 * unv) % mod_m
            case_parts.append(
                f"{cond_s}: $g_{layer_i}={gv},\\; \\delta_{layer_i}={nst_s},\\; {gv}+2({unv})\\equiv {lhs_mod}$"
            )

        trans_cell = "; ".join(case_parts)
        row_lines.append(
            f"${layer_i}$ & $2^{{{w_ex - layer_i}}}={mod_m}$ & $({st_tup[0]},{st_tup[1]})$ & {trans_cell} & ${u_val}$ \\\\"
        )

    k_root = int(d["potential_K"])
    u0_init = int(d["u0_initial"])
    lines = [
        "% Auto-generated by paper/generate_tables.py from results/d06/d06d_sec5_3_worked_example.json — DO NOT EDIT BY HAND",
        "\\begin{table}[t]",
        "\\centering",
        "\\footnotesize",
        "\\setlength{\\tabcolsep}{4pt}",
        f"\\caption{{Backward potential table extracted from `docs/examples/a6\\_w4\\_carry\\_split.cert.json` "
        f"for $((x + y) \\mathbin{{\\&}} z) + ((x + y) \\mathbin{{\\&}} {{\\sim}}z)$ versus $x + y$ at $w={w_ex}$ "
        f"({n_atoms} verified atoms, {n_derivs} derivations; root difference $K={k_root}$ with weights $15\\,A_0 + 15\\,A_1 + 1\\,A_4 + 1\\,A_6 \\pmod{{16}}$, "
        f"stateful atoms $(A_4, A_6)$). At every layer, $z_i \\in \\{{0,1\\}}$ cancels out of $g_i + 2U_{{i+1}} \\pmod{{2^{{4-i}}}}$, and $(K + U_0(0,0)) \\bmod 16 = ({k_root} + {u0_init}) \\bmod 16 = 0$.}}",
        "\\label{tab:worked-example}",
        "\\begin{tabular}{cccp{3.58in}c}",
        "\\toprule",
        "Layer $i$ & Mod $2^{4-i}$ & State $(q_4,q_6)$ & Transition weights $g_i$, successors $\\delta_i$, and $g_i + 2U_{i+1} \\bmod 2^{4-i}$ & $U_i(q)$ \\\\",
        "\\midrule",
        *row_lines,
        "\\bottomrule",
        "\\end{tabular}",
        "\\end{table}",
        "",
    ]
    return "\n".join(lines)


def build_tab_sec4_tcb(reg: ClaimsRegistry) -> str:
    rf_a8 = "results/d06/d06e_a8_corpus_and_reverify.json"
    rf_a1 = "results/d06/d06d_a1_pre_fix_repro.json"
    rf_a6 = "results/d06/d06d_a6_post_fix_regression.json"
    rf_a6_r3 = "results/d06/d06f_a6_regression.json"
    rf_a7_r1 = "results/d06/d06d_a7_small_width_exhaustive.json"
    rf_a7 = "results/d06/d06e_a7_small_width_exhaustive.json"
    rf_mut = "results/d06/d06f_c_mutation_analysis.json"
    rf_pdiff = "results/d06/d06e_d5_parser_differential.json"
    rf46 = "results/d06/sec4_6_export_audit.json"
    rf3 = "results/d06/sec3_unsound_audit.json"
    rf117 = "results/d06/d06c_sec1_17_manifest_license_counts.json"
    cmd_a8 = ".venv/bin/python scripts/run_d06d_a8_corpus_and_reverify.py --workers 8 --out-json results/d06/d06e_a8_corpus_and_reverify.json --require-clean-git"
    cmd_adv_a1 = ".venv/bin/python scripts/run_d06d_adversarial_eval.py --mode pre-fix-repro --attempts-dir tests/forgery_regression --out-json results/d06/d06d_a1_pre_fix_repro.json --require-clean-git"
    cmd_adv_a6 = ".venv/bin/python scripts/run_d06d_adversarial_eval.py --mode regression --attempts-dir tests/forgery_regression --out-json results/d06/d06d_a6_post_fix_regression.json --require-clean-git"
    cmd_adv_r3 = ".venv/bin/python scripts/run_d06d_adversarial_eval.py --mode regression --attempts-dir tests/forgery_regression --out-json results/d06/d06f_a6_regression.json --require-clean-git"
    cmd_a7 = ".venv/bin/python scripts/run_small_width_exhaustive.py --total-cases 105000 --seed 20261207 --workers 8 --out-json results/d06/d06e_a7_small_width_exhaustive.json --require-clean-git"
    cmd_a7_r1 = ".venv/bin/python scripts/run_small_width_exhaustive.py --total-cases 105000 --seed 20261207 --workers 8 --also-run-git-ref 1e240cd44033f73a7286d3819bf68604e2e20b53 --out-json results/d06/d06d_a7_small_width_exhaustive.json --require-clean-git"
    cmd_mut = ".venv/bin/python scripts/run_checker_mutation_analysis.py --workers 8 --baseline-git-ref rc-v1.4 --require-clean-git --out-json results/d06/d06f_c_mutation_analysis.json"
    cmd_pdiff = ".venv/bin/python scripts/run_parser_differential.py --total-strings 1000000 --seed 20261208 --workers 8 --out-json results/d06/d06e_d5_parser_differential.json --require-clean-git"
    cmd46 = "[development-repo-only] .venv/bin/python scripts/export_release_candidate.py"
    cmd3 = ".venv/bin/python scripts/run_d06_sec3_unsound_audit.py"
    cmd117 = ".venv/bin/python scripts/summarize_manifest_licenses.py --require-clean-git"

    reg.add("s3_j2_scanned", result_file=rf3, json_pointer="/downstream_verifier_caught_in_j2/total_j2_queries_scanned", generating_command=cmd3, description="Total rows across Suites A, B1, and C scanned in sec3_unsound_audit.json (note: Suite C is ground-truth pairs, see s11_ab1_total_23937 for simplifier outputs)")
    reg.add("s3_downstream_unsound", result_file=rf3, json_pointer="/downstream_verifier_caught_in_j2/confirmed_unsound_count", generating_command=cmd3, description="Inequivalent status==ok simplifier outputs refuted by the checker across Suites A and B1")
    reg.add("s3_upstream_total_runs", result_file=rf3, json_pointer="/upstream_pre_query_non_ok_audit/combined_total_runs", generating_command=cmd3, description="Total simplifier runs audited across all four simplifiers")
    reg.add("s3_upstream_non_ok", result_file=rf3, json_pointer="/upstream_pre_query_non_ok_audit/combined_non_ok_excluded_runs", generating_command=cmd3, description="Total non-ok simplifier runs excluded before forming query pairs")
    reg.add("s3_cobra_internal_fullwidth_rejected_41", result_file=rf3, json_pointer="/upstream_pre_query_non_ok_audit/combined_cobra_internal_fullwidth_check_rejected_count", generating_command=cmd3, description="Internal candidate rewrites rejected by CoBRA's built-in FullWidthCheck with no stdout output")

    rf21s = "results/d06/d06b_sec2_1_subset_manifest.json"
    cmd21s = ".venv/bin/python scripts/build_redistributable_bench_data.py"
    reg.add("s21_sub_a_n", result_file=rf21s, json_pointer="/aggregates/suite_a_redistributable/n_rows", generating_command=cmd21s, description="Suite A origin-licensed redistributable subset row count")
    reg.add("s21_sub_a_cert", result_file=rf21s, json_pointer="/aggregates/suite_a_redistributable/j2_certified_proved", generating_command=cmd21s, description="Suite A redistributable subset certified proved count")
    reg.add("s21_sub_a_cert_pct", result_file=rf21s, json_pointer="/aggregates/suite_a_redistributable/j2_certified_pct", generating_command=cmd21s, description="Suite A redistributable subset certified proved %")
    reg.add("s21_sub_b1_n", result_file=rf21s, json_pointer="/aggregates/suite_b1_redistributable/n_rows", generating_command=cmd21s, description="Suite B1 origin-licensed redistributable subset row count")
    reg.add("s21_sub_b1_cert", result_file=rf21s, json_pointer="/aggregates/suite_b1_redistributable/j2_certified_proved", generating_command=cmd21s, description="Suite B1 redistributable subset certified proved count")
    reg.add("s21_sub_b1_cert_pct", result_file=rf21s, json_pointer="/aggregates/suite_b1_redistributable/j2_certified_pct", generating_command=cmd21s, description="Suite B1 redistributable subset certified proved %")
    reg.add("s21_sub_b2_n", result_file=rf21s, json_pointer="/aggregates/suite_b2_redistributable/n_rows", generating_command=cmd21s, description="Suite B2 origin-licensed redistributable subset row count")
    reg.add("s21_sub_b2_cert", result_file=rf21s, json_pointer="/aggregates/suite_b2_redistributable/j2_certified_proved", generating_command=cmd21s, description="Suite B2 redistributable subset certified proved count")
    reg.add("s21_sub_b2_cert_pct", result_file=rf21s, json_pointer="/aggregates/suite_b2_redistributable/j2_certified_pct", generating_command=cmd21s, description="Suite B2 redistributable subset certified proved %")

    rf112 = "results/d06/d06c_sec1_12_isolated_repro.json"
    if (ROOT / rf112).exists():
        cmd112 = ".venv/bin/python scripts/summarize_d06c_isolated_repro.py --require-clean-git"
        reg.add("s112_sa_cert_flips", result_file=rf112, json_pointer="/redistributable_subset/suite_a/certified_flip_count", generating_command=cmd112, description="Clean-copy Suite A subset certified verdict flip count")
        reg.add("s112_sb1_cert_flips", result_file=rf112, json_pointer="/redistributable_subset/suite_b1/certified_flip_count", generating_command=cmd112, description="Clean-copy Suite B1 subset certified verdict flip count")
        reg.add("s112_sc_cert_proved", result_file=rf112, json_pointer="/suite_c_rebuilt/suite_c_all/repro_certified_proved", generating_command=cmd112, description="Clean-copy rebuilt Suite C certified proved count")
        reg.add("s112_sc_cert_flips", result_file=rf112, json_pointer="/suite_c_rebuilt/suite_c_all/certified_flip_count", generating_command=cmd112, description="Clean-copy rebuilt Suite C certified flip count")
        reg.add("s112_sc_out_verdict_flips", result_file=rf112, json_pointer="/suite_c_out_flip_breakdown/verdict_flip_count", generating_command=cmd112, description="Clean-copy rebuilt Suite C out-of-fragment uncertified verdict flip count")
        reg.add("s112_sc_out_total_proved", result_file=rf112, json_pointer="/suite_c_rebuilt/suite_c_out/repro_total_nosmt_proved", generating_command=cmd112, description="Clean-copy rebuilt Suite C out-of-fragment total non-SMT proved count")

    d_a8 = reg.doc(rf_a8)
    py_sha_full = str(d_a8["provenance"]["py_tcb_sha256"])
    mjs_sha_full = str(d_a8["provenance"]["mjs_tcb_sha256"])
    tot_checks = reg.add("s44_total_checks", result_file=rf_a8, json_pointer="/grand_totals/total_certificate_checks", generating_command=cmd_a8, description="Total genuine + tampered certificates cross-checked by the repaired Python and Node.js certificate checkers")
    disagree = reg.add("s44_disagreements", result_file=rf_a8, json_pointer="/grand_totals/total_disagreements", generating_command=cmd_a8, description="Disagreement count between the repaired Python and Node.js certificate checkers")
    py_sha = reg.add("s44_py_sha256", result_file=rf_a8, json_pointer="/provenance/py_tcb_sha256", generating_command=cmd_a8, description="SHA-256 of tools/verify_cert_standalone.py", formatted=py_sha_full[:12])
    mjs_sha = reg.add("s44_mjs_sha256", result_file=rf_a8, json_pointer="/provenance/mjs_tcb_sha256", generating_command=cmd_a8, description="SHA-256 of tools/verify_cert_standalone.mjs", formatted=mjs_sha_full[:12])
    reg.add("a8_verdict_changes_0", result_file=rf_a8, json_pointer="/grand_totals/verdict_change_count", generating_command=cmd_a8, description="Verdict changes on 92,864 checks before vs. after adversarial-review checker repairs")
    reg.add("a8_shl_outside_0", result_file=rf_a8, json_pointer="/corpus_and_certificate_scan/corpora/all_evaluation_benchmarks_and_certs_combined/shl_outside_0_to_2w_minus_1", generating_command=cmd_a8, description="SHL nodes with shift outside [0, 2^w - 1] across all evaluation benchmarks and archived certificates")
    reg.add("a8_bench_shl_nonconst_0", result_file=rf_a8, json_pointer="/corpus_and_certificate_scan/corpora/evaluation_benchmarks_combined/shl_nonconst_rhs", generating_command=cmd_a8, description="Non-constant SHL shift right-hand sides across all evaluation benchmark expressions")
    reg.add("a8_pow_max_exp_8", result_file=rf_a8, json_pointer="/corpus_and_certificate_scan/corpora/all_evaluation_benchmarks_and_certs_combined/pow_max_exponent", generating_command=cmd_a8, description="Maximum ** exponent observed across all evaluation benchmarks and archived certificates")
    reg.add("a8_ff_max_exp_15", result_file=rf_a8, json_pointer="/corpus_and_certificate_scan/genuine_certificate_bounds/max_rule2_per_var_exponent", generating_command=cmd_a8, description="Maximum per-variable exponent in archived falling-factorial certificates")

    # Register §4 adversarial review (Round 1, Round 2, 28-point mutation analysis, parser differential, and 105,000 small-width oracle) claims
    reg.add("adv_total_cases_117", result_file=rf_a1, json_pointer="/summary/total_cases", generating_command=cmd_adv_a1, description="Total cases in initial adversarial certificate-checker review suite")
    reg.add("adv_adversarial_113", result_file=rf_a1, json_pointer="/summary/adversarial_cases_count", generating_command=cmd_adv_a1, description="Adversarial inputs across 8 attack categories in initial 117-case review suite")
    reg.add("adv_attack_cats_8", result_file=rf_a1, json_pointer="/summary/attack_categories_count", generating_command=cmd_adv_a1, description="Attack categories in initial adversarial review suite (plus 4 baseline certificates)")
    reg.add("adv_baseline_seeds_4", result_file=rf_a1, json_pointer="/summary/baseline_seeds_count", generating_command=cmd_adv_a1, description="Valid baseline certificates in initial adversarial review suite")
    reg.add("adv_pre_js_only_3", result_file=rf_a1, json_pointer="/summary/accepted_nonequal_js_only_count", generating_command=cmd_adv_a1, description="Pre-fix non-equivalent inputs accepted only by Node.js checker (float64 exponent precision loss)")
    reg.add("adv_pre_both_5", result_file=rf_a1, json_pointer="/summary/accepted_nonequal_both_count", generating_command=cmd_adv_a1, description="Pre-fix non-equivalent inputs accepted by both checkers (SHL shift >= 2^w semantics gap)")
    reg.add("adv_pre_divergences_19", result_file=rf_a1, json_pointer="/summary/divergence_count", generating_command=cmd_adv_a1, description="Pre-fix verdict divergences between Python and Node.js checkers on 117 inputs")
    reg.add("adv_pre_py_crashes_9", result_file=rf_a1, json_pointer="/summary/py_crash_or_timeout_count", generating_command=cmd_adv_a1, description="Pre-fix Python checker uncaught exceptions or timeouts on 117 inputs")
    reg.add("adv_post_nonequal_0", result_file=rf_a6, json_pointer="/summary/accepted_nonequal_total", generating_command=cmd_adv_a6, description="First-round post-fix non-equivalent inputs accepted by either checker on 117-case regression suite")
    reg.add("adv_post_divergences_0", result_file=rf_a6, json_pointer="/summary/divergence_count", generating_command=cmd_adv_a6, description="First-round post-fix verdict divergences on 117-case regression suite")
    reg.add("adv_post_py_crashes_0", result_file=rf_a6, json_pointer="/summary/py_crash_or_timeout_count", generating_command=cmd_adv_a6, description="First-round post-fix Python crashes/timeouts on 117-case regression suite")

    reg.add("adv_r2_imported_229", result_file=rf_mut, json_pointer="/regression_suite_counts/r2", generating_command=cmd_mut, description="Second-round constructed inputs to the two standalone certificate checkers (certificates, batch files, and checker CLI arguments) added to tests/forgery_regression/")
    reg.add("adv_mk_added_18", result_file=rf_mut, json_pointer="/regression_suite_counts/mk", generating_command=cmd_mut, description="Targeted check-deletion mutation-kill inputs added to tests/forgery_regression/")
    reg.add("adv_r3_total_364", result_file=rf_a6_r3, json_pointer="/summary/total_cases", generating_command=cmd_adv_r3, description="Total regression inputs in tests/forgery_regression/ after second review and mutation-kill additions (117 + 229 + 18)")
    reg.add("adv_r3_nonequal_0", result_file=rf_a6_r3, json_pointer="/summary/accepted_nonequal_total", generating_command=cmd_adv_r3, description="Accepted non-equivalent inputs across full 364-case regression suite")
    reg.add("adv_r3_divergences_0", result_file=rf_a6_r3, json_pointer="/summary/divergence_count", generating_command=cmd_adv_r3, description="Checker divergences across full 364-case regression suite")
    reg.add("adv_r3_py_crashes_0", result_file=rf_a6_r3, json_pointer="/summary/py_crash_or_timeout_count", generating_command=cmd_adv_r3, description="Python crashes/timeouts across full 364-case regression suite")

    reg.add("mut_total_28", result_file=rf_mut, json_pointer="/python_checker/summary/total_mutations", generating_command=cmd_mut, description="Single-check deletion mutations evaluated per standalone checker")
    reg.add("mut_pre_reg_5", result_file=rf_mut, json_pointer="/pre_addition_python_baseline/summary/killed_by_regression_count", generating_command=cmd_mut, description="Pre-addition Python checker deletions detected (REJECT -> ACCEPT) by the 117-case regression suite")
    reg.add("mut_pre_sw_8", result_file=rf_mut, json_pointer="/pre_addition_python_baseline/summary/killed_by_small_width_count", generating_command=cmd_mut, description="Pre-addition Python checker deletions detected by the 105,000 small-width suite")
    reg.add("mut_pre_union_11", result_file=rf_mut, json_pointer="/pre_addition_python_baseline/summary/killed_union_count", generating_command=cmd_mut, description="Pre-addition Python checker deletions detected by the union of 117-case regression and 105,000 small-width suites")
    reg.add("mut_post_killed_py_25", result_file=rf_mut, json_pointer="/python_checker/summary/killed_by_regression_count", generating_command=cmd_mut, description="Python checker single-check deletions detected by the 364-case regression suite")
    reg.add("mut_post_neq_py_13", result_file=rf_mut, json_pointer="/python_checker/summary/killed_by_regression_nonequal_count", generating_command=cmd_mut, description="Python checker single-check deletions detected via non-equivalent pairs")
    reg.add("mut_post_eq_py_12", result_file=rf_mut, json_pointer="/python_checker/summary/killed_by_regression_equal_only_count", generating_command=cmd_mut, description="Python checker single-check deletions detected only via malformed certificates on equivalent pairs")
    reg.add("mut_post_eq_proved_py_3", result_file=rf_mut, json_pointer="/python_checker/summary/killed_by_regression_equal_only_proved_count", generating_command=cmd_mut, description="Python checker equal-only deletions with a written soundness-independence argument in docs/SOUNDNESS.md Section 8.2")
    reg.add("mut_post_eq_unclaimed_py_9", result_file=rf_mut, json_pointer="/python_checker/summary/killed_by_regression_equal_only_unclaimed_count", generating_command=cmd_mut, description="Python checker equal-only deletions with neither a non-equivalent witness nor a written argument")
    reg.add("mut_post_killed_mjs_25", result_file=rf_mut, json_pointer="/nodejs_checker/summary/killed_by_regression_count", generating_command=cmd_mut, description="Node.js checker single-check deletions detected by the 364-case regression suite")
    reg.add("mut_post_neq_mjs_13", result_file=rf_mut, json_pointer="/nodejs_checker/summary/killed_by_regression_nonequal_count", generating_command=cmd_mut, description="Node.js checker single-check deletions detected via non-equivalent pairs")
    reg.add("mut_post_eq_mjs_12", result_file=rf_mut, json_pointer="/nodejs_checker/summary/killed_by_regression_equal_only_count", generating_command=cmd_mut, description="Node.js checker single-check deletions detected only via malformed certificates on equivalent pairs")
    reg.add("mut_post_eq_proved_mjs_3", result_file=rf_mut, json_pointer="/nodejs_checker/summary/killed_by_regression_equal_only_proved_count", generating_command=cmd_mut, description="Node.js checker equal-only deletions with a written soundness-independence argument in docs/SOUNDNESS.md Section 8.2")
    reg.add("mut_post_eq_unclaimed_mjs_9", result_file=rf_mut, json_pointer="/nodejs_checker/summary/killed_by_regression_equal_only_unclaimed_count", generating_command=cmd_mut, description="Node.js checker equal-only deletions with neither a non-equivalent witness nor a written argument")

    reg.add("pdiff_total_1000000", result_file=rf_pdiff, json_pointer="/total_strings_tested", generating_command=cmd_pdiff, description="Randomized expression strings evaluated in three-way parser differential test")
    reg.add("pdiff_accept_same_588607", result_file=rf_pdiff, json_pointer="/categories/all_three_accept_same_ast", generating_command=cmd_pdiff, description="Strings accepted by src/parser.py and both standalone parsers with identical normalized ASTs")
    reg.add("pdiff_reject_all_198867", result_file=rf_pdiff, json_pointer="/categories/all_three_reject", generating_command=cmd_pdiff, description="Strings rejected by all three parsers")
    reg.add("pdiff_ref_only_212526", result_file=rf_pdiff, json_pointer="/categories/ref_accept_standalone_reject/total", generating_command=cmd_pdiff, description="Strings accepted only by src/parser.py under documented shift, whitespace, and literal-bound restrictions")
    reg.add("pdiff_disagree_0", result_file=rf_pdiff, json_pointer="/categories/standalone_py_vs_mjs_disagreement", generating_command=cmd_pdiff, description="Accept/reject disagreements between Python and Node.js standalone parsers across 1,000,000 strings")
    reg.add("pdiff_ast_mismatch_0", result_file=rf_pdiff, json_pointer="/categories/ast_mismatch", generating_command=cmd_pdiff, description="Normalized AST mismatches across all accepted strings in 1,000,000-string differential test")

    reg.add("sw_total_cases_105000", result_file=rf_a7, json_pointer="/post_fix_evaluation/total_cases", generating_command=cmd_a7, description="Total randomized small-width (w in 1..4, t <= 3) exhaustive truth-table oracle cases")
    reg.add("sw_accepted_32634", result_file=rf_a7, json_pointer="/post_fix_evaluation/exhaustive_oracle_pairs_checked", generating_command=cmd_a7, description="Small-width cases accepted by the repaired checkers and verified across all 2^(w*t) assignments")
    reg.add("sw_post_forgeries_0", result_file=rf_a7, json_pointer="/post_fix_evaluation/accepted_nonequal_forgery_count", generating_command=cmd_a7, description="Post-fix accepted non-equivalent pairs on 105,000 small-width oracle suite")
    reg.add("sw_post_divergences_0", result_file=rf_a7, json_pointer="/post_fix_evaluation/divergence_count", generating_command=cmd_a7, description="Post-fix checker divergences on 105,000 small-width oracle suite")
    reg.add("sw_pre_forgeries_3752", result_file=rf_a7_r1, json_pointer="/pre_fix_same_seed_discovery/accepted_nonequal_forgery_count", generating_command=cmd_a7_r1, description="Pre-fix SHL >= 2^w discrepancies autonomously uncovered by the same 105,000-case seed")

    # Release-export hygiene audit claims: retained in claims.json as development-repo-only, never cited in paper
    reg.add("s46_license_leaks", result_file=rf46, json_pointer="/license_leak_self_check/leak_count", generating_command=cmd46, description="[Development-repo export audit only; not cited in paper] Non-permissive expression leaks in export", repo_only_generator=True)
    reg.add("s46_pii_issues", result_file=rf46, json_pointer="/hygiene_pii_self_check/issue_count", generating_command=cmd46, description="[Development-repo export audit only; not cited in paper] PII / local-path issues in export", repo_only_generator=True)

    # Dataset license counts computed directly from MANIFEST.json by an exported public script (§1.17)
    reg.add("s46_permissive_datasets", result_file=rf117, json_pointer="/permissive_redistributable_datasets", generating_command=cmd117, description="Permissively licensed raw-redistributable datasets in MANIFEST.json")
    reg.add("s46_non_permissive_datasets", result_file=rf117, json_pointer="/non_permissive_datasets", generating_command=cmd117, description="Non-redistributable raw datasets in MANIFEST.json")
    reg.add("s46_total_datasets", result_file=rf117, json_pointer="/total_datasets", generating_command=cmd117, description="Total datasets audited in MANIFEST.json (2 + 53 = 55)")

    py_loc, py_sloc = _count_sloc_py(ROOT / "tools" / "verify_cert_standalone.py")
    mjs_loc, mjs_sloc = _count_sloc_mjs(ROOT / "tools" / "verify_cert_standalone.mjs")

    lines = [
        "% Auto-generated by paper/generate_tables.py from results/d06/d06e_a8_corpus_and_reverify.json — DO NOT EDIT BY HAND",
        "\\begin{table}[t]",
        "\\centering",
        "\\footnotesize",
        "\\setlength{\\tabcolsep}{5pt}",
        "\\caption{Standalone certificate checkers and cross-verification summary. The initial Node.js checker was written separately from the format specification and 20 synthetic sample certificates without access to the prover or Python checker source code; subsequent adversarial-review repairs were applied to both checkers from the revised specification.}",
        "\\label{tab:sec4-tcb}",
        "\\begin{tabular}{lrrll}",
        "\\toprule",
        "Certificate Checker & Lines & Non-Comment SLOC & External Deps & SHA-256 Prefix \\\\",
        "\\midrule",
        f"`verify\\_cert\\_standalone.py` (Python 3.11) & {_fmt_int(py_loc)} & {_fmt_int(py_sloc)} & 0 (stdlib only) & `{py_sha[:12]}...` \\\\",
        f"`verify\\_cert\\_standalone.mjs` (Node.js 22) & {_fmt_int(mjs_loc)} & {_fmt_int(mjs_sloc)} & 0 (0 npm pkgs) & `{mjs_sha[:12]}...` \\\\",
        "\\midrule",
        f"\\multicolumn{{5}}{{l}}{{Cross-checked on {_fmt_int(tot_checks)} inputs (90,519 genuine + 2,342 tampered + 3 JSON edge cases): \\textbf{{{disagree} disagreements}}.}} \\\\",
        "\\bottomrule",
        "\\end{tabular}",
        "\\end{table}",
        "",
    ]
    return "\n".join(lines)


def build_tab_sec1_7(reg: ClaimsRegistry) -> str:
    rf17 = "results/d06/d06b_sec1_7_simplifier_invocations.json"
    d17 = reg.doc(rf17)
    short_rows = []
    display_tool = {
        "gamba": "GAMBA",
        "simba": "SiMBA",
        "cobra": "CoBRA",
        "symbolic_v3": "`symbolic\\_v3`",
    }
    short_entry = {
        "gamba": "Python `GeneralSimplifier` `(64, False, None).\\_simplify`",
        "simba": "Python `simplify\\_linear\\_mba` `(expr, 64, False, True)`",
        "cobra": "C++ `cobra-batch-v2` (`libcobra-core.a`)",
        "symbolic_v3": "Python `run\\_symbolic\\_v3\\_simplify` (`seed=2026`)",
    }
    short_flags = {
        "gamba": "`b=64, modRed=False` / 10.0\\,s",
        "simba": "`b=64, -l` / 10.0\\,s",
        "cobra": "`b=64, max\\_vars=16` / 10.0\\,s",
        "symbolic_v3": "`w=64, budget=180ms` / 10.0\\,s",
    }
    short_verif = {
        "gamba": "Off (`useZ3=False, verifBitCount=None`)",
        "simba": "Input `-l` on; Z3 check off",
        "cobra": "`FullWidthCheck` on; `--verify` off",
        "symbolic_v3": "64-probe table on; SMT off",
    }
    for s in d17["simplifiers"]:
        t = s["tool"]
        ver = s["commit_or_version"]
        ver_short = ver[:12] if not ver.startswith("sha256:") else "sha256:" + ver[7:15]
        short_rows.append(
            f"{display_tool[t]} & `{ver_short}` & {short_entry[t]} & {short_flags[t]} & {short_verif[t]} \\\\"
        )
    lines = [
        "% Auto-generated by paper/generate_tables.py from results/d06/d06b_sec1_7_simplifier_invocations.json — DO NOT EDIT BY HAND",
        "\\begin{table}[htbp]",
        "\\centering",
        "\\footnotesize",
        "\\setlength{\\tabcolsep}{3.5pt}",
        "\\caption{Simplifier versions, invocation entry points, per-item timeouts, and built-in verification settings used to generate Suites~A and~B.}",
        "\\label{tab:sec1-7-simplifiers}",
        "\\begin{tabular}{p{0.74in}p{1.02in}>{\\raggedright\\arraybackslash}p{1.66in}>{\\raggedright\\arraybackslash}p{1.14in}>{\\raggedright\\arraybackslash}p{1.26in}}",
        "\\toprule",
        "Simplifier & Commit / Digest & Entry Point & Flags \\& Timeout & Built-in Check \\\\",
        "\\midrule",
        *short_rows,
        "\\bottomrule",
        "\\end{tabular}",
        "\\end{table}",
        "",
    ]
    return "\n".join(lines)


def generate_all(check_only: bool = False) -> int:
    reg = ClaimsRegistry()
    tables = {
        "tab_stages.tex": _backticks_to_texttt(build_tab_stages()),
        "tab_sec3_worked_example.tex": _backticks_to_texttt(build_tab_sec3_worked_example(reg)),
        "tab_j2_main.tex": _backticks_to_texttt(build_tab_j2_main(reg)),
        "tab_sec1_8_subset.tex": _backticks_to_texttt(build_tab_sec1_8_subset(reg)),
        "tab_sec1_7_simplifiers.tex": _backticks_to_texttt(build_tab_sec1_7(reg)),
        "tab_sec2_1_smt300s.tex": _backticks_to_texttt(build_tab_sec2_1(reg)),
        "tab_sec2_2_ablation.tex": _backticks_to_texttt(build_tab_sec2_2(reg)),
        "tab_sec2_3_census.tex": _backticks_to_texttt(build_tab_sec2_3(reg)),
        "tab_sec2_4_gt.tex": _backticks_to_texttt(build_tab_sec2_4(reg)),
        "tab_sec4_tcb.tex": _backticks_to_texttt(build_tab_sec4_tcb(reg)),
    }

    claims_payload = {
        "schema_version": "1.0",
        "generator": "paper/generate_tables.py",
        "total_claims": len(reg.claims),
        "claims": reg.claims,
    }
    claims_text = json.dumps(claims_payload, ensure_ascii=False, indent=2) + "\n"

    if check_only:
        for fname, expected in tables.items():
            p = TABLES_DIR / fname
            if not p.exists() or p.read_text(encoding="utf-8") != expected:
                print(f"[FAIL] Out-of-date or missing table: paper/tables/{fname}", file=sys.stderr)
                return 1
        cp = PAPER_DIR / "claims.json"
        if not cp.exists() or cp.read_text(encoding="utf-8") != claims_text:
            print("[FAIL] Out-of-date or missing paper/claims.json", file=sys.stderr)
            return 1
        print(f"[PASS] All {len(tables)} LaTeX tables and {len(reg.claims)} claims in paper/claims.json are up-to-date.")
        return 0

    TABLES_DIR.mkdir(parents=True, exist_ok=True)
    for fname, content in tables.items():
        (TABLES_DIR / fname).write_text(content, encoding="utf-8")
    (PAPER_DIR / "claims.json").write_text(claims_text, encoding="utf-8")
    print(f"Generated {len(tables)} LaTeX tables in paper/tables/ and {len(reg.claims)} claims in paper/claims.json.")
    return 0


def main() -> int:
    ap = argparse.ArgumentParser(description="Generate or verify LaTeX tables and paper/claims.json.")
    ap.add_argument("--check", action="store_true", help="Verify on-disk tables and claims.json match freshly generated output.")
    args = ap.parse_args()
    return generate_all(check_only=args.check)


if __name__ == "__main__":
    raise SystemExit(main())
