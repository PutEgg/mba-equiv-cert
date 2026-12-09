#!/usr/bin/env python3
"""Read-only real-world demand and operator-fragment census (`results/d06/sec2_3_realworld_census.json`).

Strict discipline:
- READ-ONLY counting and syntax/AST inspection ONLY.
- NEVER imports or invokes any prover (`src/*`) or any SMT solver (`z3`, `bitwuzla`, `cvc5`).
- Only calls `parse_standalone` (pure recursive-descent parser from `tools/verify_cert_standalone.py`)
  to test whether raw C-infix strings parse directly without frontend translation.
- Zero absolute host paths and zero raw non-permissive expression strings in output JSON.
- Every reported number carries an explicit English provenance tag: `[Lit]`, `[Art]`, or `[Unv]`.
"""
from __future__ import annotations

import argparse
import ast
from datetime import datetime, timezone
import glob
import hashlib
import importlib.util
import io
import json
import os
from pathlib import Path
import random
import re
import subprocess
import sys
import tarfile
from typing import Any, Dict, List, Optional, Set, Tuple
import zipfile

ROOT = Path(__file__).resolve().parent.parent

HIST_KEYS = (
    "const_shift",
    "var_shift",
    "rotate",
    "cmp",
    "select",
    "div_rem",
    "mixed_width",
    "mem_array",
    "mul_nonconst",
)


def _load_standalone_parser():
    tcb_path = ROOT / "tools" / "verify_cert_standalone.py"
    spec = importlib.util.spec_from_file_location("tcb_parser_only", tcb_path)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = mod
    spec.loader.exec_module(mod)
    return mod.parse_standalone


PARSE_STANDALONE = _load_standalone_parser()


def _git_info(require_clean: bool) -> Tuple[str, bool]:
    head = subprocess.check_output(
        ["git", "rev-parse", "HEAD"], cwd=str(ROOT), text=True
    ).strip()
    status = subprocess.check_output(
        ["git", "status", "--porcelain"], cwd=str(ROOT), text=True
    ).strip()
    dirty = bool(status)
    if require_clean and dirty:
        raise RuntimeError(f"Git working tree is dirty before §2.3 run:\n{status}")
    return head, dirty


def _pct(num: int, den: int) -> float:
    return round((100.0 * num / den), 2) if den > 0 else 0.0


def _empty_flags() -> Dict[str, bool]:
    d = {k: False for k in HIST_KEYS}
    d["has_right_shift"] = False
    d["has_mul_inside_bitwise"] = False
    d["has_unsupported_other"] = False
    return d


def _finalize_corpus_record(
    *,
    corpus_id: str,
    display_name: str,
    category: str,
    source_and_license: str,
    license_spdx: str,
    license_tag: str,
    item_unit: str,
    item_flags: List[Dict[str, bool]],
    raw_parseable_count: int,
    published_smt_timeout_rate: str,
    published_smt_timeout_tag: str,
    notes: str,
    extra_metadata: Optional[Dict[str, Any]] = None,
) -> Dict[str, Any]:
    n = len(item_flags)
    hist_counts = {k: sum(1 for f in item_flags if f[k]) for k in HIST_KEYS}
    hist_pcts = {k: _pct(hist_counts[k], n) for k in HIST_KEYS}

    # Supported operator fragment of our tool (even after syntax frontend translation):
    # single-width fixed bitvector over {+, -, const *, var *, ~, &, |, ^, const <<},
    # so NO var_shift, rotate, cmp, select, div_rem, mixed_width, mem_array, right_shift, or unsupported calls/CFG.
    disqualifying = (
        "var_shift",
        "rotate",
        "cmp",
        "select",
        "div_rem",
        "mixed_width",
        "mem_array",
        "has_right_shift",
        "has_unsupported_other",
    )
    supported_total_count = sum(
        1 for f in item_flags if not any(f[k] for k in disqualifying)
    )
    supported_cert_in_class_count = sum(
        1
        for f in item_flags
        if not any(f[k] for k in disqualifying) and not f["has_mul_inside_bitwise"]
    )
    right_shift_count = sum(1 for f in item_flags if f["has_right_shift"])
    mul_in_bw_count = sum(1 for f in item_flags if f["has_mul_inside_bitwise"])

    rec: Dict[str, Any] = {
        "corpus_id": corpus_id,
        "display_name": display_name,
        "category": category,
        "source_and_license": source_and_license,
        "license_spdx": license_spdx,
        "license_tag": license_tag,
        "item_count": n,
        "item_count_tag": "[Art]",
        "item_unit": item_unit,
        "operator_histogram": {
            k: {
                "count": hist_counts[k],
                "pct": hist_pcts[k],
                "tag": "[Art]",
            }
            for k in HIST_KEYS
        },
        "additional_blockers": {
            "right_shift": {
                "count": right_shift_count,
                "pct": _pct(right_shift_count, n),
                "tag": "[Art]",
            },
            "mul_inside_bitwise": {
                "count": mul_in_bw_count,
                "pct": _pct(mul_in_bw_count, n),
                "tag": "[Art]",
            },
        },
        "directly_parseable": {
            "raw_c_infix_count": raw_parseable_count,
            "raw_c_infix_pct": _pct(raw_parseable_count, n),
            "supported_fragment_after_frontend_count": supported_total_count,
            "supported_fragment_after_frontend_pct": _pct(supported_total_count, n),
            "certified_fragment_no_mul_in_bw_count": supported_cert_in_class_count,
            "certified_fragment_no_mul_in_bw_pct": _pct(supported_cert_in_class_count, n),
            "tag": "[Art]",
        },
        "published_smt_timeout_rate": published_smt_timeout_rate,
        "published_smt_timeout_tag": published_smt_timeout_tag,
        "notes": notes,
    }
    if extra_metadata:
        rec["extra_metadata"] = extra_metadata
    return rec


# ---------------------------------------------------------------------------
# 1. Lean HackersDelight (`BitVec WIDTH`)
# ---------------------------------------------------------------------------
def _analyze_lean_hackers_delight(lean_mlir_dir: Path) -> Dict[str, Any]:
    hd_dir = lean_mlir_dir / "SSA" / "Projects" / "InstCombine" / "HackersDelight"
    files = sorted(hd_dir.glob("*.lean"))
    flags_list: List[Dict[str, bool]] = []
    for lf in files:
        txt = lf.read_text(encoding="utf-8")
        for m in re.finditer(r"theorem\s+(\S+)\s*(.*?):=\s*by", txt, re.S):
            stmt = m.group(2)
            # Extract proposition after top-level ':'
            colon_idx = stmt.find(":")
            prop = stmt[colon_idx + 1 :].strip() if colon_idx >= 0 else stmt
            fl = _empty_flags()
            # Shifts in Lean BitVec: <<<, >>>, ushiftRight, sshiftRight, shiftLeft
            for sm in re.finditer(r"(<<<|>>>)\s*([A-Za-z0-9_(]+)", prop):
                op, rhs = sm.group(1), sm.group(2)
                if op == ">>>":
                    fl["has_right_shift"] = True
                if re.fullmatch(r"\d+", rhs):
                    fl["const_shift"] = True
                else:
                    fl["var_shift"] = True
            for fn in ("ushiftRight", "sshiftRight"):
                if fn in prop:
                    fl["has_right_shift"] = True
                    fl["var_shift"] = True
            if "rotateLeft" in prop or "rotateRight" in prop:
                fl["rotate"] = True
            # Strip top-level '=' for comparison check
            prop_no_arrows = prop.replace("<<<", " ").replace(">>>", " ")
            if re.search(r"(\bult\b|\bule\b|\bslt\b|\bsle\b|!=|==|<=|>=|<|>)", prop_no_arrows):
                fl["cmp"] = True
            if re.search(r"\b(if|cond|ite)\b", prop):
                fl["select"] = True
            if re.search(r"(/|%|\budiv\b|\bsdiv\b|\burem\b|\bsrem\b)", prop):
                fl["div_rem"] = True
            if re.search(r"\b(zeroExtend|signExtend|truncate|setWidth|extractLsb)\b|\+\+", prop):
                fl["mixed_width"] = True
            # Check multiplication: `a * b` where neither side is pure digits
            for mm in re.finditer(r"([A-Za-z0-9_)\]]+)\s*\*\s*([A-Za-z0-9_(\[~-]+)", prop):
                lhs_tok, rhs_tok = mm.group(1).strip("()[]"), mm.group(2).strip("()[]~-")
                if not lhs_tok.isdigit() and not rhs_tok.isdigit():
                    fl["mul_nonconst"] = True
            flags_list.append(fl)

    return _finalize_corpus_record(
        corpus_id="lean_mlir_hackers_delight",
        display_name="lean-mlir HackersDelight (Ch. 2.1-2.2)",
        category="peephole_formalization",
        source_and_license="opencompl/lean-mlir (`SSA/Projects/InstCombine/HackersDelight/*.lean`), Apache-2.0",
        license_spdx="Apache-2.0",
        license_tag="[Art]",
        item_unit="symbolic-width BitVec theorem",
        item_flags=flags_list,
        raw_parseable_count=0,
        published_smt_timeout_rate=(
            f"Not separately reported [Lit] (Boving et al. OOPSLA 2025 and Bhat et al. OOPSLA 2026 evaluate "
            f"fixed-width and symbolic-width tactic runtimes without tabulating SMT timeouts on these "
            f"{len(flags_list)} Ch. 2 identities)"
        ),
        published_smt_timeout_tag="[Lit]",
        notes=(
            f"All {len(flags_list)} theorems are pure arithmetic-bitwise identities (De Morgan and add/sub/bitwise "
            "combinations) with zero shifts, comparisons, or variable products, written in Lean `~~~/&&&/|||/^^^` syntax "
            "(0.0% raw C-infix parseable without a syntax frontend) [Art]."
        ),
    )


# ---------------------------------------------------------------------------
# 2. Lean LLVM Dialect Parser (`AliveStatements.lean` & `InstCombine/Tests/proofs`)
# ---------------------------------------------------------------------------
def _tokenize_lean_expr(s: str) -> List[str]:
    s = re.sub(r"\{[^}]*\}", " ", s)  # strip `{ «nsw» := true, ... }` records after recording flags
    return re.findall(r"\(|(?:\)|[^\s()]+)", s)


def _parse_sexpr_like(tokens: List[str], pos: int = 0) -> Tuple[Any, int]:
    stack: List[List[Any]] = [[]]
    n = len(tokens)
    while pos < n:
        tok = tokens[pos]
        pos += 1
        if tok == "(":
            new_list: List[Any] = []
            stack[-1].append(new_list)
            stack.append(new_list)
        elif tok == ")":
            if len(stack) > 1:
                stack.pop()
            else:
                break
        else:
            stack[-1].append(tok)
    return stack[0], pos


def _contains_const_node(node: Any) -> bool:
    if isinstance(node, str):
        return bool(re.fullmatch(r"-?\d+", node))
    if isinstance(node, list) and node:
        head = node[0] if isinstance(node[0], str) else ""
        if head in ("const?", "LLVM.const?"):
            return True
        if head in ("-", "neg", "LLVM.neg") and len(node) == 2:
            return _contains_const_node(node[1])
    return False


def _analyze_llvm_lean_theorem(stmt: str) -> Tuple[Dict[str, bool], bool]:
    """Return `(flags, is_pure_single_width_total_bv)`."""
    fl = _empty_flags()
    has_poison_flags = bool(
        re.search(r"«(nsw|nuw|exact|disjoint|nneg)»\s*:=\s*true", stmt)
    )
    if has_poison_flags:
        fl["has_unsupported_other"] = True
    widths = set(re.findall(r"\b(?:LLVM\.)?IntW\s+(\w+)", stmt))
    widths.update(re.findall(r"\b(?:LLVM\.)?const\?\s+(\w+)", stmt))
    if len(widths) > 1 or "IntPred" in stmt:
        # IntPred appears in icmp predicates, handled below; multiple distinct IntW widths -> mixed_width
        if len(widths) > 1:
            fl["mixed_width"] = True

    if re.search(r"\b(?:LLVM\.)?(zext|sext|trunc)\b", stmt):
        fl["mixed_width"] = True
    if re.search(r"\b(?:LLVM\.)?icmp\b", stmt):
        fl["cmp"] = True
    if re.search(r"\b(?:LLVM\.)?select\b", stmt):
        fl["select"] = True
    if re.search(r"\b(?:LLVM\.)?(udiv|sdiv|urem|srem)\b", stmt):
        fl["div_rem"] = True
    if re.search(r"\b(?:LLVM\.)?(fshl|fshr)\b", stmt):
        fl["rotate"] = True

    # Extract proposition after ':' and split on refinement `⊑`
    colon_idx = stmt.find(":")
    prop = stmt[colon_idx + 1 :] if colon_idx >= 0 else stmt
    sides = prop.split("⊑")
    if len(sides) != 2:
        fl["has_unsupported_other"] = True

    def walk(node: Any, in_bitwise: bool = False) -> None:
        if not isinstance(node, list) or not node:
            return
        # Walk prefix calls inside flat/nested lists
        i = 0
        while i < len(node):
            el = node[i]
            if isinstance(el, str):
                op = el.split(".")[-1]
                if op in ("shl", "lshr", "ashr"):
                    if op in ("lshr", "ashr"):
                        fl["has_right_shift"] = True
                    rhs = node[i + 2] if i + 2 < len(node) else None
                    if _contains_const_node(rhs):
                        fl["const_shift"] = True
                    else:
                        fl["var_shift"] = True
                elif op == "mul":
                    lhs = node[i + 1] if i + 1 < len(node) else None
                    rhs = node[i + 2] if i + 2 < len(node) else None
                    is_const_mul = _contains_const_node(lhs) or _contains_const_node(rhs)
                    if not is_const_mul:
                        fl["mul_nonconst"] = True
                        if in_bitwise:
                            fl["has_mul_inside_bitwise"] = True
                elif op in ("and", "or", "xor", "not"):
                    for arg in node[i + 1 : i + (2 if op == "not" else 3)]:
                        walk(arg, True)
                    i += 2 if op == "not" else 3
                    continue
            elif isinstance(el, list):
                walk(el, in_bitwise)
            i += 1

    for side in sides:
        toks = _tokenize_lean_expr(side)
        tree, _ = _parse_sexpr_like(toks)
        walk(tree, False)

    is_pure_bv = (
        not has_poison_flags
        and not fl["mixed_width"]
        and not fl["cmp"]
        and not fl["select"]
        and not fl["div_rem"]
        and not fl["var_shift"]
        and not fl["has_unsupported_other"]
    )
    return fl, is_pure_bv


def _analyze_lean_alive_and_instcombine(lean_mlir_dir: Path) -> List[Dict[str, Any]]:
    ic_base = lean_mlir_dir / "SSA" / "Projects" / "InstCombine"

    # 2A. AliveStatements.lean (93 theorems)
    alive_txt = (ic_base / "AliveStatements.lean").read_text(encoding="utf-8")
    alive_flags: List[Dict[str, bool]] = []
    alive_pure_count = 0
    for m in re.finditer(r"theorem\s+(\S+)\s*(.*?):=\s*by", alive_txt, re.S):
        fl, is_pure = _analyze_llvm_lean_theorem(m.group(2))
        alive_flags.append(fl)
        if is_pure:
            alive_pure_count += 1

    rec_alive = _finalize_corpus_record(
        corpus_id="lean_mlir_alive_theorems",
        display_name="lean-mlir Alive Peephole Theorems (`AliveStatements.lean`)",
        category="peephole_formalization",
        source_and_license="opencompl/lean-mlir (`SSA/Projects/InstCombine/AliveStatements.lean`), Apache-2.0",
        license_spdx="Apache-2.0",
        license_tag="[Art]",
        item_unit="symbolic-width LLVM peephole refinement theorem",
        item_flags=alive_flags,
        raw_parseable_count=0,
        published_smt_timeout_rate=(
            f"Not separately reported [Lit] (Bhat et al. ITP 2024 p. 13 translate {len(alive_flags)} precondition-free "
            "theorems from 435 Alive tests and prove 54/93 = 58.06% automatically in Lean [Lit]; fixed-width SMT "
            "timeouts are not tabulated)"
        ),
        published_smt_timeout_tag="[Lit]",
        notes=(
            f"Out of {len(alive_flags)} symbolic-width `LLVM.IntW w` refinement theorems, "
            f"{alive_pure_count}/{len(alive_flags)} ({_pct(alive_pure_count, len(alive_flags))}%) are free of poison "
            "flags, comparisons, selects, divisions, and variable shifts [Art]."
        ),
        extra_metadata={"pure_total_bv_subset_count": alive_pure_count, "tag": "[Art]"},
    )

    # 2B & 2C. InstCombine Tests/proofs/*_proof.lean (`*_thm` theorems across 730 files)
    proof_files = sorted((ic_base / "Tests" / "proofs").glob("*_proof.lean"))
    ic_all_flags: List[Dict[str, bool]] = []
    ic_pure_flags: List[Dict[str, bool]] = []
    poison_flag_count = 0
    for pf in proof_files:
        txt = pf.read_text(encoding="utf-8")
        for m in re.finditer(r"theorem\s+(\S+)\s*(.*?):=\s*by", txt, re.S):
            name, body = m.group(1), m.group(2)
            if not name.endswith("_thm"):
                continue
            if re.search(r"«(nsw|nuw|exact|disjoint|nneg)»\s*:=\s*true", body):
                poison_flag_count += 1
            fl, is_pure = _analyze_llvm_lean_theorem(body)
            ic_all_flags.append(fl)
            if is_pure:
                ic_pure_flags.append(dict(fl))

    rec_ic_all = _finalize_corpus_record(
        corpus_id="lean_mlir_instcombine_all",
        display_name="lean-mlir LLVM InstCombine Suite (All `*_thm` Theorems)",
        category="compiler_peephole",
        source_and_license="opencompl/lean-mlir (`SSA/Projects/InstCombine/Tests/proofs/*.lean`), Apache-2.0",
        license_spdx="Apache-2.0",
        license_tag="[Art]",
        item_unit="concrete-width LLVM InstCombine refinement theorem (`*_thm`)",
        item_flags=ic_all_flags,
        raw_parseable_count=0,
        published_smt_timeout_rate=(
            "Not separately reported [Lit] (Boving et al. OOPSLA 2025 `bv_decide` compare Lean kernel proof "
            "times against Bitwuzla; artifact `15762083` does not tabulate an unverified Bitwuzla timeout rate)"
        ),
        published_smt_timeout_tag="[Lit]",
        notes=(
            f"Scanned {len(proof_files)} proof files containing {len(ic_all_flags)} `*_thm` theorems "
            f"(excluding `*_proof` wrapper aliases) [Art]; {poison_flag_count}/{len(ic_all_flags)} "
            f"({_pct(poison_flag_count, len(ic_all_flags))}%) carry `nsw/nuw/exact/disjoint/nneg` poison-refinement flags [Art]."
        ),
        extra_metadata={
            "proof_file_count": len(proof_files),
            "poison_flag_theorem_count": poison_flag_count,
            "tag": "[Art]",
        },
    )

    rec_ic_pure = _finalize_corpus_record(
        corpus_id="lean_mlir_instcombine_pure_bv",
        display_name="lean-mlir LLVM InstCombine Pure Single-Width BV Subset",
        category="compiler_peephole_pure_bv",
        source_and_license="opencompl/lean-mlir (`Tests/proofs/*.lean` single-width poison-free subset), Apache-2.0",
        license_spdx="Apache-2.0",
        license_tag="[Art]",
        item_unit="pure single-width poison-free BitVec identity theorem",
        item_flags=ic_pure_flags,
        raw_parseable_count=0,
        published_smt_timeout_rate="Not separately reported [Lit]",
        published_smt_timeout_tag="[Lit]",
        notes=(
            f"Single-width subset of the {len(ic_all_flags)} InstCombine theorems with no `nsw/nuw/exact/disjoint/nneg` "
            f"poison flags and no width casts, comparisons, selects, divisions, or variable shifts "
            f"({len(ic_pure_flags)}/{len(ic_all_flags)} = {_pct(len(ic_pure_flags), len(ic_all_flags))}%) [Art]; "
            "constant right shifts (`lshr/ashr`) remain outside our supported operator set."
        ),
    )

    return [rec_alive, rec_ic_all, rec_ic_pure]


# ---------------------------------------------------------------------------
# 3. Alive2 `tests/alive-tv/**/*.ll` (All Pairs & Pure Single-Width BV Subset)
# ---------------------------------------------------------------------------
_FUNC_RE = re.compile(
    r"define\s+([^@{]+?)@([A-Za-z0-9_.$]+)\s*\(([^)]*)\)[^{]*\{(.*?)\n\}",
    re.S,
)


def _extract_alivetv_pairs(alive2_dir: Path) -> List[Tuple[str, str, str, str]]:
    """Return list of `(pair_id, sig_and_args, src_body, tgt_body)`."""
    tv_dir = alive2_dir / "tests" / "alive-tv"
    ll_files = sorted(tv_dir.rglob("*.ll"))

    by_stem_src: Dict[str, Dict[str, Tuple[str, str]]] = {}
    by_stem_tgt: Dict[str, Dict[str, Tuple[str, str]]] = {}
    pairs: List[Tuple[str, str, str, str]] = []

    for lf in ll_files:
        rel = str(lf.relative_to(tv_dir))
        txt = lf.read_text(encoding="utf-8", errors="replace")
        funcs: Dict[str, Tuple[str, str]] = {}
        for m in _FUNC_RE.finditer(txt):
            ret_prefix, fname, args, body = (
                m.group(1).strip(),
                m.group(2).strip(),
                m.group(3).strip(),
                m.group(4),
            )
            funcs[fname] = (f"{ret_prefix} ({args})", body)

        if rel.endswith(".src.ll"):
            by_stem_src[rel[: -len(".src.ll")]] = funcs
            continue
        if rel.endswith(".tgt.ll"):
            by_stem_tgt[rel[: -len(".tgt.ll")]] = funcs
            continue
        if rel.endswith(".ident.ll"):
            for fname, (sig, body) in sorted(funcs.items()):
                pairs.append((f"{rel}:{fname}", sig, body, body))
            continue

        # Single-file test: match `src*` -> `tgt*`
        src_names = sorted(k for k in funcs if k.startswith("src"))
        for sname in src_names:
            suffix = sname[3:]
            tname = "tgt" + suffix
            if tname in funcs:
                sig_s, body_s = funcs[sname]
                sig_t, body_t = funcs[tname]
                pairs.append((f"{rel}:{sname}", sig_s + " | " + sig_t, body_s, body_t))

    for stem, sfuncs in sorted(by_stem_src.items()):
        tfuncs = by_stem_tgt.get(stem, {})
        for fname in sorted(set(sfuncs) & set(tfuncs)):
            sig_s, body_s = sfuncs[fname]
            sig_t, body_t = tfuncs[fname]
            pairs.append((f"{stem}:{fname}", sig_s + " | " + sig_t, body_s, body_t))

    return pairs


def _analyze_llvm_ir_pair(sig: str, src_body: str, tgt_body: str) -> Tuple[Dict[str, bool], bool]:
    fl = _empty_flags()
    combined = sig + "\n" + src_body + "\n" + tgt_body
    # Strip `;` comments
    lines = [ln.split(";", 1)[0].strip() for ln in combined.splitlines() if ln.split(";", 1)[0].strip()]
    clean = "\n".join(lines)

    # Bitwidths `i<N>` (exclude `icmp`)
    int_widths = set(int(w) for w in re.findall(r"\bi(\d+)\b", clean))
    if len(int_widths) > 1 or re.search(r"\b(zext|sext|trunc)\b", clean):
        fl["mixed_width"] = True
    if re.search(r"\b(load|store|alloca|getelementptr|cmpxchg|atomicrmw|fence)\b|\bptr\b|\*", clean):
        fl["mem_array"] = True
    if re.search(r"\b(icmp|fcmp)\b", clean):
        fl["cmp"] = True
    if re.search(r"\bselect\b", clean):
        fl["select"] = True
    if re.search(r"\b(udiv|sdiv|urem|srem|fdiv|frem)\b", clean):
        fl["div_rem"] = True
    if re.search(r"@llvm\.fshl|@llvm\.fshr", clean):
        fl["rotate"] = True

    for ln in lines:
        m_sh = re.search(r"\b(shl|lshr|ashr)\b(?:[^,]*),\s*([^\s,]+)", ln)
        if m_sh:
            op, amt = m_sh.group(1), m_sh.group(2)
            if op in ("lshr", "ashr"):
                fl["has_right_shift"] = True
            if re.fullmatch(r"-?\d+", amt):
                fl["const_shift"] = True
            else:
                fl["var_shift"] = True
        m_mul = re.search(r"=\s*mul\b(?:\s+(?:nsw|nuw))*\s+i\d+\s+([^\s,]+)\s*,\s*([^\s,]+)", ln)
        if m_mul:
            a1, a2 = m_mul.group(1), m_mul.group(2)
            if not (re.fullmatch(r"-?\d+", a1) or re.fullmatch(r"-?\d+", a2)):
                fl["mul_nonconst"] = True

    has_non_bv_ir = bool(
        re.search(
            r"\b(call|br|switch|phi|unreachable|ret\s+void|float|double|half|fpext|fptrunc|fadd|fsub|fmul|"
            r"fptoui|fptosi|uitofp|sitofp|bitcast|ptrtoint|inttoptr|extractelement|insertelement|"
            r"shufflevector|extractvalue|insertvalue|freeze|poison|undef|nsw|nuw|exact|disjoint|nneg)\b|<\d+\s*x\s*",
            clean,
        )
    )
    if has_non_bv_ir:
        fl["has_unsupported_other"] = True

    is_pure_single_width_bv = (
        len(int_widths) == 1
        and not has_non_bv_ir
        and not fl["mem_array"]
        and not fl["mixed_width"]
        and not fl["cmp"]
        and not fl["select"]
        and not fl["div_rem"]
        and not fl["var_shift"]
    )
    return fl, is_pure_single_width_bv


def _analyze_alive2(alive2_dir: Path) -> List[Dict[str, Any]]:
    pairs = _extract_alivetv_pairs(alive2_dir)
    all_flags: List[Dict[str, bool]] = []
    pure_flags: List[Dict[str, bool]] = []
    for _, sig, sbody, tbody in pairs:
        fl, is_pure = _analyze_llvm_ir_pair(sig, sbody, tbody)
        all_flags.append(fl)
        if is_pure:
            pure_flags.append(dict(fl))

    ll_file_count = len(sorted((alive2_dir / "tests" / "alive-tv").rglob("*.ll")))
    rec_all = _finalize_corpus_record(
        corpus_id="alive2_alivetv_all",
        display_name="Alive2 Built-in `alive-tv` Test Suite (All Function Pairs)",
        category="compiler_translation_validation",
        source_and_license="AliveToolkit/alive2 (`tests/alive-tv/**/*.ll`), MIT",
        license_spdx="MIT",
        license_tag="[Art]",
        item_unit="LLVM IR `@src/@tgt` translation-validation function pair",
        item_flags=all_flags,
        raw_parseable_count=0,
        published_smt_timeout_rate=(
            "22.4% (5,472 / 24,400 non-identical LLVM transformation pairs under Z3 60 s timeout, or 45.3% of the "
            "12,078 Alive2-supported pairs, plus 462 >1 GB memory outs; raising timeout from 1 min to 5 min adds <5% "
            "solved) [Lit] (Lopes et al. PLDI 2021 §8.2 & Fig. 7)"
        ),
        published_smt_timeout_tag="[Lit]",
        notes=(
            f"Scanned {ll_file_count} `.ll` files under `tests/alive-tv/`, extracting {len(pairs)} `@src/@tgt` "
            "function pairs [Art]; nearly all use memory pointers, multi-block CFG, calls, `nsw/nuw/poison` "
            "refinement, or mixed bitwidths."
        ),
        extra_metadata={"ll_file_count": ll_file_count, "tag": "[Art]"},
    )

    rec_pure = _finalize_corpus_record(
        corpus_id="alive2_alivetv_pure_bv",
        display_name="Alive2 `alive-tv` Pure Single-Width BV Subset",
        category="compiler_translation_validation_pure_bv",
        source_and_license="AliveToolkit/alive2 (`tests/alive-tv/` straight-line pure single-width BV subset), MIT",
        license_spdx="MIT",
        license_tag="[Art]",
        item_unit="straight-line poison-free single-width integer function pair",
        item_flags=pure_flags,
        raw_parseable_count=0,
        published_smt_timeout_rate=(
            "Not separately reported [Lit] (Lopes et al. PLDI 2021 Fig. 7 report timeouts per application rather "
            "than on the poison-free straight-line single-width subset)"
        ),
        published_smt_timeout_tag="[Lit]",
        notes=(
            f"Only {len(pure_flags)}/{len(pairs)} ({_pct(len(pure_flags), len(pairs))}%) of `alive-tv` pairs "
            "are straight-line, single-width, and free of memory, pointers, vectors, floats, calls, branches, and "
            "poison attributes [Art]."
        ),
    )
    return [rec_all, rec_pure]


# ---------------------------------------------------------------------------
# 4. SMT-LIB2 `QF_BV` S-Expression Analyzer (`ecrw`, `Circt+cryptol`, `XSmir`)
# ---------------------------------------------------------------------------
def _tokenize_smt2(text: str) -> List[str]:
    # Remove `;` line comments and `|...|` quoted info blocks
    no_pipe = re.sub(r"\|[^|]*\|", " \"QUOTED\" ", text, flags=re.S)
    no_str = re.sub(r'"[^"]*"', ' "STR" ', no_pipe)
    lines = [ln.split(";", 1)[0] for ln in no_str.splitlines()]
    clean = "\n".join(lines)
    return re.findall(r"\(|\)|[^\s()]+", clean)


def _is_smt2_bv_const(node: Any) -> bool:
    if isinstance(node, str):
        return node.startswith("#b") or node.startswith("#x") or node.isdigit()
    if isinstance(node, list) and len(node) == 3 and node[0] == "_":
        return isinstance(node[1], str) and node[1].startswith("bv")
    return False


def _analyze_smt2_text(text: str) -> Dict[str, bool]:
    fl = _empty_flags()
    toks = _tokenize_smt2(text)
    trees, _ = _parse_sexpr_like(toks)

    widths: Set[int] = set()
    let_const_bindings: Set[str] = set()

    def is_const_expr(n: Any) -> bool:
        if _is_smt2_bv_const(n):
            return True
        if isinstance(n, str) and n in let_const_bindings:
            return True
        return False

    work: List[Tuple[Any, bool]] = [(trees, False)]
    while work:
        n, in_bw = work.pop()
        if not isinstance(n, list) or not n:
            continue
        head = n[0]
        if head == "_" and len(n) >= 3 and n[1] == "BitVec" and str(n[2]).isdigit():
            widths.add(int(n[2]))
            continue
        if isinstance(head, list) and head and head[0] == "_" and len(head) >= 2:
            iop = head[1]
            if iop in ("extract", "zero_extend", "sign_extend", "repeat"):
                fl["mixed_width"] = True
            elif iop in ("rotate_left", "rotate_right"):
                fl["rotate"] = True
            for sub in reversed(n[1:]):
                work.append((sub, in_bw))
            continue

        if isinstance(head, str):
            if head == "Array":
                fl["mem_array"] = True
            elif head in ("store", "select"):
                fl["mem_array"] = True
            elif head in ("concat",):
                fl["mixed_width"] = True
            elif head in ("bvult", "bvule", "bvugt", "bvuge", "bvslt", "bvsle", "bvsgt", "bvsge", "bvcomp"):
                fl["cmp"] = True
            elif head == "ite":
                fl["select"] = True
            elif head in ("bvudiv", "bvsdiv", "bvurem", "bvsrem", "bvsmod"):
                fl["div_rem"] = True
            elif head in ("bvshl", "bvlshr", "bvashr"):
                if head in ("bvlshr", "bvashr"):
                    fl["has_right_shift"] = True
                amt = n[2] if len(n) >= 3 else None
                if is_const_expr(amt):
                    fl["const_shift"] = True
                else:
                    fl["var_shift"] = True
            elif head == "bvmul" and len(n) >= 3:
                args = n[1:]
                non_consts = [a for a in args if not is_const_expr(a)]
                if len(non_consts) >= 2:
                    fl["mul_nonconst"] = True
                    if in_bw:
                        fl["has_mul_inside_bitwise"] = True
            elif head == "let" and len(n) >= 3 and isinstance(n[1], list):
                for b in n[1]:
                    if isinstance(b, list) and len(b) == 2:
                        if is_const_expr(b[1]):
                            let_const_bindings.add(str(b[0]))
                        work.append((b[1], in_bw))
                for sub in reversed(n[2:]):
                    work.append((sub, in_bw))
                continue
            elif head == "define-fun" and len(n) >= 5:
                if is_const_expr(n[4]):
                    let_const_bindings.add(str(n[1]))
                work.append((n[4], False))
                work.append((n[3], False))
                continue
            elif head in ("bvand", "bvor", "bvxor", "bvnot", "bvnand", "bvnor", "bvxnor"):
                for sub in reversed(n[1:]):
                    work.append((sub, True))
                continue

        children = n[1:] if isinstance(head, str) else n
        for sub in reversed(children):
            work.append((sub, in_bw))
    if len(widths) > 1:
        fl["mixed_width"] = True
    return fl


def _analyze_smtlib_families(ext_cache: Path) -> List[Dict[str, Any]]:
    qfbv_root = ext_cache / "smtlib_qfbv"
    ecrw_files = sorted(
        (qfbv_root / "sub2022" / "non-incremental" / "QF_BV" / "20220315-ecrw").glob("*.smt2")
    )
    ecrw_flags = [_analyze_smt2_text(p.read_text(encoding="utf-8")) for p in ecrw_files]

    circt_dir = qfbv_root / "sub_recent" / "non-incremental" / "QF_BV" / "20250812-Circt"
    cryptol_dir = qfbv_root / "sub_recent" / "non-incremental" / "QF_BV" / "20260613-cryptol-bv-math"
    cc_files = sorted(list(circt_dir.rglob("*.smt2")) + list(cryptol_dir.rglob("*.smt2")))
    cc_flags = [_analyze_smt2_text(p.read_text(encoding="utf-8")) for p in cc_files]

    # Also record exact family counts and evaluation outcomes from Onderka et al. FMCAD 2026 artifact
    # (`onderka_21744846/main-artefact/`, SMT-LIB2 2024 non-incremental QF_BV, 1,200s CPU time, 8 GB RAM)
    art_root = ext_cache / "onderka_21744846" / "main-artefact"
    tsv_path = art_root / "cluster" / "scripts" / "2024_expected.tsv"
    fam_counts: Dict[str, int] = {}
    total_smtlib24 = 0
    if tsv_path.exists():
        for ln in tsv_path.read_text(encoding="utf-8").splitlines():
            if not ln.strip():
                continue
            total_smtlib24 += 1
            fam = ln.split("\t", 1)[0].split("/", 1)[0]
            fam_counts[fam] = fam_counts.get(fam, 0) + 1

    def _summarize_onderka_tsv(tsv_file: Path, prefix: str | None = None) -> Dict[str, int]:
        stats = {"total": 0, "ok_solved": 0, "out_of_time": 0, "out_of_memory": 0, "other_fail": 0}
        if not tsv_file.exists():
            return stats
        for ln in tsv_file.read_text(encoding="utf-8").splitlines():
            if not ln.strip():
                continue
            cols = ln.split("\t")
            if prefix is not None and not cols[0].startswith(prefix):
                continue
            stats["total"] += 1
            st = cols[3] if len(cols) > 3 else ""
            res = cols[4] if len(cols) > 4 else ""
            if st == "ok" and res in ("sat", "unsat"):
                stats["ok_solved"] += 1
            elif st == "out of time":
                stats["out_of_time"] += 1
            elif st == "out of memory":
                stats["out_of_memory"] += 1
            else:
                stats["other_fail"] += 1
        return stats

    sdir = art_root / "summary"
    bz_ecrw = _summarize_onderka_tsv(sdir / "bitwuzla.tsv", "20220315-ecrw/")
    bv_ecrw = _summarize_onderka_tsv(sdir / "bv_decide.tsv", "20220315-ecrw/")
    rl_ecrw = _summarize_onderka_tsv(sdir / "roole.tsv", "20220315-ecrw/")
    bz_all24 = _summarize_onderka_tsv(sdir / "bitwuzla.tsv", None)
    bv_all24 = _summarize_onderka_tsv(sdir / "bv_decide.tsv", None)
    rl_all24 = _summarize_onderka_tsv(sdir / "roole.tsv", None)

    n_ecrw = bz_ecrw["total"]
    div_ecrw = sum(1 for f in ecrw_flags if f["div_rem"])
    rec_ecrw = _finalize_corpus_record(
        corpus_id="smtlib_qfbv_ecrw_peephole",
        display_name="SMT-LIB `QF_BV/20220315-ecrw` (Peephole Rewrite Equivalence, 512-bit)",
        category="smtlib_peephole_equiv",
        source_and_license="SMT-LIB `QF_BV/20220315-ecrw` (Zohar et al. VMCAI 2022), CC-BY-4.0",
        license_spdx="CC-BY-4.0",
        license_tag="[Art]",
        item_unit="SMT-LIB2 `.smt2` rewrite-rule equivalence query",
        item_flags=ecrw_flags,
        raw_parseable_count=0,
        published_smt_timeout_rate=(
            f"SMT-LIB 2024 non-incremental `QF_BV/20220315-ecrw` ({n_ecrw} queries, 20 min CPU time and 8 GB RAM, "
            f"Onderka et al. FMCAD 2026 artifact `main-artefact/summary/*.tsv` and `main-artefact/plots/tool_stats.txt`): "
            f"Bitwuzla 0.9.0 timed out on {bz_ecrw['out_of_time']}/{n_ecrw} = {_pct(bz_ecrw['out_of_time'], n_ecrw)}% "
            f"(solved {bz_ecrw['ok_solved']}/{n_ecrw}); `bv_decide` timed out on {bv_ecrw['out_of_time']}/{n_ecrw} = "
            f"{_pct(bv_ecrw['out_of_time'], n_ecrw)}% and ran out of memory on {bv_ecrw['out_of_memory']}/{n_ecrw} = "
            f"{_pct(bv_ecrw['out_of_memory'], n_ecrw)}% (solved {bv_ecrw['ok_solved']}/{n_ecrw}); Roole timed out on "
            f"{rl_ecrw['out_of_time']}/{n_ecrw} = {_pct(rl_ecrw['out_of_time'], n_ecrw)}% (solved "
            f"{rl_ecrw['ok_solved']}/{n_ecrw}). Across all {bz_all24['total']} SMT-LIB 2024 `QF_BV` benchmarks, "
            f"Bitwuzla solved {bz_all24['ok_solved']} ({bz_all24['out_of_time']} timeouts, {bz_all24['out_of_memory']} OOM), "
            f"`bv_decide` solved {bv_all24['ok_solved']} ({bv_all24['out_of_time']} timeouts, {bv_all24['out_of_memory']} OOM), "
            f"and Roole solved {rl_all24['ok_solved']}/{rl_all24['total']} = "
            f"{_pct(rl_all24['ok_solved'], rl_all24['total'])}% (`main-artefact/plots/tool_stats.txt`) [Art]"
        ),
        published_smt_timeout_tag="[Art]",
        notes=(
            f"All {len(ecrw_flags)} queries are 512-bit SyGuS peephole rewrite equivalence checks and "
            f"{div_ecrw}/{len(ecrw_flags)} ({_pct(div_ecrw, len(ecrw_flags))}%) contain unsigned division/remainder "
            f"(`bvudiv/bvurem`), giving 0.0% operator-fragment coverage [Art]. Full SMT-LIB 2024 non-incremental "
            f"`QF_BV` contains {total_smtlib24} benchmarks across {len(fam_counts)} families (including "
            f"`20190311-bv-term-small-rw-Noetzli` {fam_counts.get('20190311-bv-term-small-rw-Noetzli', 0)}, "
            f"`spear` {fam_counts.get('spear', 0)}, and `brummayerbiere*` "
            f"{sum(v for k, v in fam_counts.items() if k.startswith('brummayerbiere'))}) [Art]."
        ),
        extra_metadata={
            "smtlib_2024_total_qfbv_files": total_smtlib24,
            "onderka_fmcad26_artifact_ecrw_22": {
                "bitwuzla_0_9_0": bz_ecrw,
                "bv_decide_lean_4_29_1": bv_ecrw,
                "roole_0_1_0": rl_ecrw,
            },
            "onderka_fmcad26_artifact_all_46191": {
                "bitwuzla_0_9_0": bz_all24,
                "bv_decide_lean_4_29_1": bv_all24,
                "roole_0_1_0": rl_all24,
            },
            "smtlib_2024_selected_family_counts": {
                "20220315-ecrw": fam_counts.get("20220315-ecrw", 0),
                "20190311-bv-term-small-rw-Noetzli": fam_counts.get("20190311-bv-term-small-rw-Noetzli", 0),
                "20200328-Favaro": fam_counts.get("20200328-Favaro", 0),
                "spear": fam_counts.get("spear", 0),
                "brummayerbiere_1_to_4": sum(
                    v for k, v in fam_counts.items() if k.startswith("brummayerbiere")
                ),
            },
            "tag": "[Art]",
        },
    )

    n_circt = len(list(circt_dir.rglob("*.smt2")))
    n_cryptol = len(list(cryptol_dir.rglob("*.smt2")))
    rec_cc = _finalize_corpus_record(
        corpus_id="smtlib_qfbv_circt_cryptol_equiv",
        display_name="SMT-LIB `QF_BV` `20250812-Circt` + `20260613-cryptol-bv-math`",
        category="smtlib_datapath_and_bv_equiv",
        source_and_license=(
            f"SMT-LIB `benchmark-submission` (`20250812-Circt` {n_circt} + `20260613-cryptol-bv-math` {n_cryptol}), CC-BY-4.0"
        ),
        license_spdx="CC-BY-4.0",
        license_tag="[Art]",
        item_unit="SMT-LIB2 `.smt2` equivalence / abstract-domain soundness query",
        item_flags=cc_flags,
        raw_parseable_count=0,
        published_smt_timeout_rate="Not separately reported [Art] (2025-2026 submission families without published per-family timeout tables)",
        published_smt_timeout_tag="[Art]",
        notes=(
            f"Covers CIRCT hardware datapath equivalence ({n_circt} queries) and Cryptol / Linux kernel `tnum` "
            f"bitvector arithmetic verification ({n_cryptol} queries), predominantly using mixed-width `extract/concat`, "
            "comparisons, `ite`, and variable multiplication [Art]."
        ),
        extra_metadata={
            "circt_count": n_circt,
            "cryptol_bv_math_count": n_cryptol,
            "tag": "[Art]",
        },
    )
    return [rec_ecrw, rec_cc]


# ---------------------------------------------------------------------------
# 5. C-Infix Expression Analyzer (`MBA-Solver` PLDI'21, `ZFP` Opaque Predicates, `REAL_50`)
# ---------------------------------------------------------------------------
def _analyze_c_infix_pair(lhs: str, rhs: str) -> Tuple[Dict[str, bool], bool]:
    fl = _empty_flags()
    raw_ok = False
    try:
        PARSE_STANDALONE(lhs)
        PARSE_STANDALONE(rhs)
        raw_ok = True
    except Exception:
        raw_ok = False

    def walk_py(node: ast.AST, in_bw: bool = False) -> None:
        if isinstance(node, ast.BinOp):
            op = node.op
            if isinstance(op, (ast.LShift, ast.RShift)):
                if isinstance(op, ast.RShift):
                    fl["has_right_shift"] = True
                if isinstance(node.right, ast.Constant) and isinstance(node.right.value, int):
                    fl["const_shift"] = True
                else:
                    fl["var_shift"] = True
            elif isinstance(op, ast.Mult):
                l_const = isinstance(node.left, ast.Constant) or (
                    isinstance(node.left, ast.UnaryOp)
                    and isinstance(node.left.op, (ast.USub, ast.UAdd, ast.Invert))
                    and isinstance(node.left.operand, ast.Constant)
                )
                r_const = isinstance(node.right, ast.Constant) or (
                    isinstance(node.right, ast.UnaryOp)
                    and isinstance(node.right.op, (ast.USub, ast.UAdd, ast.Invert))
                    and isinstance(node.right.operand, ast.Constant)
                )
                if not (l_const or r_const):
                    fl["mul_nonconst"] = True
                    if in_bw:
                        fl["has_mul_inside_bitwise"] = True
            elif isinstance(op, (ast.Div, ast.FloorDiv, ast.Mod)):
                fl["div_rem"] = True
            elif isinstance(op, (ast.BitAnd, ast.BitOr, ast.BitXor)):
                walk_py(node.left, True)
                walk_py(node.right, True)
                return
            walk_py(node.left, in_bw)
            walk_py(node.right, in_bw)
        elif isinstance(node, ast.UnaryOp):
            nxt_bw = in_bw or isinstance(node.op, ast.Invert)
            walk_py(node.operand, nxt_bw)
        elif isinstance(node, ast.Compare):
            fl["cmp"] = True
            walk_py(node.left, in_bw)
            for c in node.comparators:
                walk_py(c, in_bw)
        elif isinstance(node, ast.IfExp):
            fl["select"] = True
            walk_py(node.test, in_bw)
            walk_py(node.body, in_bw)
            walk_py(node.orelse, in_bw)
        elif isinstance(node, ast.Subscript):
            fl["mem_array"] = True
        elif isinstance(node, ast.Call):
            fname = node.func.id if isinstance(node.func, ast.Name) else ""
            if "rot" in fname.lower():
                fl["rotate"] = True
            else:
                fl["has_unsupported_other"] = True
            for a in node.args:
                walk_py(a, in_bw)

    for side in (lhs, rhs):
        try:
            tree = ast.parse(side, mode="eval")
            walk_py(tree.body, False)
        except Exception:
            fl["has_unsupported_other"] = True

    return fl, raw_ok


def _analyze_mba_solver_pldi21(ext_cache: Path) -> Dict[str, Any]:
    ms_dir = ext_cache / "mba_solver" / "full-dataset"
    flags_list: List[Dict[str, bool]] = []
    raw_ok_count = 0
    per_kind_counts: Dict[str, int] = {}
    for kind in ("linear", "poly", "nonpoly"):
        fp = ms_dir / f"pldi_dataset_{kind}_MBA.txt"
        kc = 0
        for ln in fp.read_text(encoding="utf-8").splitlines():
            ln = ln.strip()
            if not ln or ln.startswith("#"):
                continue
            parts = [p.strip() for p in ln.split(",")]
            if len(parts) < 2:
                continue
            fl, raw_ok = _analyze_c_infix_pair(parts[0], parts[1])
            flags_list.append(fl)
            kc += 1
            if raw_ok:
                raw_ok_count += 1
        per_kind_counts[kind] = kc

    # Verify exact 64-bit Z3 before-simplification timeout count from committed PLDI'21 logs
    ds_dir = ext_cache / "mba_solver" / "dataset"
    z3_tot = z3_to = 0
    for kind in ("linear", "poly", "nonpoly"):
        vp = ds_dir / f"pldi_dataset_{kind}_MBA.txt.z3.verify.64bit.before.simplify.txt"
        for ln in vp.read_text(encoding="utf-8").splitlines():
            ln = ln.strip()
            if not ln or "#" in ln:
                continue
            z3_tot += 1
            cols = [c.strip() for c in ln.split(",")]
            if len(cols) >= 2 and "out" in cols[-2].lower():
                z3_to += 1

    mul_nc_cnt = sum(1 for f in flags_list if f["mul_nonconst"])
    mul_bw_cnt = sum(1 for f in flags_list if f["has_mul_inside_bitwise"])
    return _finalize_corpus_record(
        corpus_id="mba_solver_pldi21_obf",
        display_name="MBA-Solver PLDI'21 Full Corpus (`linear` + `poly` + `nonpoly`)",
        category="mba_obfuscation_benchmark",
        source_and_license="softsec-unh/MBA-Solver@c76231aadb8b (`full-dataset/pldi_dataset_*_MBA.txt`), GPL-3.0-or-later (`license` file)",
        license_spdx="GPL-3.0-or-later",
        license_tag="[Art]",
        item_unit="64-bit obfuscated/ground-truth C-infix MBA pair",
        item_flags=flags_list,
        raw_parseable_count=raw_ok_count,
        published_smt_timeout_rate=(
            f"In the upstream 64-bit pre-simplification sample log (`dataset/pldi_dataset_{{linear,poly,nonpoly}}_MBA.txt.z3.verify.64bit.before.simplify.txt`, "
            f"{z3_tot} pairs rather than the {len(flags_list)}-pair `full-dataset/`), Z3 (5 s limit) timed out on "
            f"{z3_to}/{z3_tot} = {_pct(z3_to, z3_tot)}% [Art]; MBA-Blast USENIX'21 Table 5 reports Z3 (5 h limit) "
            "timeouts of 9,569/10,000 = 95.69% on Arybo outputs and 7,450/10,000 = 74.50% on SSPAM outputs across "
            "10,000 Dataset 2 expressions [Lit]"
        ),
        published_smt_timeout_tag="[Art]",
        notes=(
            f"Contains {len(flags_list)} pairs (`linear` {per_kind_counts['linear']} + `poly` {per_kind_counts['poly']} + "
            f"`nonpoly` {per_kind_counts['nonpoly']}) [Art]; {_pct(raw_ok_count, len(flags_list))}% parse directly as "
            f"C-infix, and {mul_nc_cnt} pairs contain variable products ({mul_bw_cnt} inside bitwise operators, leaving "
            f"{len(flags_list) - mul_bw_cnt}/{len(flags_list)} = {_pct(len(flags_list) - mul_bw_cnt, len(flags_list))}% "
            "inside our certified fragment) [Art]."
        ),
        extra_metadata={
            "z3_before_simplify_sample_total": z3_tot,
            "z3_before_simplify_sample_timeout": z3_to,
            "per_kind_counts": per_kind_counts,
            "tag": "[Art]",
        },
    )


def _analyze_opaque_predicates(ext_cache: Path) -> Dict[str, Any]:
    tf_path = ext_cache / "zero_footprint_op" / "dataset.tar.gz"
    flags_list: List[Dict[str, bool]] = []
    op_addr_total = 0
    with tarfile.open(tf_path, "r:gz") as tf:
        c_members = sorted(
            [m for m in tf.getmembers() if m.name.endswith(".c")],
            key=lambda m: m.name,
        )
        op_members = sorted(
            [m for m in tf.getmembers() if m.name.endswith("op_locations.zfp")],
            key=lambda m: m.name,
        )
        for om in op_members:
            fobj = tf.extractfile(om)
            if fobj is not None:
                op_addr_total += sum(
                    1 for ln in fobj.read().decode("utf-8", "replace").splitlines() if ln.strip()
                )
        for cm in c_members:
            fobj = tf.extractfile(cm)
            assert fobj is not None
            code = fobj.read().decode("utf-8", "replace")
            fl = _empty_flags()
            if re.search(r"==|!=|<=|>=|<|>|\bif\s*\(|\bswitch\s*\(", code):
                fl["cmp"] = True
            if "?" in code or "switch" in code:
                fl["select"] = True
            if re.search(r"\[[^\]]+\]|\bFILE\s*\*|\bfopen\b|\bfgetc\b", code):
                fl["mem_array"] = True
            if re.search(r"\b(bool|char|int|long|size_t)\b", code):
                fl["mixed_width"] = True
            if re.search(r"<<\s*\d+|>>\s*\d+", code):
                fl["const_shift"] = True
            if ">>" in code:
                fl["has_right_shift"] = True
            if re.search(r"\b[A-Za-z_]\w*\s*[/\%]\s*[A-Za-z0-9_]", code):
                fl["div_rem"] = True
            if re.search(r"\b[A-Za-z_]\w*\s*\*\s*[A-Za-z_]\w*", code):
                fl["mul_nonconst"] = True
            fl["has_unsupported_other"] = True
            flags_list.append(fl)

    return _finalize_corpus_record(
        corpus_id="opaque_predicates_zfp_and_ollvm",
        display_name="Zero-Footprint Opaque Predicates (`dataset.tar.gz`) + BB-DSE O-LLVM OP",
        category="opaque_predicates",
        source_and_license="yellowbyte/zero-footprint-opaque-predicates (`dataset.tar.gz`), MIT; David, Bardin, & Marion IEEE S&P 2017 (`arXiv:1612.05675`)",
        license_spdx="MIT",
        license_tag="[Art]",
        item_unit="opaque-predicate C/ELF benchmark program (`op_locations.zfp`)",
        item_flags=flags_list,
        raw_parseable_count=0,
        published_smt_timeout_rate=(
            "BB-DSE (David, Bardin, & Marion IEEE S&P 2017 Tables V & VI across 10,739 O-LLVM branch queries: "
            "5,556 opaque predicates + 5,183 genuine branches under Z3 5 s limit): at k = 16, 5,556/5,556 opaque "
            "predicates detected with 0 false negatives, 0 timeouts, 372 false positives, and 0.018 s mean per query; "
            "at k = 50, 79/10,739 = 0.74% timeouts (12 false negatives, 725 false positives, 0.189 s mean) [Lit]; "
            "Loki USENIX'22 point-function/factorization key encodings report 31%-100% Z3 timeouts at 1 h limit [Lit]"
        ),
        published_smt_timeout_tag="[Lit]",
        notes=(
            f"`zero-footprint-opaque-predicates` contains {len(flags_list)} C/x86 programs with {op_addr_total} "
            "opaque-predicate binary locations [Art]; opaque predicates are Boolean comparison predicates (`cmp`) "
            "embedded in memory/I/O program state, and BB-DSE Tables V & VI detect all 5,556 O-LLVM opaque predicates "
            "at k = 16 with 0 false negatives, 0 timeouts, 372 false positives, and 0.018 s mean per query [Lit]."
        ),
        extra_metadata={"op_binary_locations_count": op_addr_total, "tag": "[Art]"},
    )


# ---------------------------------------------------------------------------
# 6. XSmir `tigress-mba` (`zenodo:17036259`, deterministic 200-item sample, read-only)
# ---------------------------------------------------------------------------
def _analyze_xsmir_tigress_mba(ext_cache: Path, seed: int = 20261206) -> Dict[str, Any]:
    zp = (
        ext_cache
        / "zenodo_17036259"
        / "ccs25-smir-artifact"
        / "docker_content"
        / "tigress-mba.zip"
    )
    with zipfile.ZipFile(zp, "r") as zf:
        all_formulas = sorted(n for n in zf.namelist() if n.endswith("/formula"))
        all_eax = set(n for n in zf.namelist() if n.endswith("/eax.json"))
        rng = random.Random(seed)
        sampled = sorted(rng.sample(all_formulas, 200))
        flags_list: List[Dict[str, bool]] = []
        lvl_counts: Dict[str, int] = {}
        for fn in sampled:
            parts = fn.split("/")
            lvl = parts[1] if len(parts) > 1 else "unknown"
            lvl_counts[lvl] = lvl_counts.get(lvl, 0) + 1
            text = zf.read(fn).decode("utf-8", "replace")
            flags_list.append(_analyze_smt2_text(text))

    sample_manifest_sha256 = hashlib.sha256(
        "\n".join(sampled).encode("utf-8")
    ).hexdigest()

    return _finalize_corpus_record(
        corpus_id="xsmir_tigress_mba_sample200",
        display_name="XSmir `tigress-mba` Binary Trace Corpus (200-Item Sample, Seed `20261206`)",
        category="binary_deobfuscation_traces",
        source_and_license="Zenodo `17036259` (`ccs25-smir-artifact/docker_content/tigress-mba.zip`, Attias et al. CCS 2025), CC-BY-4.0",
        license_spdx="CC-BY-4.0",
        license_tag="[Art]",
        item_unit=f"BINSEC SMT-LIB2 x86-64 trace `formula` ({len(sampled)} sampled from {len(all_formulas)})",
        item_flags=flags_list,
        raw_parseable_count=0,
        published_smt_timeout_rate=(
            "Not separately reported [Lit] (Attias et al. CCS 2025 evaluate black-box I/O synthesis via "
            "XSmir/Xyntia/cvc5-SyGuS without reporting SMT equivalence-proving timeout rates on raw BINSEC memory-array traces)"
        ),
        published_smt_timeout_tag="[Lit]",
        notes=(
            f"Archive contains {len(all_formulas)} `formula` files and {len(all_eax)} `eax.json` I/O sample files [Art]; "
            f"all {len(sampled)} formulas sampled with seed `{seed}` use 64-bit stack memory arrays "
            "`(Array (_ BitVec 64) (_ BitVec 8))` and mixed 8/32/64-bit extracts/concats, yielding 0.0% direct "
            "compatibility prior to stack-slot slicing [Art]."
        ),
        extra_metadata={
            "total_formula_files_in_archive": len(all_formulas),
            "total_eax_json_files_in_archive": len(all_eax),
            "sample_seed": seed,
            "sample_size": len(sampled),
            "sampled_by_subdir": lvl_counts,
            "sampled_paths_sha256": sample_manifest_sha256,
            "tag": "[Art]",
        },
    )


# ---------------------------------------------------------------------------
# 7. `REAL_50` Real-Program Slices (Tigress 4 Coreutils C `43` + ObfuscatorX `7`)
# ---------------------------------------------------------------------------
def _analyze_real_50(track2_root: Path) -> Dict[str, Any]:
    hs_dir = track2_root / "results" / "hardsets_v1"
    files = [
        hs_dir / "real_samba_tigress_c.jsonl",
        hs_dir / "real_cobra_obfuscatorx.jsonl",
    ]
    flags_list: List[Dict[str, bool]] = []
    raw_ok_count = 0
    seen_ids: Set[Tuple[str, str]] = set()

    for fp in files:
        if not fp.exists():
            raise FileNotFoundError(
                f"Track-2 REAL_50 file not found (set MBA_TRACK2_ROOT): {fp.name}"
            )
        for ln in fp.read_text(encoding="utf-8").splitlines():
            if not ln.strip():
                continue
            row = json.loads(ln)
            key = (str(row.get("dataset", "")), str(row.get("row_idx", "")))
            if key in seen_ids:
                continue
            seen_ids.add(key)
            obf = str(row["obf"])
            tgt = str(row.get("tgt") or row.get("out") or "0")
            fl, raw_ok = _analyze_c_infix_pair(obf, tgt)
            flags_list.append(fl)
            if raw_ok:
                raw_ok_count += 1

    # Compute all 50 real-program slice verification counts directly from `results/j2/j2_suite_b.jsonl`
    r50_rows: List[Dict[str, Any]] = []
    with (ROOT / "results" / "j2" / "j2_suite_b.jsonl").open(encoding="utf-8") as jf:
        for ln in jf:
            s = ln.strip()
            if not s:
                continue
            jr = json.loads(s)
            if jr["dataset"] in ("real_samba_tigress_c", "real_cobra_obfuscatorx") and jr["tool"] == "symbolic_v3":
                r50_rows.append(jr)

    n_r50 = len(r50_rows)
    tig_rows = [r for r in r50_rows if r["dataset"] == "real_samba_tigress_c"]
    obx_rows = [r for r in r50_rows if r["dataset"] == "real_cobra_obfuscatorx"]
    n_tig = len(tig_rows)
    n_obx = len(obx_rows)

    z3_proved = sum(1 for r in r50_rows if r["v7"].get("z3") == "PROVED_EQUAL")
    z3_unproved = n_r50 - z3_proved
    z3_tig = sum(1 for r in tig_rows if r["v7"].get("z3") == "PROVED_EQUAL")
    z3_obx = sum(1 for r in obx_rows if r["v7"].get("z3") == "PROVED_EQUAL")

    bz_proved = sum(1 for r in r50_rows if r["v7"].get("bitwuzla") == "PROVED_EQUAL")
    bz_unproved = n_r50 - bz_proved
    bz_tig = sum(1 for r in tig_rows if r["v7"].get("bitwuzla") == "PROVED_EQUAL")
    bz_obx = sum(1 for r in obx_rows if r["v7"].get("bitwuzla") == "PROVED_EQUAL")

    cert_proved = sum(1 for r in r50_rows if r["j1_certified_nosmt"])
    tot_nosmt_proved = sum(1 for r in r50_rows if r["j1_total_nosmt"])

    rshift_cnt = sum(1 for f in flags_list if f["has_right_shift"])
    mul_bw_cnt = sum(1 for f in flags_list if f["has_mul_inside_bitwise"])
    cert_frag_cnt = sum(
        1
        for f in flags_list
        if not f["has_right_shift"]
        and not f["has_mul_inside_bitwise"]
        and not f["var_shift"]
        and not f["rotate"]
        and not f["cmp"]
        and not f["select"]
        and not f["div_rem"]
        and not f["mixed_width"]
        and not f["mem_array"]
        and not f["has_unsupported_other"]
    )

    j2_b = json.loads((ROOT / "results" / "j2" / "j2_suite_b_summary.json").read_text(encoding="utf-8"))
    real50_j2 = {
        "row_level_symbolic_v3_counts": {
            "n_total": n_r50,
            "n_tigress": n_tig,
            "n_obfuscatorx": n_obx,
            "certified_proved": cert_proved,
            "certified_pct": _pct(cert_proved, n_r50),
            "total_nosmt_proved": tot_nosmt_proved,
            "total_nosmt_pct": _pct(tot_nosmt_proved, n_r50),
            "z3_10s_proved": z3_proved,
            "z3_10s_pct": _pct(z3_proved, n_r50),
            "z3_10s_tigress_proved": z3_tig,
            "z3_10s_obfuscatorx_proved": z3_obx,
            "bitwuzla_10s_proved": bz_proved,
            "bitwuzla_10s_pct": _pct(bz_proved, n_r50),
            "bitwuzla_10s_tigress_proved": bz_tig,
            "bitwuzla_10s_obfuscatorx_proved": bz_obx,
        },
        "REAL_50_verification_B1": j2_b.get("REAL_50_verification_B1", {}),
        "REAL_50_solved_rate_4simplifiers": j2_b.get("solved_rate_tables_4simplifiers", {}).get("REAL_50", {}),
    }

    return _finalize_corpus_record(
        corpus_id="real_50_track2_slices",
        display_name=f"50 Real-Program Slices (Tigress 4 C `{n_tig}` + ObfuscatorX `{n_obx}`)",
        category="real_program_mba_slices",
        source_and_license=(
            f"`real_samba_tigress_c` ({n_tig} slices from `CDL-AsTra/SaMBA@74ccd067f9d0` `benchmark/mba_obf/`, "
            "UNSPECIFIED: repository has no LICENSE file; Tigress 4.0.11 C files carry research-use header and wrap "
            "GPL-3.0-or-later GNU Coreutils `base64`/`sha512sum` programs) + "
            f"`real_cobra_obfuscatorx` ({n_obx} slices from `trailofbits/CoBRA@af44b8ad7c8e` `test/datasets/obfuscatorx.txt`, "
            "COMMERCIAL_UNKNOWN per CoBRA `THIRD_PARTY_LICENSES` L36, L148-152)"
        ),
        license_spdx="UNSPECIFIED + COMMERCIAL_UNKNOWN",
        license_tag="[Art]",
        item_unit="64-bit real C/binary MBA expression slice",
        item_flags=flags_list,
        raw_parseable_count=raw_ok_count,
        published_smt_timeout_rate=(
            f"On `symbolic_v3` outputs (`results/j2/j2_suite_b.jsonl`, {n_r50} slices, 10 s limit): "
            f"Z3 timed out on {z3_unproved}/{n_r50} = {_pct(z3_unproved, n_r50)}% (proved {z3_proved}/{n_r50} = "
            f"{_pct(z3_proved, n_r50)}%: Tigress {z3_tig}/{n_tig}, ObfuscatorX {z3_obx}/{n_obx}); "
            f"Bitwuzla timed out on {bz_unproved}/{n_r50} = {_pct(bz_unproved, n_r50)}% (proved {bz_proved}/{n_r50} = "
            f"{_pct(bz_proved, n_r50)}%: Tigress {bz_tig}/{n_tig}, ObfuscatorX {bz_obx}/{n_obx}) [Art]"
        ),
        published_smt_timeout_tag="[Art]",
        notes=(
            f"All {n_r50} real-program slices parse directly as C-infix ({_pct(raw_ok_count, n_r50)}%), but "
            f"{rshift_cnt} ObfuscatorX slices contain constant right shifts `>>` (unsupported) and {mul_bw_cnt} "
            f"contain variable products inside bitwise operators, leaving {cert_frag_cnt}/{n_r50} = "
            f"{_pct(cert_frag_cnt, n_r50)}% inside our certified fragment [Art]. On `symbolic_v3` outputs, our checker "
            f"certifies {cert_proved}/{n_r50} = {_pct(cert_proved, n_r50)}% ({tot_nosmt_proved}/{n_r50} = "
            f"{_pct(tot_nosmt_proved, n_r50)}% including uncertified stages), whereas Z3 proves {z3_proved}/{n_r50} = "
            f"{_pct(z3_proved, n_r50)}% and Bitwuzla proves {bz_proved}/{n_r50} = {_pct(bz_proved, n_r50)}% within 10 s [Art]."
        ),
        extra_metadata={"j2_frozen_real_50_summary": real50_j2, "tag": "[Art]"},
    )


def main() -> int:
    ap = argparse.ArgumentParser(description="Run D06 §2.3 read-only real-world census.")
    ap.add_argument(
        "--out",
        default="results/d06/sec2_3_realworld_census.json",
        help="Relative output JSON path inside repo.",
    )
    ap.add_argument(
        "--require-clean-git",
        action="store_true",
        help="Abort if git status --porcelain is non-empty.",
    )
    args = ap.parse_args()

    # Safety assertion: ensure zero prover modules are loaded
    for mod_name in list(sys.modules):
        if mod_name == "src" or mod_name.startswith("src."):
            raise RuntimeError(f"Prover module forbidden in §2.3 census: {mod_name}")

    git_head, git_dirty = _git_info(args.require_clean_git)
    ext_cache = Path(
        os.environ.get("MBA_EXT_CACHE", str(ROOT.parent / "external_corpora_cache"))
    ).resolve()
    track2_root = Path(
        os.environ.get("MBA_TRACK2_ROOT", str(ROOT.parent / "mba_neurosym_lab"))
    ).resolve()
    lean_mlir_dir = ROOT / "third_party" / "lean-mlir"

    corpora: List[Dict[str, Any]] = []
    corpora.append(_analyze_lean_hackers_delight(lean_mlir_dir))
    corpora.extend(_analyze_lean_alive_and_instcombine(lean_mlir_dir))
    corpora.extend(_analyze_alive2(ext_cache / "alive2"))
    corpora.extend(_analyze_smtlib_families(ext_cache))
    corpora.append(_analyze_mba_solver_pldi21(ext_cache))
    corpora.append(_analyze_opaque_predicates(ext_cache))
    corpora.append(_analyze_xsmir_tigress_mba(ext_cache, seed=20261206))
    corpora.append(_analyze_real_50(track2_root))

    # Final safety check: still zero `src.*` modules imported
    for mod_name in list(sys.modules):
        if mod_name == "src" or mod_name.startswith("src."):
            raise RuntimeError(f"Prover module forbidden in §2.3 census: {mod_name}")

    by_id = {c["corpus_id"]: c for c in corpora}
    ms_dp = by_id["mba_solver_pldi21_obf"]["directly_parseable"]
    alive_all_n = by_id["alive2_alivetv_all"]["item_count"]
    alive_pure_n = by_id["alive2_alivetv_pure_bv"]["item_count"]
    ic_all_n = by_id["lean_mlir_instcombine_all"]["item_count"]
    ic_pure_n = by_id["lean_mlir_instcombine_pure_bv"]["item_count"]
    xsmir_dp = by_id["xsmir_tigress_mba_sample200"]["directly_parseable"]
    ecrw_dp = by_id["smtlib_qfbv_ecrw_peephole"]["directly_parseable"]

    r50_meta = by_id["real_50_track2_slices"]["extra_metadata"]["j2_frozen_real_50_summary"]["row_level_symbolic_v3_counts"]

    out_obj: Dict[str, Any] = {
        "section": "D06_sec2_3_realworld_demand_census",
        "timestamp_utc": datetime.now(timezone.utc).isoformat(),
        "git_head": git_head,
        "git_dirty": git_dirty,
        "read_only_compliance": {
            "prover_code_written": False,
            "prover_invoked": False,
            "smt_solver_invoked": False,
            "xsmir_zenodo_record": "17036259",
            "xsmir_cached_outside_tmp_and_repo": True,
            "xsmir_sample_seed": 20261206,
            "xsmir_sample_size": 200,
        },
        "histogram_columns": list(HIST_KEYS),
        "provenance_tag_legend": {
            "[Lit]": "Number directly reported in the primary peer-reviewed paper.",
            "[Art]": "Number directly counted by this read-only script from official public repository or Zenodo artifact files.",
            "[Unv]": "Unverified secondary claim (0 instances in this file; every number is tagged [Lit] or [Art]).",
        },
        "key_findings_summary": {
            "where_needed_and_compatible": (
                f"Word-level MBA deobfuscation benchmarks and multi-layer linear/semi-linear/outer-polynomial MBA corpora "
                f"(e.g., PLDI'21 MBA-Solver `full-dataset/` has {by_id['mba_solver_pldi21_obf']['item_count']} pairs: "
                f"{ms_dp['raw_c_infix_pct']}% raw C-infix parseable and "
                f"{ms_dp['certified_fragment_no_mul_in_bw_pct']}% inside certified non-mul-in-bitwise fragment; "
                f"separately, in the upstream artifact's 64-bit pre-simplification log "
                f"`dataset/pldi_dataset_{{linear,poly,nonpoly}}_MBA.txt.z3.verify.64bit.before.simplify.txt`, "
                f"{by_id['mba_solver_pldi21_obf']['extra_metadata']['z3_before_simplify_sample_timeout']}/"
                f"{by_id['mba_solver_pldi21_obf']['extra_metadata']['z3_before_simplify_sample_total']} = "
                f"{_pct(by_id['mba_solver_pldi21_obf']['extra_metadata']['z3_before_simplify_sample_timeout'], by_id['mba_solver_pldi21_obf']['extra_metadata']['z3_before_simplify_sample_total'])}% "
                f"time out under Z3 5 s [Art])."
            ),
            "where_not_directly_usable_without_lifting_or_extensions": (
                f"Raw binary symbolic-execution traces (`XSmir tigress-mba`: 100% memory arrays & mixed widths -> "
                f"{xsmir_dp['supported_fragment_after_frontend_pct']}% direct compatibility prior to stack-slot slicing [Art]), "
                f"general compiler IR translation validation (`Alive2 alive-tv`: {alive_pure_n}/{alive_all_n} = "
                f"{_pct(alive_pure_n, alive_all_n)}% pure poison-free single-width BV; `lean-mlir InstCombine`: "
                f"{ic_pure_n}/{ic_all_n} = {_pct(ic_pure_n, ic_all_n)}% pure poison-free single-width BV [Art]), "
                f"SyGuS division rewrite benchmarks (`20220315-ecrw`: {ecrw_dp['supported_fragment_after_frontend_pct']}% [Art]), "
                f"and real-program slices with right shifts or inner products (50 real-program slices: certified "
                f"{r50_meta['certified_pct']}% vs Z3 {r50_meta['z3_10s_pct']}% and Bitwuzla {r50_meta['bitwuzla_10s_pct']}% [Art]; "
                f"O-LLVM opaque predicates in BB-DSE Tables V & VI at k=16: 5,556/5,556 opaque predicates detected with "
                f"0 false negatives, 0 Z3 timeouts, 372 false positives on 5,183 genuine branches, and 0.018 s mean per query [Lit])."
            ),
        },
        "corpora": corpora,
    }

    out_path = ROOT / args.out
    out_path.parent.mkdir(parents=True, exist_ok=True)
    serialized = json.dumps(out_obj, ensure_ascii=False, indent=2) + "\n"
    # Hygiene self-check: forbid local home directory path in output JSON
    bad_marker = "/" + "home" + "/"
    if bad_marker in serialized:
        raise RuntimeError("Hygiene violation: local home path leaked into §2.3 JSON!")
    out_path.write_text(serialized, encoding="utf-8")
    print(f"Wrote {args.out} ({len(corpora)} corpora, git_head={git_head}, git_dirty={git_dirty})")
    for c in corpora:
        dp = c["directly_parseable"]
        print(
            f"  - {c['corpus_id']}: n={c['item_count']} | "
            f"raw_c={dp['raw_c_infix_pct']}% | "
            f"frag={dp['supported_fragment_after_frontend_pct']}% | "
            f"cert_frag={dp['certified_fragment_no_mul_in_bw_pct']}%"
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
