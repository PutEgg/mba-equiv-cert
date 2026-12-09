#!/usr/bin/env python3
"""DIRECTIVE_06B §§1.3, 1.4, 1.7 targeted investigations:
  - §1.3: Independent single-row reproduction of `qsynth_ea_full:232:gamba` (the sole authorized
          simplifier re-run exception in DIRECTIVE_06B, 60s timeout per invocation) comparing
          Track-2's `GeneralSimplifier(64, False, None)._simplify(...)` call against GAMBA's
          official CLI (`src/simplify_general.py`) under default flags and optional `-v` / `-z` flags.
  - §1.4: Multi-width (`w in {4, 8, 16, 32, 64}`, plus diagnostic `w in {1, 2}` and upstream CoBRA
          shunting-yard parser comparison) audit of the 50 `cobra_oses_all` ground-truth pairs
          refuted at 64-bit (10,000 random inputs per width + frozen `prove_joint_pair(..., w=w)`).
  - §1.7: Exact read-only extraction of Track-2's invocation configuration for all 4 simplifiers
          (`gamba`, `simba`, `cobra`, `symbolic_v3`).

License & PII hygiene:
  - Emits ZERO raw non-permissive expression strings (only `qid`, `row_idx`, SHA-256 digests,
    structural metadata, numeric evaluations, and verdicts).
  - Emits ZERO machine-specific absolute paths or usernames.
  - Refuses to run if `git status --porcelain` is non-empty unless `--allow-dirty` is passed.
"""

from __future__ import annotations

import argparse
import ast
import datetime
import hashlib
import json
import os
import random
import re
import signal
import subprocess
import sys
import time
from collections import Counter
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

import z3

ROOT = Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from scripts.upstream_repos import UPSTREAM_REPOS_ALL
from src.joint.dispatcher import prove_joint_pair
from src.cert_verify.verify_cert import verify_certificate

CERTIFIED_TYPES = frozenset(
    {
        "A6_CARRY_AUTOMATON_POTENTIAL",
        "RULE1_SYNTACTIC_MINTERM_POLY",
        "RULE1_ATOM_SIMP_MINTERM_POLY",
        "RULE2_FALLING_FACTORIAL",
    }
)
_C_INT_SUFFIX_RE = re.compile(r"\b(0[xX][0-9a-fA-F]+|\d+)[uUlL]+\b")
_HEX_RE = re.compile(r"0[xX]([0-9a-fA-F]+)")
_DEC_RE = re.compile(r"\b(\d+)\b")


def _git_provenance(allow_dirty: bool) -> dict:
    head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    porcelain = subprocess.check_output(["git", "status", "--porcelain"], cwd=ROOT, text=True).strip()
    dirty = bool(porcelain)
    if dirty and not allow_dirty:
        raise RuntimeError(f"Refusing to run on dirty git tree (§7):\n{porcelain}")
    j1_diff = subprocess.check_output(["git", "diff", "j1-frozen", "--", "src/", "scripts/joint_cli.py"], cwd=ROOT)
    return {
        "git_head": head,
        "git_dirty": dirty,
        "j1_frozen_diff_bytes": len(j1_diff),
        "generated_at_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(timespec="seconds"),
    }


def _sha256_str(s: str) -> str:
    return hashlib.sha256(s.encode("utf-8")).hexdigest()


def _clean_c_suffixes(expr: str) -> str:
    return _C_INT_SUFFIX_RE.sub(r"\1", expr.strip())


def eval_pure_python_mod_w(expr: str, env: Dict[str, int], w: int) -> int:
    """Standalone pure-Python AST modular evaluator over Z / 2^w Z."""
    mask = (1 << w) - 1
    mod = 1 << w
    tree = ast.parse(_clean_c_suffixes(expr), mode="eval").body

    def _ev(node: ast.AST) -> int:
        if isinstance(node, ast.Constant) and isinstance(node.value, int):
            return int(node.value) & mask
        if isinstance(node, ast.Name):
            return int(env[node.id]) & mask
        if isinstance(node, ast.UnaryOp):
            v = _ev(node.operand)
            if isinstance(node.op, ast.UAdd):
                return v
            if isinstance(node.op, ast.USub):
                return (-v) & mask
            if isinstance(node.op, ast.Invert):
                return (~v) & mask
            raise ValueError(f"Unsupported unary op: {type(node.op).__name__}")
        if isinstance(node, ast.BinOp):
            if isinstance(node.op, ast.Pow):
                base = _ev(node.left)
                exp = int(ast.literal_eval(node.right))
                return pow(base, exp, mod) & mask
            l = _ev(node.left)
            r = _ev(node.right)
            if isinstance(node.op, ast.Add):
                return (l + r) & mask
            if isinstance(node.op, ast.Sub):
                return (l - r) & mask
            if isinstance(node.op, ast.Mult):
                return (l * r) & mask
            if isinstance(node.op, ast.BitAnd):
                return (l & r) & mask
            if isinstance(node.op, ast.BitOr):
                return (l | r) & mask
            if isinstance(node.op, ast.BitXor):
                return (l ^ r) & mask
            if isinstance(node.op, ast.LShift):
                return 0 if r >= w else ((l << r) & mask)
            if isinstance(node.op, ast.RShift):
                return 0 if r >= w else (l >> r)
            raise ValueError(f"Unsupported binary op: {type(node.op).__name__}")
        raise ValueError(f"Unsupported AST node: {type(node).__name__}")

    return _ev(tree)


def cobra_shunting_yard_eval(expr: str, env: Dict[str, int], w: int) -> int:
    """Exact port of upstream CoBRA `tools/cobra-cli/ExprParser.cpp:41-360` tokenizer + shunting-yard."""
    s = _clean_c_suffixes(expr)
    mask64 = (1 << 64) - 1
    mask_w = (1 << w) - 1
    tokens: List[Tuple[str, str, int, bool, bool]] = []
    i = 0
    n = len(s)
    while i < n:
        ch = s[i]
        if ch.isspace():
            i += 1
            continue
        if i + 1 < n and ch == "0" and s[i + 1] in ("x", "X"):
            i += 2
            st = i
            while i < n and s[i] in "0123456789abcdefABCDEF":
                i += 1
            val = int(s[st:i], 16)
            if val > mask64:
                raise ValueError("hex literal out of 64-bit range")
            tokens.append(("num", str(val), 0, False, False))
            continue
        if ch.isdigit():
            st = i
            while i < n and s[i].isdigit():
                i += 1
            val = int(s[st:i], 10)
            tokens.append(("num", str(val & mask64), 0, False, False))
            continue
        if ch.isalpha() or ch == "_":
            st = i
            while i < n and (s[i].isalnum() or s[i] == "_"):
                i += 1
            tokens.append(("var", s[st:i], 0, False, False))
            continue
        if ch == "(":
            tokens.append(("lp", "(", 0, False, False))
            i += 1
            continue
        if ch == ")":
            tokens.append(("rp", ")", 0, False, False))
            i += 1
            continue
        if i + 1 < n and s[i : i + 2] == "**":
            tokens.append(("op", "**", 1, True, False))
            i += 2
            continue
        if i + 1 < n and s[i : i + 2] in ("<<", ">>"):
            tokens.append(("op", s[i : i + 2], 4, False, False))
            i += 2
            continue
        could_unary = (not tokens) or tokens[-1][0] in ("op", "lp")
        if ch == "~":
            tokens.append(("op", "~", 1, True, True))
            i += 1
            continue
        if ch == "-" and could_unary:
            tokens.append(("op", "neg", 1, True, True))
            i += 1
            continue
        prec_map = {"*": 2, "+": 3, "-": 3, "&": 5, "^": 6, "|": 7}
        if ch not in prec_map:
            raise ValueError(f"Unexpected char {ch!r}")
        tokens.append(("op", ch, prec_map[ch], False, False))
        i += 1

    output: List[Tuple[str, str, int, bool, bool]] = []
    ops: List[Tuple[str, str, int, bool, bool]] = []
    for tok in tokens:
        ttype, _, tprec, rassoc, _ = tok
        if ttype in ("num", "var"):
            output.append(tok)
        elif ttype == "op":
            while ops and ops[-1][0] == "op" and (
                (rassoc and ops[-1][2] < tprec) or (not rassoc and ops[-1][2] <= tprec)
            ):
                output.append(ops.pop())
            ops.append(tok)
        elif ttype == "lp":
            ops.append(tok)
        elif ttype == "rp":
            while ops and ops[-1][0] != "lp":
                output.append(ops.pop())
            ops.pop()
    while ops:
        output.append(ops.pop())

    stk: List[int] = []
    for ttype, tval, _, _, is_un in output:
        if ttype == "num":
            stk.append(int(tval) & mask_w)
        elif ttype == "var":
            stk.append(int(env[tval]) & mask_w)
        elif is_un:
            a = stk.pop()
            stk.append((~a if tval == "~" else -a) & mask_w)
        else:
            r = stk.pop()
            l = stk.pop()
            if tval == "**":
                stk.append(pow(l, r, 1 << w) & mask_w)
            elif tval == "*":
                stk.append((l * r) & mask_w)
            elif tval == "+":
                stk.append((l + r) & mask_w)
            elif tval == "-":
                stk.append((l - r) & mask_w)
            elif tval == "<<":
                stk.append(0 if r >= w else ((l << r) & mask_w))
            elif tval == ">>":
                stk.append(0 if r >= w else (l >> r))
            elif tval == "&":
                stk.append((l & r) & mask_w)
            elif tval == "^":
                stk.append((l ^ r) & mask_w)
            elif tval == "|":
                stk.append((l | r) & mask_w)
    assert len(stk) == 1
    return stk[0]


def z3_check_equiv_mod_w(expr1: str, expr2: str, w: int, timeout_ms: int = 5000) -> str:
    """Independent Z3 QF_BV_w check returning PROVED_EQUAL, REFUTED, or UNKNOWN."""
    s1, s2 = _clean_c_suffixes(expr1), _clean_c_suffixes(expr2)
    t1, t2 = ast.parse(s1, mode="eval").body, ast.parse(s2, mode="eval").body
    vnames = sorted(
        {n.id for n in ast.walk(t1) if isinstance(n, ast.Name)}
        | {n.id for n in ast.walk(t2) if isinstance(n, ast.Name)}
    )
    ctx = z3.Context()
    zvars = {nm: z3.BitVec(nm, w, ctx=ctx) for nm in vnames}
    mask = (1 << w) - 1

    def _b(node: ast.AST):
        if isinstance(node, ast.Constant) and isinstance(node.value, int):
            return z3.BitVecVal(int(node.value) & mask, w, ctx=ctx)
        if isinstance(node, ast.Name):
            return zvars[node.id]
        if isinstance(node, ast.UnaryOp):
            v = _b(node.operand)
            if isinstance(node.op, ast.UAdd):
                return v
            if isinstance(node.op, ast.USub):
                return -v
            if isinstance(node.op, ast.Invert):
                return ~v
            raise ValueError(type(node.op).__name__)
        if isinstance(node, ast.BinOp):
            if isinstance(node.op, ast.Pow):
                base = _b(node.left)
                exp = int(ast.literal_eval(node.right))
                acc = z3.BitVecVal(1, w, ctx=ctx)
                for _ in range(exp):
                    acc = acc * base
                return acc
            l, r = _b(node.left), _b(node.right)
            if isinstance(node.op, ast.Add):
                return l + r
            if isinstance(node.op, ast.Sub):
                return l - r
            if isinstance(node.op, ast.Mult):
                return l * r
            if isinstance(node.op, ast.BitAnd):
                return l & r
            if isinstance(node.op, ast.BitOr):
                return l | r
            if isinstance(node.op, ast.BitXor):
                return l ^ r
            if isinstance(node.op, ast.LShift):
                return l << r
            if isinstance(node.op, ast.RShift):
                return z3.LShR(l, r)
            raise ValueError(type(node.op).__name__)
        raise ValueError(type(node).__name__)

    sol = z3.Solver(ctx=ctx)
    sol.set("timeout", timeout_ms)
    sol.add(_b(t1) != _b(t2))
    res = sol.check()
    if res == z3.unsat:
        return "PROVED_EQUAL"
    if res == z3.sat:
        return "REFUTED"
    return "UNKNOWN"


# ==============================================================================
# §1.3: Single-row GAMBA independent reproduction (`qsynth_ea_full:232:gamba`)
# ==============================================================================
def run_sec_1_3(track2_root: Path, ext_cache: Path) -> dict:
    gamba_repo = ext_cache / "GAMBA"
    gamba_commit = subprocess.check_output(["git", "-C", str(gamba_repo), "rev-parse", "HEAD"], text=True).strip()
    assert gamba_commit == UPSTREAM_REPOS_ALL["GAMBA"]["commit"], gamba_commit

    target_row: Optional[dict] = None
    with (track2_root / "results" / "hardsets_v1" / "qsynth_ea_full.jsonl").open(encoding="utf-8") as f:
        for ln in f:
            r = json.loads(ln)
            if r["qid"] == "qsynth_ea_full:232:gamba":
                target_row = r
                break
    assert target_row is not None
    obf_s = str(target_row["obf"])
    recorded_out_s = str(target_row["out"])
    tgt_s = str(target_row["tgt"])
    witness = {"d": 1, "e": 1}
    obf_at_11 = eval_pure_python_mod_w(obf_s, witness, 64)
    tgt_at_11 = eval_pure_python_mod_w(tgt_s, witness, 64)
    rec_out_at_11 = eval_pure_python_mod_w(recorded_out_s, witness, 64)

    # 1. Run Track-2's exact invocation in an isolated subprocess (60s timeout)
    t2_helper = (
        "import json, sys; "
        "sys.path.insert(0, sys.argv[1]); "
        "from simplify_general import GeneralSimplifier; "
        "expr = sys.stdin.read().strip(); "
        "s = GeneralSimplifier(64, False, None); d = {}; s._simplify(expr, d); "
        "out = '' if (0 not in d or d[0] is None) else str(d[0].to_string()); "
        "print(json.dumps({'out': out}))"
    )
    t0 = time.perf_counter()
    p_t2 = subprocess.run(
        [sys.executable, "-c", t2_helper, str(gamba_repo / "src")],
        input=obf_s + "\n",
        text=True,
        capture_output=True,
        timeout=60.0,
        start_new_session=True,
    )
    ms_t2 = round((time.perf_counter() - t0) * 1000.0, 2)
    t2_out = json.loads(p_t2.stdout.strip().splitlines()[-1])["out"] if p_t2.returncode == 0 else ""
    t2_at_11 = eval_pure_python_mod_w(t2_out, witness, 64) if t2_out else None

    # 2a. Official CLI (`python3 src/simplify_general.py`) with default flags via stdin (60s timeout)
    def _parse_cli_simplified(stdout_txt: str) -> str:
        marker = "*** ... simplified to "
        for ln in reversed(stdout_txt.splitlines()):
            if ln.startswith(marker):
                return ln[len(marker) :].strip()
        return ""

    cli_script = str(gamba_repo / "src" / "simplify_general.py")
    t0 = time.perf_counter()
    p_cli_stdin = subprocess.run(
        [sys.executable, cli_script],
        input=obf_s + "\n",
        text=True,
        capture_output=True,
        timeout=60.0,
        start_new_session=True,
    )
    ms_cli_stdin = round((time.perf_counter() - t0) * 1000.0, 2)
    cli_stdin_out = _parse_cli_simplified(p_cli_stdin.stdout) if p_cli_stdin.returncode == 0 else ""
    cli_stdin_at_11 = eval_pure_python_mod_w(cli_stdin_out, witness, 64) if cli_stdin_out else None

    # 2b. Official CLI positional argument (`python3 src/simplify_general.py -- "<expr>"`, 60s timeout)
    t0 = time.perf_counter()
    p_cli_arg = subprocess.run(
        [sys.executable, cli_script, "--", obf_s],
        text=True,
        capture_output=True,
        timeout=60.0,
        start_new_session=True,
    )
    ms_cli_arg = round((time.perf_counter() - t0) * 1000.0, 2)
    cli_arg_out = _parse_cli_simplified(p_cli_arg.stdout) if p_cli_arg.returncode == 0 else ""
    cli_arg_at_11 = eval_pure_python_mod_w(cli_arg_out, witness, 64) if cli_arg_out else None

    # 3a. Official CLI with optional numeric evaluation check `-v 4` (matching `experiments/tests.py -c`)
    t0 = time.perf_counter()
    p_cli_v4 = subprocess.run(
        [sys.executable, cli_script, "-v", "4"],
        input=obf_s + "\n",
        text=True,
        capture_output=True,
        timeout=60.0,
        start_new_session=True,
    )
    ms_cli_v4 = round((time.perf_counter() - t0) * 1000.0, 2)
    cli_v4_out = _parse_cli_simplified(p_cli_v4.stdout) if p_cli_v4.returncode == 0 else ""
    cli_v4_detected_mismatch = "verification failed" in (p_cli_v4.stdout + p_cli_v4.stderr).lower()

    # 3b. Official CLI with optional Z3 check `-z True` (note `simplify_general.py:698` uses `type=bool`)
    t0 = time.perf_counter()
    p_cli_z3 = subprocess.run(
        [sys.executable, cli_script, "-z", "True"],
        input=obf_s + "\n",
        text=True,
        capture_output=True,
        timeout=60.0,
        start_new_session=True,
    )
    ms_cli_z3 = round((time.perf_counter() - t0) * 1000.0, 2)
    cli_z3_rejected = p_cli_z3.returncode != 0 or "not proved equivalent" in (p_cli_z3.stdout + p_cli_z3.stderr).lower()

    # Count GAMBA rows across Suite A and Suite B
    gamba_suite_a_all = gamba_suite_a_dedup_ok = gamba_suite_a_full_ok = 0
    with (ROOT / "results" / "j2" / "j2_suite_a.jsonl").open(encoding="utf-8") as f:
        for ln in f:
            r = json.loads(ln)
            if r["tool"] == "gamba":
                gamba_suite_a_all += 1
                if r["simplifier_status"] == "ok":
                    gamba_suite_a_full_ok += 1
                    if r["in_dedup"]:
                        gamba_suite_a_dedup_ok += 1

    gamba_suite_b1 = gamba_suite_b2 = 0
    with (ROOT / "results" / "j2" / "j2_suite_b.jsonl").open(encoding="utf-8") as f:
        for ln in f:
            r = json.loads(ln)
            if r["tool"] == "gamba":
                gamba_suite_b1 += 1
                if r["out_differs_from_obf"]:
                    gamba_suite_b2 += 1

    official_default_also_wrong = (
        cli_stdin_out != ""
        and cli_stdin_at_11 is not None
        and cli_stdin_at_11 != obf_at_11
        and cli_arg_out == cli_stdin_out
    )
    track2_wrong = t2_out != "" and t2_at_11 is not None and t2_at_11 != obf_at_11

    if official_default_also_wrong:
        verdict_tier = "TIER_1_OFFICIAL_CLI_DEFAULT_ALSO_UNSOUND"
    elif track2_wrong:
        verdict_tier = "TIER_2_ONLY_TRACK2_INVOCATION_UNSOUND"
    else:
        verdict_tier = "TIER_3_NOT_REPRODUCED"

    return {
        "section": "DIRECTIVE_06B_Section_1_3_GAMBA_Single_Row_Reproduction",
        "qid": "qsynth_ea_full:232:gamba",
        "gamba_repo": "https://github.com/DenuvoSoftwareSolutions/GAMBA.git",
        "gamba_commit": gamba_commit,
        "verdict_tier": verdict_tier,
        "code_comparison_cli_vs_simplify": {
            "official_cli_entry": "src/simplify_general.py:695-712 -> simplify_mba (L677-680) -> GeneralSimplifier.simplify (L645-673)",
            "track2_entry": "GeneralSimplifier(64, False, None)._simplify(expr, d) -> d[0].to_string() under 10.0s SIGALRM",
            "differences": [
                "Official `simplify()` wraps `self._simplify(expr, returnDict)` in a `multiprocessing.Process` with a 30s `p.join(30)` timeout (`simplify_general.py:648-663`), whereas Track-2 called `self._simplify(expr, d)` in-process with a 10.0s `ITIMER_REAL` timeout.",
                "Both convert the resulting AST via identical `root.to_string()` (`simplify_general.py:668` vs `eval_common.py:454`).",
                "Under official CLI default flags (`bitCount=64, useZ3=False, modRed=False, verifyBitCount=None`), `useZ3` is `False` (`simplify_general.py:670` skipped) and `self.__verifBitCount` is `None` (`__check_verify` at `simplify_general.py:626-627` immediately returns `True` without evaluating any inputs).",
                "Optional verification flags exist (`-v <bits>` for exhaustive k-bit evaluation check; `-z True` for Z3 60s check, note `simplify_general.py:698` declares `type=bool` rather than `action='store_true'`, and `verify_using_z3` at `simplify_general.py:26-28` returns `False` whenever `'**'` appears), and both are OFF by default.",
            ],
        },
        "hashes_and_witness": {
            "obf_sha256": _sha256_str(obf_s),
            "tgt_sha256": _sha256_str(tgt_s),
            "track2_recorded_out_sha256": _sha256_str(recorded_out_s),
            "witness_env": witness,
            "obf_eval_at_d1_e1_mod_2_64": obf_at_11,
            "tgt_eval_at_d1_e1_mod_2_64": tgt_at_11,
            "recorded_out_eval_at_d1_e1_mod_2_64": rec_out_at_11,
        },
        "reproduction_runs_60s_budget": {
            "run_1_track2_invocation": {
                "returncode": p_t2.returncode,
                "elapsed_ms": ms_t2,
                "out_nonempty": bool(t2_out),
                "matches_track2_recorded_out_exact": (t2_out == recorded_out_s),
                "out_sha256": _sha256_str(t2_out) if t2_out else None,
                "eval_at_d1_e1_mod_2_64": t2_at_11,
                "unequal_to_obf": (t2_at_11 != obf_at_11) if t2_at_11 is not None else False,
            },
            "run_2a_official_cli_default_stdin": {
                "command_template": "python3 src/simplify_general.py < single_expr_row232.txt",
                "returncode": p_cli_stdin.returncode,
                "elapsed_ms": ms_cli_stdin,
                "out_nonempty": bool(cli_stdin_out),
                "matches_track2_recorded_out_exact": (cli_stdin_out == recorded_out_s),
                "out_sha256": _sha256_str(cli_stdin_out) if cli_stdin_out else None,
                "eval_at_d1_e1_mod_2_64": cli_stdin_at_11,
                "unequal_to_obf": (cli_stdin_at_11 != obf_at_11) if cli_stdin_at_11 is not None else False,
            },
            "run_2b_official_cli_default_positional": {
                "command_template": 'python3 src/simplify_general.py -- "<row_232_obf>"',
                "returncode": p_cli_arg.returncode,
                "elapsed_ms": ms_cli_arg,
                "out_nonempty": bool(cli_arg_out),
                "matches_track2_recorded_out_exact": (cli_arg_out == recorded_out_s),
                "out_sha256": _sha256_str(cli_arg_out) if cli_arg_out else None,
                "eval_at_d1_e1_mod_2_64": cli_arg_at_11,
                "unequal_to_obf": (cli_arg_at_11 != obf_at_11) if cli_arg_at_11 is not None else False,
            },
            "run_3a_official_cli_with_v4_flag": {
                "command_template": "python3 src/simplify_general.py -v 4 < single_expr_row232.txt",
                "returncode": p_cli_v4.returncode,
                "elapsed_ms": ms_cli_v4,
                "out_empty_rejected": (cli_v4_out == ""),
                "detected_mismatch_message": cli_v4_detected_mismatch,
            },
            "run_3b_official_cli_with_z3_flag": {
                "command_template": "python3 src/simplify_general.py -z True < single_expr_row232.txt",
                "returncode": p_cli_z3.returncode,
                "elapsed_ms": ms_cli_z3,
                "rejected_by_z3_or_power_guard": cli_z3_rejected,
            },
        },
        "gamba_row_counts_in_j2": {
            "suite_a_all_rows": gamba_suite_a_all,
            "suite_a_full_ok_rows": gamba_suite_a_full_ok,
            "suite_a_dedup_ok_rows": gamba_suite_a_dedup_ok,
            "suite_b_B1_rows": gamba_suite_b1,
            "suite_b_B2_rows": gamba_suite_b2,
        },
    }


# ==============================================================================
# §1.4: `cobra_oses_all` multi-width & parser audit on the 50 refuted rows
# ==============================================================================
def run_sec_1_4(track2_root: Path) -> dict:
    inputs_p = track2_root / "results" / "hardsets_v1" / "inputs" / "cobra_oses_all.jsonl"
    all_oses = [json.loads(ln) for ln in inputs_p.read_text(encoding="utf-8").splitlines() if ln.strip()]
    assert len(all_oses) == 466
    with_tgt = {str(r["qid"]): r for r in all_oses if r.get("tgt") not in (None, "", "-")}
    assert len(with_tgt) == 140

    sec24_oses = [
        json.loads(ln)
        for ln in (ROOT / "results" / "d06" / "sec2_4_hardsets_gt_rows.jsonl").read_text(encoding="utf-8").splitlines()
        if ln.strip() and json.loads(ln)["dataset"] == "cobra_oses_all"
    ]
    assert len(sec24_oses) == 140
    refuted_64_recs = [r for r in sec24_oses if r["j1"]["verdict"] == "REFUTED"]
    non_refuted_64_recs = [r for r in sec24_oses if r["j1"]["verdict"] != "REFUTED"]
    assert len(refuted_64_recs) == 50 and len(non_refuted_64_recs) == 90

    # Count Suite B rows originating from `cobra_oses_all`
    suite_b1_oses = suite_b2_oses = 0
    with (ROOT / "results" / "j2" / "j2_suite_b.jsonl").open(encoding="utf-8") as f:
        for ln in f:
            r = json.loads(ln)
            if r["dataset"] == "cobra_oses_all":
                suite_b1_oses += 1
                if r["out_differs_from_obf"]:
                    suite_b2_oses += 1

    test_widths = (4, 8, 16, 32, 64)
    diag_tiny_widths = (1, 2)
    per_row_table: List[dict] = []
    category_counts: Counter[str] = Counter()
    smaller_width_profile_counts: Counter[str] = Counter()

    for idx_r, r64 in enumerate(sorted(refuted_64_recs, key=lambda x: int(x["row_idx"])), 1):
        qid = str(r64["qid"])
        row_idx = int(r64["row_idx"])
        src = with_tgt[qid]
        obf_s = str(src["obf"])
        tgt_s = str(src["tgt"])

        t_obf = ast.parse(_clean_c_suffixes(obf_s), mode="eval").body
        t_tgt = ast.parse(_clean_c_suffixes(tgt_s), mode="eval").body
        vnames = sorted(
            {n.id for n in ast.walk(t_obf) if isinstance(n, ast.Name)}
            | {n.id for n in ast.walk(t_tgt) if isinstance(n, ast.Name)}
        )

        # Inspect hex & integer literal bit-lengths
        hex_lits = _HEX_RE.findall(obf_s + " " + tgt_s)
        max_hex_nibbles = max((len(h.lstrip("0") or "0") for h in hex_lits), default=0)
        int_vals = [
            int(n.value)
            for t in (t_obf, t_tgt)
            for n in ast.walk(t)
            if isinstance(n, ast.Constant) and isinstance(n.value, int)
        ]
        max_const_bitlen = max((abs(v).bit_length() for v in int_vals), default=0)

        # Compare Python AST parser vs upstream CoBRA shunting-yard parser across 64 random inputs (w=8 and w=64)
        rng_parse = random.Random(20260602 + row_idx)
        parser_mismatch = False
        for w_chk in (8, 64):
            for _ in range(32):
                env_chk = {vn: rng_parse.randrange(1 << w_chk) for vn in vnames}
                if eval_pure_python_mod_w(obf_s, env_chk, w_chk) != cobra_shunting_yard_eval(obf_s, env_chk, w_chk):
                    parser_mismatch = True
                    break
                if eval_pure_python_mod_w(tgt_s, env_chk, w_chk) != cobra_shunting_yard_eval(tgt_s, env_chk, w_chk):
                    parser_mismatch = True
                    break
            if parser_mismatch:
                break

        # Evaluate at w in (4, 8, 16, 32, 64): 10,000 random samples + `prove_joint_pair(..., w=w)`
        width_results: Dict[str, dict] = {}
        equal_widths_main: List[int] = []
        any_unknown_main = False

        for w in test_widths:
            rng = random.Random(20261207 + row_idx * 100 + w)
            mismatches_10k = 0
            for _ in range(10_000):
                env = {vn: rng.randrange(1 << w) for vn in vnames}
                if eval_pure_python_mod_w(obf_s, env, w) != eval_pure_python_mod_w(tgt_s, env, w):
                    mismatches_10k += 1

            jr = prove_joint_pair(obf_s, tgt_s, w=w, timeout_s=5.0)
            cert_ok: Optional[bool] = None
            if jr.verdict == "PROVED_EQUAL" and jr.cert_obj is not None and jr.cert_type in CERTIFIED_TYPES:
                vres = verify_certificate(obf_s, tgt_s, w, jr.cert_obj)
                cert_ok = bool(vres.ok)
                assert cert_ok is True, f"Certificate failed on {qid} at w={w}: {vres.error}"

            z3_v: Optional[str] = None
            if jr.verdict == "UNKNOWN":
                z3_v = z3_check_equiv_mod_w(obf_s, tgt_s, w, timeout_ms=5000)
                if z3_v == "UNKNOWN":
                    any_unknown_main = True

            eff_equal = (jr.verdict == "PROVED_EQUAL") or (jr.verdict == "UNKNOWN" and z3_v == "PROVED_EQUAL")
            if eff_equal:
                assert mismatches_10k == 0, f"Soundness bug on {qid} at w={w}!"
                equal_widths_main.append(w)

            width_results[str(w)] = {
                "random_10k_mismatches": mismatches_10k,
                "random_10k_all_equal": (mismatches_10k == 0),
                "prover_verdict": jr.verdict,
                "prover_stage": jr.stage,
                "cert_verified": cert_ok,
                "z3_fallback_if_unknown": z3_v,
            }

        # Diagnostic check at w=1 and w=2 (per §1.4 line 65: 1-bit or 2-bit accidental parity does NOT count as a width!)
        tiny_width_diag: Dict[str, dict] = {}
        for wt in diag_tiny_widths:
            jr_t = prove_joint_pair(obf_s, tgt_s, w=wt, timeout_s=3.0)
            z3_t = z3_check_equiv_mod_w(obf_s, tgt_s, wt, timeout_ms=3000) if jr_t.verdict == "UNKNOWN" else None
            tiny_width_diag[str(wt)] = {
                "prover_verdict": jr_t.verdict,
                "z3_fallback_if_unknown": z3_t,
                "equal_mod_2_pow_w": (jr_t.verdict == "PROVED_EQUAL") or (z3_t == "PROVED_EQUAL"),
            }

        if parser_mismatch:
            category = "parser_precedence_diff"
        elif equal_widths_main:
            category = "equal_at_smaller_width_4_8_16_32"
            smaller_width_profile_counts[",".join(str(x) for x in equal_widths_main)] += 1
        elif not any_unknown_main:
            category = "unequal_all_widths"
        else:
            category = "other"

        category_counts[category] += 1
        per_row_table.append(
            {
                "qid": qid,
                "row_idx": row_idx,
                "obf_sha256": _sha256_str(obf_s),
                "tgt_sha256": _sha256_str(tgt_s),
                "declared_bitwidth_upstream": "未声明 (undeclared in oses_all.txt header and CoBRA DATASETS.md)",
                "n_vars": len(vnames),
                "hex_literal_count": len(hex_lits),
                "max_hex_nibbles": max_hex_nibbles,
                "max_const_bit_length": max_const_bitlen,
                "cobra_vs_python_parser_identical": (not parser_mismatch),
                "equal_widths_in_4_8_16_32_64": equal_widths_main,
                "tiny_width_parity_1_2": tiny_width_diag,
                "widths_4_8_16_32_64": width_results,
                "category": category,
            }
        )
        if idx_r % 10 == 0 or idx_r == 50:
            print(f"  [Sec1.4 OSES] {idx_r}/50 rows audited", flush=True)

    return {
        "section": "DIRECTIVE_06B_Section_1_4_CoBRA_OSES_Multiwidth_Audit",
        "dataset": "cobra_oses_all",
        "total_rows_in_dataset": 466,
        "rows_with_ground_truth_tgt": 140,
        "rows_not_refuted_at_64bit": 90,
        "rows_refuted_at_64bit_audited": 50,
        "upstream_declared_bitwidth": "未声明 (undeclared in third_party/CoBRA/test/datasets/oses/oses_all.txt header and DATASETS.md)",
        "suite_b_cobra_oses_all_64bit_note": {
            "suite_b_B1_rows_evaluated_at_64bit": suite_b1_oses,
            "suite_b_B2_rows_evaluated_at_64bit": suite_b2_oses,
            "remaining_gt_rows_evaluated_at_64bit": 90,
        },
        "four_category_counts": {
            "equal_at_smaller_width_4_8_16_32": category_counts["equal_at_smaller_width_4_8_16_32"],
            "unequal_all_widths": category_counts["unequal_all_widths"],
            "parser_precedence_diff": category_counts["parser_precedence_diff"],
            "other": category_counts["other"],
        },
        "smaller_width_subset_breakdown": dict(sorted(smaller_width_profile_counts.items())),
        "unequal_all_widths_rows_detail": [
            {
                "qid": r["qid"],
                "row_idx": r["row_idx"],
                "obf_sha256": r["obf_sha256"],
                "tgt_sha256": r["tgt_sha256"],
                "n_vars": r["n_vars"],
                "hex_literal_count": r["hex_literal_count"],
                "max_hex_nibbles": r["max_hex_nibbles"],
                "max_const_bit_length": r["max_const_bit_length"],
                "cobra_vs_python_parser_identical": r["cobra_vs_python_parser_identical"],
                "tiny_width_1bit_equal": r["tiny_width_parity_1_2"]["1"]["equal_mod_2_pow_w"],
                "tiny_width_2bit_equal": r["tiny_width_parity_1_2"]["2"]["equal_mod_2_pow_w"],
                "any_timeout_at_4_8_16_32_64": any(
                    r["widths_4_8_16_32_64"][str(w)]["prover_verdict"] == "UNKNOWN"
                    and r["widths_4_8_16_32_64"][str(w)]["z3_fallback_if_unknown"] == "UNKNOWN"
                    for w in test_widths
                ),
            }
            for r in per_row_table
            if r["category"] == "unequal_all_widths"
        ],
        "per_row_50": per_row_table,
    }


# ==============================================================================
# §1.7: Read-only 4-simplifier invocation configuration table
# ==============================================================================
def run_sec_1_7(track2_root: Path) -> dict:
    eval_common_txt = (track2_root / "src" / "eval_common.py").read_text(encoding="utf-8")
    cobra_batch_txt = (track2_root / "tools" / "cobra_batch.cpp").read_text(encoding="utf-8")
    assert "GeneralSimplifier(64, False, None)" in eval_common_txt
    assert "simplify_linear_mba(expr, 64, False, True)" in eval_common_txt
    assert "--builtin-z3-ms" in cobra_batch_txt

    invocations = [
        {
            "tool": "gamba",
            "upstream_repo": UPSTREAM_REPOS_ALL["GAMBA"]["url"],
            "commit_or_version": UPSTREAM_REPOS_ALL["GAMBA"]["commit"],
            "license": UPSTREAM_REPOS_ALL["GAMBA"]["license"],
            "entry_point": "Python import `simplify_general.GeneralSimplifier(64, False, None)` -> `._simplify(expr, d)` -> `d[0].to_string()` (`eval_common.py:446-454`)",
            "flags_and_options": "`bitCount=64`, `modRed=False`, `verifBitCount=None`",
            "timeout": "10.0s per expression (`signal.ITIMER_REAL` in worker; replaces upstream CLI's 30s `multiprocessing.Process.join(30)`)",
            "builtin_verification": "OFF (`useZ3=False`, `verifBitCount=None`; same defaults as official `src/simplify_general.py` CLI)",
        },
        {
            "tool": "simba",
            "upstream_repo": UPSTREAM_REPOS_ALL["SiMBA"]["url"],
            "commit_or_version": UPSTREAM_REPOS_ALL["SiMBA"]["commit"],
            "license": UPSTREAM_REPOS_ALL["SiMBA"]["license"],
            "entry_point": "Python import `simplify.simplify_linear_mba(expr, 64, False, True)` (`eval_common.py:458-467`)",
            "flags_and_options": "`bitCount=64`, `useZ3=False`, `checkLinear=True` (equivalent to CLI `-b 64 -l`)",
            "timeout": "10.0s per expression (`signal.ITIMER_REAL`)",
            "builtin_verification": "Input syntactic linearity pre-check ON (`checkLinear=True` / `-l`, rejecting nonlinear inputs before simplification); post-simplification Z3 check OFF (`useZ3=False`)",
        },
        {
            "tool": "cobra",
            "upstream_repo": UPSTREAM_REPOS_ALL["CoBRA"]["url"],
            "commit_or_version": UPSTREAM_REPOS_ALL["CoBRA"]["commit"],
            "license": UPSTREAM_REPOS_ALL["CoBRA"]["license"],
            "entry_point": "Persistent C++ batch wrapper `tools/cobra_batch.cpp` (`cobra-batch-v2 --mode simplify --builtin-z3-ms 0`) linked against `libcobra-core.a`, reproducing `cobra-cli` (`ParseToAst -> FoldConstantBitwise -> EvaluateToSignature -> cobra::Simplify -> cobra::FullWidthCheck -> cobra::Render`)",
            "flags_and_options": "`bitwidth=64`, `max_vars=16`, `spot_check=true` (`tools/cobra_batch.cpp:81-83, 189`)",
            "timeout": "10.0s per expression (`simp_ms >= 10000ms` cutoff + 10.5s parent `select` hard-kill & process respawn)",
            "builtin_verification": "Built-in random full-width check ON (`spot_check=true` + `cobra::FullWidthCheck`, matching `cobra-cli` default: rejects candidate with no output on mismatch); optional Z3 check (`--verify`, 500ms `cobra::Z3VerifyExprs`) run in a separate sidecar process for logging only and NOT used to filter `status=='ok'` outputs",
        },
        {
            "tool": "symbolic_v3",
            "upstream_repo": "Track-2 internal baseline (`mba_neurosym_lab/src/symbolic_v3_engine.py`)",
            "commit_or_version": "sha256:c6ba88f4bfde16b6d62da71d75b9f4aed85e88decac83cf49240003405cb033e",
            "license": "project",
            "entry_point": "Python import `symbolic_v3_engine.run_symbolic_v3_simplify(obf_dag, probe_inputs, budget_ms=180.0)` (`eval_common.py:281-287`)",
            "flags_and_options": "`width=64`, `budget_ms=180.0`, deterministic probe seed `2026`",
            "timeout": "180.0ms internal search budget inside a 10.0s `signal.ITIMER_REAL` outer guard",
            "builtin_verification": "Internal 64-bit random probe-table equivalence filter ON (`make_probe_inputs(nv, 64, seed=2026)`); no SMT verification",
        },
    ]

    return {
        "section": "DIRECTIVE_06B_Section_1_7_Four_Simplifier_Invocation_Configs",
        "source_files_inspected": [
            "mba_neurosym_lab/src/eval_common.py",
            "mba_neurosym_lab/src/task1_equal_matrix.py",
            "mba_neurosym_lab/src/task3_hardsets_eval.py",
            "mba_neurosym_lab/tools/cobra_batch.cpp",
        ],
        "simplifiers": invocations,
    }


def main() -> int:
    ap = argparse.ArgumentParser(description="Run DIRECTIVE_06B §§1.3, 1.4, and 1.7 targeted investigations.")
    default_t2 = Path(os.environ.get("MBA_TRACK2_ROOT", str(ROOT.parent / "mba_neurosym_lab")))
    default_ext = Path(os.environ.get("MBA_EXT_CACHE", str(ROOT.parent / "external_corpora_cache")))
    ap.add_argument("--track2-root", type=Path, default=default_t2)
    ap.add_argument("--ext-cache", type=Path, default=default_ext)
    ap.add_argument("--out-dir", type=Path, default=ROOT / "results" / "d06")
    ap.add_argument("--allow-dirty", action="store_true")
    args = ap.parse_args()

    prov = _git_provenance(allow_dirty=args.allow_dirty)
    args.out_dir.mkdir(parents=True, exist_ok=True)

    t0 = time.perf_counter()
    s13 = {"provenance": prov, **run_sec_1_3(args.track2_root, args.ext_cache)}
    s14 = {"provenance": prov, **run_sec_1_4(args.track2_root)}
    s17 = {"provenance": prov, **run_sec_1_7(args.track2_root)}

    bad_marker = "/" + "home" + "/"
    for fname, obj in (
        ("d06b_sec1_3_gamba_repro.json", s13),
        ("d06b_sec1_4_oses_widths.json", s14),
        ("d06b_sec1_7_simplifier_invocations.json", s17),
    ):
        txt = json.dumps(obj, indent=2, ensure_ascii=False) + "\n"
        if bad_marker in txt:
            raise RuntimeError(f"Hygiene violation in {fname}: local home path leaked!")
        (args.out_dir / fname).write_text(txt, encoding="utf-8")

    print(
        f"D06B §§1.3/1.4/1.7 COMPLETE in {round(time.perf_counter() - t0, 2)}s:\n"
        f"  §1.3 verdict_tier={s13['verdict_tier']}, cli_stdin_eval={s13['reproduction_runs_60s_budget']['run_2a_official_cli_default_stdin']['eval_at_d1_e1_mod_2_64']} vs obf={s13['hashes_and_witness']['obf_eval_at_d1_e1_mod_2_64']}\n"
        f"  §1.4 categories={s14['four_category_counts']}, smaller_widths={s14['smaller_width_subset_breakdown']}\n"
        f"  §1.7 simplifiers={len(s17['simplifiers'])}",
        flush=True,
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
