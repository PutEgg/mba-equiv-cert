#!/usr/bin/env python3
"""Single-point check-deletion mutation analysis for the standalone Python and
Node.js certificate checkers (`tools/verify_cert_standalone.py` and
`tools/verify_cert_standalone.mjs`).

Applies 28 surgical single-check deletions (`M01`..`M28`, spanning expression
parsing, strict JSON/UTF-8 decoding, certificate DAG validation, carry-automaton
derivations and potential checks, Rule 1 syntactic/atom-simplified polynomials,
and Rule 2 falling-factorial 2-adic bounds) strictly to isolated temporary
copies outside `tools/`. Evaluates each mutated copy on:
  1. The adversarial and mutation-kill regression suite (`tests/forgery_regression/`),
  2. The 105,000-case small-width (`w in {1, 2, 3, 4}`, `t <= 3`) exhaustive
     truth-table generator (`seed=20261207`).
"""

from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
import datetime
import hashlib
import json
import os
from pathlib import Path
import resource
import shutil
import subprocess
import sys
import tempfile
import time
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

os.environ["RAYON_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"

ROOT = Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from scripts.run_small_width_exhaustive import (
    _ResilientBatchProc,
    exhaustively_equal,
    generate_small_width_chunks,
)

PY_TCB = ROOT / "tools" / "verify_cert_standalone.py"
MJS_TCB = ROOT / "tools" / "verify_cert_standalone.mjs"
SPEC_DOC = ROOT / "docs" / "CERTIFICATE_FORMAT.md"
SUITE_DIR = ROOT / "tests" / "forgery_regression"
DEFAULT_OUT = ROOT / "results" / "d06" / "d06e_c_mutation_analysis.json"

NONEQUAL_TAGS = frozenset({"no", "no(QF_BV)", "no(dec)", "undef", "invalid"})
DEFAULT_CASE_TIMEOUT_S = 15.0

# 28 single-point mutations for verify_cert_standalone.py: (id, family, desc, target, replacement)
MUTATIONS: List[Tuple[str, str, str, str, str]] = [
    # --- Common / Parser / JSON (5) ---
    (
        "M01",
        "Common/Parser",
        "Skip validate_shl_shift_z at expression parse time",
        '            if op == "<<":\n                sv = eval_const_graph_z(g, r, width)\n                validate_shl_shift_z(sv, width)\n                vals.append(g.binary("SHL", l, r))',
        '            if op == "<<":\n                vals.append(g.binary("SHL", l, r))',
    ),
    (
        "M02",
        "Common/JSON",
        "Allow floating-point JSON tokens via int(float(tok))",
        '    def bad_float(tok: str) -> Any:\n        raise ValueError(f"[JSON_FLOAT] Floating-point JSON token {tok!r} is forbidden")',
        '    def bad_float(tok: str) -> Any:\n        return int(float(tok))',
    ),
    (
        "M03",
        "Common/JSON",
        "Skip leading UTF-8 BOM check in _decode_utf8_no_bom",
        '    if raw_bytes.startswith(b"\\xef\\xbb\\xbf"):\n        raise ValueError("[UTF8_INVALID] UTF-8 BOM is forbidden")',
        '    if raw_bytes.startswith(b"\\xef\\xbb\\xbf"):\n        raw_bytes = raw_bytes[3:]',
    ),
    (
        "M04",
        "Common/DAG",
        "Drop MAX_DAG_NODE_ID child bound for unary nodes",
        '            if not _is_int(lhs) or not (0 <= lhs <= MAX_DAG_NODE_ID):\n                return None, None, f"[NODE_ID_RANGE] Invalid unary child {_fmt_int(lhs)} at node {u}"',
        '            if not _is_int(lhs):\n                return None, None, f"[NODE_ID_RANGE] Invalid unary child {_fmt_int(lhs)} at node {u}"',
    ),
    (
        "M05",
        "Common/Atom",
        "Drop unverified orphan atom check",
        '    if len(verified_atom_ids) != len(atoms):\n        return None, None, "Unverified orphan atom present in atoms list"',
        '    if False:\n        return None, None, "Unverified orphan atom present in atoms list"',
    ),
    # --- A6 Carry Automaton & Potential (14) ---
    (
        "M06",
        "A6",
        "Drop atom layer-0 single initial state check",
        '            if i == 0 and len(layer) != 1:\n                return None, None, f"atom[{idx}] layer 0 must have exactly 1 initial state"',
        '            if False:\n                return None, None, f"atom[{idx}] layer 0 must have exactly 1 initial state"',
    ),
    (
        "M07",
        "A6",
        "Drop BITWISE initial bisimulation R[0](0,0)==0 check",
        '            if R[0].get((0, 0)) != 0:\n                return None, None, f"deriv[{did}] BITWISE initial state (0,0)->0 missing"',
        '            if False:\n                return None, None, f"deriv[{did}] BITWISE initial state (0,0)->0 missing"',
    ),
    (
        "M08",
        "A6",
        "Drop stateless BITWISE output mask equality check",
        '                    if mo != exp_m:\n                        return None, None, f"deriv[{did}] BITWISE output mask mismatch at layer {i}"',
        '                    if False:\n                        return None, None, f"deriv[{did}] BITWISE output mask mismatch at layer {i}"',
    ),
    (
        "M09",
        "A6",
        "Drop TRUNC width upper bound dw <= sa.width",
        '            if not _is_int(dw) or dw != out_a.width or not (1 <= dw <= sa.width):\n                return None, None, f"deriv[{did}] TRUNC invalid width"',
        '            if not _is_int(dw) or dw != out_a.width or dw < 1:\n                return None, None, f"deriv[{did}] TRUNC invalid width"',
    ),
    (
        "M10",
        "A6",
        "Drop SHL_CONST output bit equality check",
        '                        if ((oo >> so) & 1) != exp_bit:\n                            return None, None, f"deriv[{did}] SHL_CONST output mismatch at layer {i}"',
        '                        if False:\n                            return None, None, f"deriv[{did}] SHL_CONST output mismatch at layer {i}"',
    ),
    (
        "M11",
        "A6",
        "Drop SHL_CONST transition bisimulation check",
        '                            if R_sh[i + 1].get((nqb, nbuf)) != nqo:\n                                return None, None, f"deriv[{did}] SHL_CONST transition mismatch at layer {i}"',
        '                            if False:\n                                return None, None, f"deriv[{did}] SHL_CONST transition mismatch at layer {i}"',
    ),
    (
        "M12",
        "A6",
        "Drop CARRY_DET transition bisimulation check",
        '                            if R_cd[i + 1].get((nq_tup, c_next)) != nqo:\n                                return None, None, f"deriv[{did}] CARRY_DET transition mismatch at layer {i}"',
        '                            if False:\n                                return None, None, f"deriv[{did}] CARRY_DET transition mismatch at layer {i}"',
    ),
    (
        "M13",
        "A6",
        "Drop lowering proof IDENTITY atom_id match check",
        '    if kind == "IDENTITY":\n        if K != 0 or len(terms) != 1 or terms.get(aid) != 1:\n            return None, "IDENTITY lowering mismatch"\n        return aid, None',
        '    if kind == "IDENTITY":\n        if K != 0 or len(terms) != 1:\n            return None, "IDENTITY lowering mismatch"\n        return aid, None',
    ),
    (
        "M14",
        "A6",
        "Drop lowering proof CARRY_DET atom_id check",
        '        if d["kind"] != "CARRY_DET" or d["width"] != w or d["K"] != K or d["terms"] != exp_terms or d["atom_id"] != aid:\n            return None, "CARRY_DET lowering derivation mismatch"',
        '        if d["kind"] != "CARRY_DET" or d["width"] != w or d["K"] != K or d["terms"] != exp_terms:\n            return None, "CARRY_DET lowering derivation mismatch"',
    ),
    (
        "M15",
        "A6",
        "Drop FACTOR2 coefficient divisibility by 2^shift check",
        '            if (c & ((1 << shift) - 1)) != 0:\n                return None, f"{kind} coeff {c} not divisible by 2^{shift}"',
        '            if False:\n                return None, f"{kind} coeff {c} not divisible by 2^{shift}"',
    ),
    (
        "M16",
        "A6",
        "Drop SHL node_proof shift_z equality check",
        '            if not _is_int(sz_decl) or sz_decl != sv_z:\n                return None, None, f"SHL node {u} shift_z mismatch"',
        '            if not _is_int(sz_decl):\n                return None, None, f"SHL node {u} shift_z mismatch"',
    ),
    (
        "M17",
        "A6",
        "Drop potential state closure check nq_idx is None",
        '                    if nq_idx is None:\n                        return VerifyResult(False, f"potential state closure broken at layer {i} state {qt} sig {sig}")\n                    u_next = U_clean[i + 1][nq_idx]',
        '                    u_next = 0 if nq_idx is None else U_clean[i + 1][nq_idx]',
    ),
    (
        "M18",
        "A6",
        "Drop potential recurrence equality u_cur != rhs_val",
        '                if u_cur != rhs_val:\n                    return VerifyResult(\n                        False, f"potential recurrence failed at layer {i} state {qt} sig {sig}: {u_cur} != {rhs_val}"\n                    )',
        '                if False:\n                    return VerifyResult(False, "disabled")',
    ),
    (
        "M19",
        "A6",
        "Drop final potential identity (K + U[0][0]) mod 2^w == 0",
        '    if ((diff_w[0] + U_clean[0][0]) & mask) != 0:\n        return VerifyResult(False, "Final potential identity failed: (K + U[0][0]) mod 2^w != 0")',
        '    if False:\n        return VerifyResult(False, "Final potential identity failed: (K + U[0][0]) mod 2^w != 0")',
    ),
    # --- RULE1_SYNTACTIC (4) ---
    (
        "M20",
        "RULE1_SYN",
        "Drop MAX_MONOMIAL_EXP degree check in _poly_mul",
        '            if len(m1) + len(m2) > MAX_MONOMIAL_EXP:\n                raise VerifierLimitError(\n                    f"[EXP_LIMIT] Rule 1 multiset monomial degree exceeds {MAX_MONOMIAL_EXP}"\n                )',
        '            if False:\n                raise VerifierLimitError("disabled")',
    ),
    (
        "M21",
        "RULE1_SYN",
        "Drop Rule1_syn expanded_poly == [] check",
        'def _verify_rule1_syntactic(obf: str, out_expr: str, width: int, cert: Dict[str, Any]) -> VerifyResult:\n    if not _is_int(width) or not (1 <= width <= MAX_WIDTH):\n        return VerifyResult(False, f"[WIDTH_LIMIT] Invalid width: {_fmt_int(width)}")\n    if not _is_int(cert.get("width")) or cert.get("width") != width:\n        return VerifyResult(False, "Width mismatch")\n    var_names = cert.get("var_names")\n    if not isinstance(var_names, list) or not all(isinstance(v, str) for v in var_names) or var_names != sorted(set(var_names)):\n        return VerifyResult(False, "Invalid var_names")\n    if cert.get("expanded_poly") != []:\n        return VerifyResult(False, "expanded_poly must be empty (zero polynomial)")',
        'def _verify_rule1_syntactic(obf: str, out_expr: str, width: int, cert: Dict[str, Any]) -> VerifyResult:\n    if not _is_int(width) or not (1 <= width <= MAX_WIDTH):\n        return VerifyResult(False, f"[WIDTH_LIMIT] Invalid width: {_fmt_int(width)}")\n    if not _is_int(cert.get("width")) or cert.get("width") != width:\n        return VerifyResult(False, "Width mismatch")\n    var_names = cert.get("var_names")\n    if not isinstance(var_names, list) or not all(isinstance(v, str) for v in var_names) or var_names != sorted(set(var_names)):\n        return VerifyResult(False, "Invalid var_names")\n    if False:\n        return VerifyResult(False, "expanded_poly must be empty (zero polynomial)")',
    ),
    (
        "M22",
        "RULE1_SYN",
        "Drop Rule1_syn unused opaque_atoms check",
        '    if used_opaque_sids != set(opaque_key_to_sid.values()):\n        return VerifyResult(False, "opaque_atoms contains unused entries")',
        '    if False:\n        return VerifyResult(False, "opaque_atoms contains unused entries")',
    ),
    (
        "M23",
        "RULE1_SYN",
        "Drop Rule1_syn final diff == 0 check",
        '    if diff:\n        return VerifyResult(False, f"Re-expanded polynomial is NOT zero ({len(diff)} nonzero terms)")\n    return VerifyResult(True, None)\n\n\ndef _atom_full_tt_if_1state_inv',
        '    if False:\n        return VerifyResult(False, "disabled")\n    return VerifyResult(True, None)\n\n\ndef _atom_full_tt_if_1state_inv',
    ),
    # --- RULE1_ATOM_SIMP (2) ---
    (
        "M24",
        "RULE1_ATOM_SIMP",
        "Drop result_atom_id != root_ba check",
        '        if not _is_int(res_aid) or res_aid != root_ba:\n            return VerifyResult(False, f"simplified_subtrees[{idx}] result_atom_id != verified root bit_atom")',
        '        if not _is_int(res_aid) or not (0 <= res_aid < len(atoms)):\n            return VerifyResult(False, f"simplified_subtrees[{idx}] result_atom_id != verified root bit_atom")',
    ),
    (
        "M25",
        "RULE1_ATOM_SIMP",
        "Drop symbolic_atoms duplicate/wrong-width check",
        '        if aid in atom_id_to_sym or atoms[aid].width != width:\n            return VerifyResult(False, f"symbolic_atoms[{idx}] duplicate or wrong-width atom")',
        '        if False:\n            return VerifyResult(False, f"symbolic_atoms[{idx}] duplicate or wrong-width atom")',
    ),
    # --- RULE2_FALLING_FACTORIAL (3) ---
    (
        "M26",
        "RULE2",
        "Off-by-one 2-adic valuation lower bound: true_v2s < width - 1",
        '        if true_v2s < width:\n            return VerifyResult(False, f"ff_terms[{idx}] fails Hungerbuhler-Specker bound: {true_v2s} < {width}")',
        '        if true_v2s < width - 1:\n            return VerifyResult(False, f"ff_terms[{idx}] fails Hungerbuhler-Specker bound: {true_v2s} < {width}")',
    ),
    (
        "M27",
        "RULE2",
        "Drop monomial_poly equality check decl_mon != true_mon",
        '    if decl_mon != true_mon:\n        return VerifyResult(False, "monomial_poly does not match independently expanded (obf)-(out)")',
        '    if False:\n        return VerifyResult(False, "monomial_poly does not match independently expanded (obf)-(out)")',
    ),
    (
        "M28",
        "RULE2",
        "Drop MAX_MONOMIAL_EXP check in _ep_mul",
        '            for exp_v in ek:\n                if exp_v > MAX_MONOMIAL_EXP:\n                    raise VerifierLimitError(\n                        f"[EXP_LIMIT] Monomial exponent {exp_v} exceeds {MAX_MONOMIAL_EXP}"\n                    )',
        '            for exp_v in ek:\n                if False:\n                    raise VerifierLimitError("disabled")',
    ),
]

# Pre-R3 Python target overrides for M04 and M21 (prior to _fmt_int formatting update)
PRE_R3_PY_OVERRIDES: Dict[str, Tuple[str, str]] = {
    "M04": (
        '            if not _is_int(lhs) or not (0 <= lhs <= MAX_DAG_NODE_ID):\n                return None, None, f"[NODE_ID_RANGE] Invalid unary child {lhs} at node {u}"',
        '            if not _is_int(lhs):\n                return None, None, f"[NODE_ID_RANGE] Invalid unary child {lhs} at node {u}"',
    ),
    "M21": (
        'def _verify_rule1_syntactic(obf: str, out_expr: str, width: int, cert: Dict[str, Any]) -> VerifyResult:\n    if not _is_int(width) or not (1 <= width <= MAX_WIDTH):\n        return VerifyResult(False, f"[WIDTH_LIMIT] Invalid width: {width!r}")\n    if not _is_int(cert.get("width")) or cert.get("width") != width:\n        return VerifyResult(False, "Width mismatch")\n    var_names = cert.get("var_names")\n    if not isinstance(var_names, list) or not all(isinstance(v, str) for v in var_names) or var_names != sorted(set(var_names)):\n        return VerifyResult(False, "Invalid var_names")\n    if cert.get("expanded_poly") != []:\n        return VerifyResult(False, "expanded_poly must be empty (zero polynomial)")',
        'def _verify_rule1_syntactic(obf: str, out_expr: str, width: int, cert: Dict[str, Any]) -> VerifyResult:\n    if not _is_int(width) or not (1 <= width <= MAX_WIDTH):\n        return VerifyResult(False, f"[WIDTH_LIMIT] Invalid width: {width!r}")\n    if not _is_int(cert.get("width")) or cert.get("width") != width:\n        return VerifyResult(False, "Width mismatch")\n    var_names = cert.get("var_names")\n    if not isinstance(var_names, list) or not all(isinstance(v, str) for v in var_names) or var_names != sorted(set(var_names)):\n        return VerifyResult(False, "Invalid var_names")\n    if False:\n        return VerifyResult(False, "expanded_poly must be empty (zero polynomial)")',
    ),
}

# Matching 28 single-point mutations for verify_cert_standalone.mjs
JS_MUTATIONS: List[Tuple[str, str, str, str, str]] = [
    (
        "M01",
        "Common/Parser",
        "Skip validateShlShiftZ at expression parse time",
        '    if (frame.op === "<<") {\n      const sv = evalConstGraphZ(g, r, width, constMemo);\n      validateShlShiftZ(sv, width);\n      vals.push(g.binary("SHL", l, r));',
        '    if (frame.op === "<<") {\n      vals.push(g.binary("SHL", l, r));',
    ),
    (
        "M02",
        "Common/JSON",
        "Allow floating-point JSON tokens via integer truncation in raw scanner and reviver",
        'function jsonLosslessReviver(_key, val, ctx) {\n  if (typeof val === "number") {\n    const src = ctx && ctx.source;\n    if (typeof src !== "string" || !isExactIntSource(src)) {\n      throw new Error("[JSON_FLOAT] Floating-point JSON number token is forbidden");\n    }\n    const digitCount = src.charCodeAt(0) === 45 ? src.length - 1 : src.length;\n    if (digitCount > MAX_INT_DIGITS) {\n      throw new Error(`[INT_DIGITS] JSON integer digit count ${digitCount} exceeds ${MAX_INT_DIGITS}`);\n    }\n    return Number.isSafeInteger(val) ? (val === 0 ? 0 : val) : BigInt(src);\n  }\n  return val;\n}\n\nfunction scanRawJsonNumbers(text) {\n  const n = text.length;\n  let i = 0;\n  let inString = false;\n  while (i < n) {\n    const ch = text.charCodeAt(i);\n    if (inString) {\n      if (ch === 92) {\n        i += 2;\n      } else if (ch === 34) {\n        inString = false;\n        i += 1;\n      } else {\n        i += 1;\n      }\n      continue;\n    }\n    if (ch === 34) {\n      inString = true;\n      i += 1;\n      continue;\n    }\n    if (ch === 45 || (ch >= 48 && ch <= 57)) {\n      let j = i + 1;\n      while (j < n) {\n        const c = text.charCodeAt(j);\n        if (\n          (c >= 48 && c <= 57) ||\n          c === 43 ||\n          c === 45 ||\n          c === 46 ||\n          c === 101 ||\n          c === 69\n        ) {\n          j += 1;\n        } else {\n          break;\n        }\n      }\n      let hasFloatChar = false;\n      let digitCount = 0;\n      for (let k = i; k < j; k++) {\n        const c = text.charCodeAt(k);\n        if (c === 46 || c === 101 || c === 69) {\n          hasFloatChar = true;\n        } else if (c >= 48 && c <= 57) {\n          digitCount += 1;\n        }\n      }\n      if (hasFloatChar) {\n        throw new Error("[JSON_FLOAT] Floating-point JSON number token is forbidden");\n      }',
        'function jsonLosslessReviver(_key, val, ctx) {\n  if (typeof val === "number") {\n    const src = ctx && ctx.source;\n    if (typeof src !== "string" || !isExactIntSource(src)) {\n      if (!Number.isFinite(val)) {\n        throw new Error("Non-finite float");\n      }\n      const t = Math.trunc(val);\n      return Number.isSafeInteger(t) ? (t === 0 ? 0 : t) : BigInt(t);\n    }\n    const digitCount = src.charCodeAt(0) === 45 ? src.length - 1 : src.length;\n    if (digitCount > MAX_INT_DIGITS) {\n      throw new Error(`[INT_DIGITS] JSON integer digit count ${digitCount} exceeds ${MAX_INT_DIGITS}`);\n    }\n    return Number.isSafeInteger(val) ? (val === 0 ? 0 : val) : BigInt(src);\n  }\n  return val;\n}\n\nfunction scanRawJsonNumbers(text) {\n  const n = text.length;\n  let i = 0;\n  let inString = false;\n  while (i < n) {\n    const ch = text.charCodeAt(i);\n    if (inString) {\n      if (ch === 92) {\n        i += 2;\n      } else if (ch === 34) {\n        inString = false;\n        i += 1;\n      } else {\n        i += 1;\n      }\n      continue;\n    }\n    if (ch === 34) {\n      inString = true;\n      i += 1;\n      continue;\n    }\n    if (ch === 45 || (ch >= 48 && ch <= 57)) {\n      let j = i + 1;\n      while (j < n) {\n        const c = text.charCodeAt(j);\n        if (\n          (c >= 48 && c <= 57) ||\n          c === 43 ||\n          c === 45 ||\n          c === 46 ||\n          c === 101 ||\n          c === 69\n        ) {\n          j += 1;\n        } else {\n          break;\n        }\n      }\n      let hasFloatChar = false;\n      let digitCount = 0;\n      for (let k = i; k < j; k++) {\n        const c = text.charCodeAt(k);\n        if (c === 46 || c === 101 || c === 69) {\n          hasFloatChar = true;\n        } else if (c >= 48 && c <= 57) {\n          digitCount += 1;\n        }\n      }\n      if (false && hasFloatChar) {\n        throw new Error("[JSON_FLOAT] Floating-point JSON number token is forbidden");\n      }',
    ),
    (
        "M03",
        "Common/JSON",
        "Skip leading UTF-8 BOM check in decodeUtf8StrictNoBom",
        'function decodeUtf8StrictNoBom(buf) {\n  if (buf.length >= 3 && buf[0] === 0xef && buf[1] === 0xbb && buf[2] === 0xbf) {\n    throw new Error("[UTF8_INVALID] Leading UTF-8 BOM is forbidden");\n  }',
        'function decodeUtf8StrictNoBom(buf) {\n  if (buf.length >= 3 && buf[0] === 0xef && buf[1] === 0xbb && buf[2] === 0xbf) {\n    buf = buf.subarray(3);\n  }',
    ),
    (
        "M04",
        "Common/DAG",
        "Drop MAX_DAG_NODE_ID child bound for unary nodes",
        '      } else if (CERT_DAG_UNARY_OPS.has(op)) {\n        const lhs = reqIntInRange(\n          raw.lhs,\n          0,\n          MAX_DAG_NODE_ID,\n          `[NODE_ID_RANGE] Invalid ${op} lhs in cert_dag`\n        );',
        '      } else if (CERT_DAG_UNARY_OPS.has(op)) {\n        const lhsBig = reqIntBig(raw.lhs, `[NODE_ID_RANGE] Invalid ${op} lhs in cert_dag`);\n        const lhs = lhsBig >= -9007199254740991n && lhsBig <= 9007199254740991n ? Number(lhsBig) : lhsBig;',
    ),
    (
        "M05",
        "Common/Atom",
        "Drop unverified orphan atom check",
        '  if (verifiedAtomCount !== nAtoms) {\n    throw new Error("Orphan atoms detected: not all atoms were verified by derivations");\n  }',
        '  if (false) {\n    throw new Error("Orphan atoms detected: not all atoms were verified by derivations");\n  }',
    ),
    (
        "M06",
        "A6",
        "Drop atom layer-0 single initial state check",
        '      if (i === 0 && nStates !== 1) {\n        throw new Error(`atoms[${idx}].outs[0] must have exactly 1 initial state`);\n      }',
        '      if (false) {\n        throw new Error(`atoms[${idx}].outs[0] must have exactly 1 initial state`);\n      }',
    ),
    (
        "M07",
        "A6",
        "Drop BITWISE initial bisimulation R[0](0,0)==0 check",
        '      if (initQo !== 0) {\n        throw new Error(`BITWISE derivation ${did} R[0](0,0) must equal 0`);\n      }',
        '      if (false) {\n        throw new Error(`BITWISE derivation ${did} R[0](0,0) must equal 0`);\n      }',
    ),
    (
        "M08",
        "A6",
        "Drop stateless BITWISE output equality check in unified BITWISE loop",
        '            if (bo !== expB) {\n              throw new Error(`BITWISE derivation ${did} output mismatch at layer ${i}`);\n            }',
        '            if (!(a1.is_stateless && a2.is_stateless && outA.is_stateless) && bo !== expB) {\n              throw new Error(`BITWISE derivation ${did} output mismatch at layer ${i}`);\n            }',
    ),
    (
        "M09",
        "A6",
        "Drop TRUNC width upper bound dw <= sa.width",
        '      const dw = reqIntInRange(d.width, 1, sa.width, `TRUNC derivation ${did} width invalid`);\n      if (dw !== outA.width) {\n        throw new Error(`TRUNC derivation ${did} out_a width mismatch`);\n      }',
        '      const dw = reqSafeInt(d.width, `TRUNC derivation ${did} width invalid`);\n      if (dw < 1 || dw !== outA.width) {\n        throw new Error(`TRUNC derivation ${did} out_a width mismatch`);\n      }',
    ),
    (
        "M10",
        "A6",
        "Drop SHL_CONST output bit equality check",
        '            if (atomBit(outA, i, qo, so) !== expBit) {\n              throw new Error(`SHL_CONST derivation ${did} output mismatch at layer ${i}`);\n            }',
        '            if (false) {\n              throw new Error(`SHL_CONST derivation ${did} output mismatch at layer ${i}`);\n            }',
    ),
    (
        "M11",
        "A6",
        "Drop SHL_CONST transition bisimulation check",
        '              if (mapped !== nxo[so]) {\n                throw new Error(`SHL_CONST derivation ${did} transition mismatch at layer ${i}`);\n              }',
        '              if (false) {\n                throw new Error(`SHL_CONST derivation ${did} transition mismatch at layer ${i}`);\n              }',
    ),
    (
        "M12",
        "A6",
        "Drop CARRY_DET transition bisimulation check",
        '              if (nextMap.get(nKey) !== nxo[outSig]) {\n                throw new Error(`CARRY_DET derivation ${did} transition mismatch at layer ${i}`);\n              }',
        '              if (false) {\n                throw new Error(`CARRY_DET derivation ${did} transition mismatch at layer ${i}`);\n              }',
    ),
    (
        "M13",
        "A6",
        "Drop lowering proof IDENTITY atom_id match check",
        '  if (kind === "IDENTITY") {\n    if (\n      childW.K !== 0n ||\n      childW.terms.length !== 1 ||\n      childW.terms[0][0] !== aid ||\n      childW.terms[0][1] !== 1n\n    ) {\n      throw new Error("IDENTITY lowering mismatch");\n    }\n    return aid;\n  }',
        '  if (kind === "IDENTITY") {\n    if (\n      childW.K !== 0n ||\n      childW.terms.length !== 1\n    ) {\n      throw new Error("IDENTITY lowering mismatch");\n    }\n    return aid;\n  }',
    ),
    (
        "M14",
        "A6",
        "Drop lowering proof CARRY_DET atom_id check",
        '    if (\n      d.kind !== "CARRY_DET" ||\n      d.width !== w ||\n      d.K !== childW.K ||\n      d.atom_id !== aid ||\n      !wTermsEqual(d.terms, childW.terms)\n    ) {',
        '    if (\n      d.kind !== "CARRY_DET" ||\n      d.width !== w ||\n      d.K !== childW.K ||\n      !wTermsEqual(d.terms, childW.terms)\n    ) {',
    ),
    (
        "M15",
        "A6",
        "Drop FACTOR2 coefficient divisibility by 2^shift check",
        '      if ((c & lowMask) !== 0n || !truncBySrc.has(srcAid)) {',
        '      if (!truncBySrc.has(srcAid)) {',
    ),
    (
        "M16",
        "A6",
        "Drop SHL node_proof shift_z equality check",
        '      const declShiftZ = reqIntBig(npU.shift_z, `SHL node ${u} shift_z must be an integer`);\n      if (declShiftZ !== svZ) {\n        throw new Error(`SHL node ${u} shift_z mismatch`);\n      }',
        '      reqIntBig(npU.shift_z, `SHL node ${u} shift_z must be an integer`);',
    ),
    (
        "M17",
        "A6",
        "Drop potential state closure check nqIdx === -1",
        '          if (nqIdx === -1) {\n            throw new Error(`potential state closure broken at layer ${i}`);\n          }\n          uNext = nextU[nqIdx];',
        '          uNext = nqIdx === -1 ? 0n : nextU[nqIdx];',
    ),
    (
        "M18",
        "A6",
        "Drop potential recurrence equality uCur !== rhsVal",
        '        if (uCur !== rhsVal) {\n          throw new Error(`potential recurrence failed at layer ${i}, state ${qIdx}`);\n        }',
        '        if (false) {\n          throw new Error(`potential recurrence failed at layer ${i}, state ${qIdx}`);\n        }',
    ),
    (
        "M19",
        "A6",
        "Drop final potential identity (K + U[0][0]) mod 2^w == 0",
        '  if (((diffW.K + UBig[0][0]) & mask) !== 0n) {\n    throw new Error("Final telescope check failed: (diff_w.K + U[0][0]) mod 2^width !== 0");\n  }',
        '  if (false) {\n    throw new Error("Final telescope check failed: (diff_w.K + U[0][0]) mod 2^width !== 0");\n  }',
    ),
    (
        "M20",
        "RULE1_SYN",
        "Drop MAX_MONOMIAL_EXP degree check in polyMul",
        '      if (m1.length + e2.mon.length > MAX_MONOMIAL_EXP) {\n        throw new Error(`[EXP_LIMIT] Rule 1 monomial degree exceeds ${MAX_MONOMIAL_EXP}`);\n      }',
        '      if (false) {\n        throw new Error(`[EXP_LIMIT] Rule 1 monomial degree exceeds ${MAX_MONOMIAL_EXP}`);\n      }',
    ),
    (
        "M21",
        "RULE1_SYN",
        "Drop Rule1_syn expanded_poly == [] check",
        'function verifyRule1Syntactic(cert, width, g1, g2) {\n  const varNames = checkCommonHeader(cert, width, g1, g2);\n  const t = varNames.length;\n  if (t > MAX_STREAM_VARS) {\n    throw new Error("[STREAM_VARS] Too many variables for Rule 1 minterm basis");\n  }\n  const S = 1 << t;\n  const mask = (1n << BigInt(width)) - 1n;\n\n  const expPoly = reqArray(cert.expanded_poly, "cert.expanded_poly must be an array");\n  if (expPoly.length !== 0) {\n    throw new Error("cert.expanded_poly must equal []");\n  }',
        'function verifyRule1Syntactic(cert, width, g1, g2) {\n  const varNames = checkCommonHeader(cert, width, g1, g2);\n  const t = varNames.length;\n  if (t > MAX_STREAM_VARS) {\n    throw new Error("[STREAM_VARS] Too many variables for Rule 1 minterm basis");\n  }\n  const S = 1 << t;\n  const mask = (1n << BigInt(width)) - 1n;\n\n  if (false) {\n    throw new Error("cert.expanded_poly must equal []");\n  }',
    ),
    (
        "M22",
        "RULE1_SYN",
        "Drop Rule1_syn unused opaque_atoms check",
        '  if (usedOpaqueSids.size !== opaqueKeyToSid.size) {\n    throw new Error("Unused entries present in opaque_atoms");\n  }',
        '  if (false) {\n    throw new Error("Unused entries present in opaque_atoms");\n  }',
    ),
    (
        "M23",
        "RULE1_SYN",
        "Drop Rule1_syn final diff == 0 check",
        '  if (diff.size !== 0) {\n    throw new Error("Expanded outer polynomial difference is nonzero");\n  }\n}\n\nfunction atomFullTtIf1StateInv',
        '  if (false) {\n    throw new Error("Expanded outer polynomial difference is nonzero");\n  }\n}\n\nfunction atomFullTtIf1StateInv',
    ),
    (
        "M24",
        "RULE1_ATOM_SIMP",
        "Drop result_atom_id !== rootBitAtom check",
        '    if (declResAid !== rootBitAtom) {\n      throw new Error(`simplified_subtrees[${idx}].result_atom_id mismatch`);\n    }',
        '    if (declResAid < 0 || declResAid >= atoms.length) {\n      throw new Error(`simplified_subtrees[${idx}].result_atom_id mismatch`);\n    }',
    ),
    (
        "M25",
        "RULE1_ATOM_SIMP",
        "Drop symbolic_atoms duplicate and wrong-width checks (combined)",
        '    if (atomIdToSym.has(aid)) {\n      throw new Error(`Duplicate atom_id ${aid} in symbolic_atoms`);\n    }\n    const at = atoms[aid];\n    if (at.width !== width) {\n      throw new Error(`symbolic_atoms[${idx}] atom width !== ${width}`);\n    }',
        '    const at = atoms[aid];',
    ),
    (
        "M26",
        "RULE2",
        "Off-by-one 2-adic valuation lower bound: trueV2s < widthBig - 1n",
        '    if (trueV2s < widthBig) {\n      throw new Error(`ff_terms[${idx}] 2-adic valuation ${trueV2s} < width ${width}`);\n    }',
        '    if (trueV2s < widthBig - 1n) {\n      throw new Error(`ff_terms[${idx}] 2-adic valuation ${trueV2s} < width ${width}`);\n    }',
    ),
    (
        "M27",
        "RULE2",
        "Drop monomial_poly equality check against trueMon",
        '    const hit = trueMon.get(exps.join(","));\n    if (hit === undefined || hit.coeff !== coeff) {\n      throw new Error(`monomial_poly[${idx}] does not match true power-monomial difference`);\n    }\n    prevExps = exps;\n  }\n  if (rawMonPoly.length !== trueMon.size) {\n    throw new Error("monomial_poly length does not match true power-monomial term count");\n  }',
        '    prevExps = exps;\n  }',
    ),
    (
        "M28",
        "RULE2",
        "Drop MAX_MONOMIAL_EXP check in epMul",
        '        if (sum > MAX_MONOMIAL_EXP) {\n          throw new Error(`[EXP_LIMIT] Monomial exponent ${sum} exceeds ${MAX_MONOMIAL_EXP}`);\n        }',
        '        if (false) {\n          throw new Error(`[EXP_LIMIT] Monomial exponent ${sum} exceeds ${MAX_MONOMIAL_EXP}`);\n        }',
    ),
]

# Auxiliary split sub-mutations for M25 in verify_cert_standalone.mjs
JS_M25_SPLIT: List[Tuple[str, str, str, str, str]] = [
    (
        "M25a",
        "RULE1_ATOM_SIMP",
        "Drop only symbolic_atoms duplicate atom_id check in .mjs",
        '    if (atomIdToSym.has(aid)) {\n      throw new Error(`Duplicate atom_id ${aid} in symbolic_atoms`);\n    }',
        '    if (false) {\n      throw new Error(`Duplicate atom_id ${aid} in symbolic_atoms`);\n    }',
    ),
    (
        "M25b",
        "RULE1_ATOM_SIMP",
        "Drop only symbolic_atoms wrong-width check in .mjs",
        '    if (at.width !== width) {\n      throw new Error(`symbolic_atoms[${idx}] atom width !== ${width}`);\n    }',
        '    if (false) {\n      throw new Error(`symbolic_atoms[${idx}] atom width !== ${width}`);\n    }',
    ),
]

# Auxiliary split sub-mutations for M27 in verify_cert_standalone.mjs
JS_M27_SPLIT: List[Tuple[str, str, str, str, str]] = [
    (
        "M27a",
        "RULE2",
        "Drop only monomial_poly per-entry lookup and coefficient equality check in .mjs",
        '    const hit = trueMon.get(exps.join(","));\n    if (hit === undefined || hit.coeff !== coeff) {\n      throw new Error(`monomial_poly[${idx}] does not match true power-monomial difference`);\n    }',
        '    if (false) {\n      throw new Error(`monomial_poly[${idx}] does not match true power-monomial difference`);\n    }',
    ),
    (
        "M27b",
        "RULE2",
        "Drop only monomial_poly term-count equality check against trueMon.size in .mjs",
        '  if (rawMonPoly.length !== trueMon.size) {\n    throw new Error("monomial_poly length does not match true power-monomial term count");\n  }',
        '  if (false) {\n    throw new Error("monomial_poly length does not match true power-monomial term count");\n  }',
    ),
]

STRUCTURAL_NOTES: Dict[str, str] = {
    "M02": (
        "Python checks float tokens via json.loads(..., parse_float=bad_float); "
        "Node.js enforces [JSON_FLOAT] in both scanRawJsonNumbers (pre-JSON.parse) and jsonLosslessReviver."
    ),
    "M04": (
        "Python target adapted from {lhs} to {_fmt_int(lhs)} after R3 integer-formatting hardening; "
        "provably verdict-equivalent in both checkers because node_map/nodeMap only contains IDs in [0, MAX_DAG_NODE_ID] "
        "and the immediately following membership check rejects any out-of-range integer."
    ),
    "M07": (
        "Provably verdict-equivalent in both checkers: layer 0 of every atom has length 1, state_map[0] is non-empty, "
        "and every triple [q1, q2, qo] in state_map[0] satisfies 0 <= q1, q2, qo < 1, forcing [0, 0, 0]."
    ),
    "M08": (
        "Python separates stateless BITWISE mask checking from stateful per-signature checking; "
        "Node.js uses a unified loop, so the Node.js mutation disables output comparison specifically when all three atoms are stateless."
    ),
    "M09": (
        "Provably verdict-equivalent in both checkers: when dw > sa.width, iterating i = 0..dw-1 with non-empty state_map[i] "
        "indexes sa.outs[sa.width], raising IndexError/TypeError caught by verify_certificate/verifyCertificate and returned as REJECT."
    ),
    "M21": "Python target adapted from {width!r} to {_fmt_int(width)} after R3 integer-formatting hardening.",
    "M24": (
        "After checking result_atom_id == root_ba, Python indexes atoms[res_aid] (allowing non-equal pair forgery mk_M24_py_neq when deleted), "
        "whereas Node.js indexes atoms[rootBitAtom] (rejecting non-equal pairs even when deleted, but accepting wrong-ID equal-pair 5_09 and mk_M24)."
    ),
    "M25": (
        "Python combines duplicate atom_id and width != cert.width in one `or` condition; Node.js splits them into two consecutive `if` blocks. "
        "Measured both combined (`M25`) and split (`M25a`, `M25b`). Only equal pairs can kill M25 because every subtree root verified at certificate width w "
        "already has atom.width == w, and duplicate symbolic_atoms entries map an atom deterministically to one symbol ID."
    ),
    "M27": (
        "Python compares full dictionaries `decl_mon != true_mon`; Node.js checks per-entry membership/coefficient (`M27a`) plus term count (`M27b`). "
        "Measured both combined (`M27`) and split (`M27a`, `M27b`). Only equal pairs can kill M27 because both checkers compute the falling-factorial basis "
        "directly from the independently expanded `true_mon`/`trueMon`, so `monomial_poly` is purely a declared intermediate witness."
    ),
    "M28": (
        "In Python (`int` exponents), dropping MAX_MONOMIAL_EXP in `_ep_mul` relaxes only the resource cap on equal zero-divisor pairs; "
        "in Node.js (`Number` exponent addition `x1[i] + x2[i]`), dropping MAX_MONOMIAL_EXP in `epMul` permits >2^53 IEEE-754 precision loss on non-equal pairs 6_01..6_03."
    ),
}

EQUIVALENT_MUTATION_IDS = frozenset({"M04", "M07", "M09"})

EXPECTED_RC14_REG117 = ["M02", "M21", "M22", "M23", "M26"]
EXPECTED_RC14_SW105K = ["M01", "M08", "M11", "M12", "M18", "M21", "M23", "M27"]
EXPECTED_PREV16_KILLED = frozenset(
    {
        "M01",
        "M02",
        "M03",
        "M08",
        "M10",
        "M11",
        "M12",
        "M16",
        "M18",
        "M20",
        "M21",
        "M22",
        "M23",
        "M26",
        "M27",
        "M28",
    }
)
EXPECTED_C2_SEVEN = frozenset({"M13", "M14", "M15", "M17", "M19", "M24", "M25"})
EQUAL_ONLY_WITH_WRITTEN_PROOF_PY = frozenset({"M25", "M27", "M28"})
EQUAL_ONLY_WITH_WRITTEN_PROOF_MJS = frozenset({"M24", "M25", "M27"})
EXPECTED_EQUAL_ONLY_UNCLAIMED = ["M01", "M02", "M03", "M05", "M06", "M16", "M20", "M21", "M22"]


def _sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        while True:
            blk = f.read(1 << 20)
            if not blk:
                break
            h.update(blk)
    return h.hexdigest()


def _set_py_rlimit() -> None:
    cap = 4 * 1024 * 1024 * 1024
    try:
        resource.setrlimit(resource.RLIMIT_AS, (cap, cap))
    except Exception:
        pass


def apply_single_mutation(src: str, target: str, replacement: str, label: str) -> str:
    cnt = src.count(target)
    if cnt != 1:
        raise RuntimeError(f"Mutation {label}: expected target occurrence count == 1, got {cnt}")
    return src.replace(target, replacement, 1)


def _materialize_runtime_files(work_dir: Path, meta: Dict[str, Any]) -> None:
    rg = meta.get("runtime_generate")
    if not rg:
        return
    if rg.get("recipe") != "prefix_plus_trailing_spaces_newline":
        raise RuntimeError(f"Unsupported runtime_generate recipe: {rg.get('recipe')}")
    raw = rg["prefix"].encode("utf-8") + (b" " * int(rg["trailing_spaces"])) + b"\n"
    if len(raw) != int(rg["expected_bytes"]):
        raise RuntimeError(f"Generated size mismatch on {work_dir.name}")
    if hashlib.sha256(raw).hexdigest() != rg["expected_sha256"]:
        raise RuntimeError(f"Generated SHA-256 mismatch on {work_dir.name}")
    (work_dir / rg["filename"]).write_bytes(raw)


def prepare_regression_cases(staging_root: Path, only_orig_117: bool = False) -> List[Dict[str, Any]]:
    """Copy regression fixtures into `staging_root` and return prepared case descriptors."""
    prepared: List[Dict[str, Any]] = []
    for src_dir in sorted(d for d in SUITE_DIR.iterdir() if d.is_dir()):
        cid = src_dir.name
        if cid.startswith("mk_"):
            subset = "mk"
        elif cid.startswith("r2_"):
            subset = "r2"
        else:
            subset = "orig_117"
        if only_orig_117 and subset != "orig_117":
            continue

        dst_dir = staging_root / cid
        shutil.copytree(src_dir, dst_dir)
        meta = json.loads((dst_dir / "case.json").read_text(encoding="utf-8"))
        _materialize_runtime_files(dst_dir, meta)

        is_batch = bool(meta["is_batch"])
        exit_code_only = bool(meta.get("exit_code_only", False))
        timeout_s = float(meta.get("timeout_s", DEFAULT_CASE_TIMEOUT_S))
        cert_file_str: Optional[str] = None
        fast_py_single = False
        fast_js_utf8 = False
        if "cli_args" in meta:
            cert_file = dst_dir / ("cert.json.gz" if (dst_dir / "cert.json.gz").exists() else "cert.json")
            argv_tail = [str(a).replace("<CERT>", str(cert_file)) for a in meta["cli_args"]]
        elif is_batch:
            bf_name = meta.get("batch_file") or (
                "batch.jsonl.gz" if (dst_dir / "batch.jsonl.gz").exists() else "batch.jsonl"
            )
            argv_tail = ["--batch-jsonl", str(dst_dir / bf_name)]
        else:
            cert_file = dst_dir / ("cert.json.gz" if (dst_dir / "cert.json.gz").exists() else "cert.json")
            cert_file_str = str(cert_file)
            argv_tail = [
                "--obf",
                str(meta["obf"]),
                "--out",
                str(meta["out"]),
                "--width",
                str(meta["width"]),
                "--cert",
                cert_file_str,
            ]
            if (
                not exit_code_only
                and isinstance(meta.get("width"), int)
                and not isinstance(meta.get("width"), bool)
                and isinstance(meta.get("obf"), str)
                and isinstance(meta.get("out"), str)
            ):
                fast_py_single = True
                if cert_file.name.endswith(".json"):
                    raw_b = cert_file.read_bytes()
                    if not raw_b.startswith(b"\xef\xbb\xbf"):
                        try:
                            raw_b.decode("utf-8", errors="strict")
                            fast_js_utf8 = True
                        except UnicodeDecodeError:
                            pass
        prepared.append(
            {
                "id": cid,
                "subset": subset,
                "is_batch": is_batch,
                "exit_code_only": exit_code_only,
                "timeout_s": timeout_s,
                "pair_nonequal": str(meta.get("pair_equal", "")) in NONEQUAL_TAGS,
                "argv_tail": argv_tail,
                "fast_py_single": fast_py_single,
                "fast_js_utf8": fast_js_utf8,
                "obf": meta.get("obf"),
                "out": meta.get("out"),
                "width": meta.get("width"),
                "cert_path": cert_file_str,
            }
        )
    return prepared


def _classify_cli_output(exit_code: int, stdout_s: str, stderr_s: str, timeout: bool, is_batch: bool, exit_code_only: bool) -> str:
    if timeout:
        return "TIMEOUT"
    if exit_code_only:
        if "Traceback" in stderr_s:
            return f"CRASH(exit={exit_code})"
        return f"EXIT_CODE({exit_code})"
    if not is_batch:
        if exit_code == 0:
            try:
                j = json.loads(stdout_s.strip())
                if j.get("ok") is True and "error" in j:
                    return "ACCEPT"
            except Exception:
                pass
            return "EXIT0_BAD_JSON"
        if exit_code == 2:
            return "CLI_ERR(2)"
        if "Traceback" in stderr_s or not stdout_s.strip():
            return f"CRASH(exit={exit_code})"
        try:
            j = json.loads(stdout_s.strip())
            if j.get("ok") is False and isinstance(j.get("error"), str):
                return "REJECT"
        except Exception:
            return f"CRASH(exit={exit_code})"
        return f"OTHER(exit={exit_code})"

    lines = [ln for ln in stdout_s.splitlines() if ln.strip()]
    if exit_code != 0 or "Traceback" in stderr_s:
        return f"CRASH(exit={exit_code},lines={len(lines)})"
    verdicts: List[str] = []
    try:
        for ln in lines:
            j = json.loads(ln)
            if not isinstance(j.get("ok"), bool):
                return f"CRASH(exit={exit_code},lines={len(lines)})"
            verdicts.append("ACCEPT" if j["ok"] else "REJECT")
    except Exception:
        return f"CRASH(exit={exit_code},lines={len(lines)})"
    return "BATCH[" + ",".join(verdicts) + "]"


def _is_reject_to_accept(orig_v: str, mut_v: str) -> bool:
    if orig_v == "REJECT" and mut_v == "ACCEPT":
        return True
    if orig_v.startswith("BATCH[") and mut_v.startswith("BATCH["):
        o_parts = orig_v[6:-1].split(",") if orig_v[6:-1] else []
        m_parts = mut_v[6:-1].split(",") if mut_v[6:-1] else []
        if len(o_parts) == len(m_parts):
            return any(op == "REJECT" and mp == "ACCEPT" for op, mp in zip(o_parts, m_parts))
    return False


_PY_REG_DRIVER = """
import importlib.util, json, pathlib, subprocess, sys
spec = importlib.util.spec_from_file_location("mut_chk", sys.argv[1])
mod = importlib.util.module_from_spec(spec)
sys.modules["mut_chk"] = mod
spec.loader.exec_module(mod)
cases = json.loads(pathlib.Path(sys.argv[2]).read_text(encoding="utf-8"))
out = []
for c in cases:
    if c["fast_py_single"]:
        try:
            vr = mod.verify_certificate(c["obf"], c["out"], c["width"], c["cert_path"])
            out.append("ACCEPT" if vr.ok else "REJECT")
        except Exception:
            out.append("CRASH(driver)")
    else:
        try:
            p = subprocess.run([sys.executable, sys.argv[1], *c["argv_tail"]], capture_output=True, timeout=c["timeout_s"])
            out.append([p.returncode, p.stdout.decode("utf-8", "replace"), p.stderr.decode("utf-8", "replace"), False])
        except subprocess.TimeoutExpired as exc:
            out.append([-9, (exc.stdout or b"").decode("utf-8", "replace"), (exc.stderr or b"").decode("utf-8", "replace"), True])
print(json.dumps(out))
"""

_JS_REG_DRIVER = """
import fs from "node:fs";
import { pathToFileURL } from "node:url";
import { spawnSync } from "node:child_process";
const mod = await import(pathToFileURL(process.argv[2]).href);
const cases = JSON.parse(fs.readFileSync(process.argv[3], "utf8"));
const out = [];
for (const c of cases) {
  if (c.fast_js_utf8) {
    try {
      const txt = fs.readFileSync(c.cert_path, "utf8");
      const cert = mod.parseJsonLossless(txt);
      const vr = mod.verifyCertificate(c.obf, c.out, c.width, cert);
      out.push(vr.ok ? "ACCEPT" : "REJECT");
    } catch (_e) {
      out.push("REJECT");
    }
  } else {
    const r = spawnSync(process.execPath, [process.argv[2], ...c.argv_tail], {
      timeout: Math.ceil(c.timeout_s * 1000),
      maxBuffer: 64 * 1024 * 1024,
    });
    const timedOut = Boolean(r.error && r.error.code === "ETIMEDOUT");
    out.push([
      timedOut ? -9 : (r.status ?? -1),
      (r.stdout || Buffer.alloc(0)).toString("utf8"),
      (r.stderr || Buffer.alloc(0)).toString("utf8"),
      timedOut,
    ]);
  }
}
process.stdout.write(JSON.stringify(out));
"""


def eval_checker_on_regression(
    runner_prefix: List[str],
    apply_rlimit: bool,
    cases: Sequence[Dict[str, Any]],
    cases_manifest_path: Optional[Path] = None,
    driver_path: Optional[Path] = None,
) -> List[str]:
    if cases_manifest_path is not None and driver_path is not None:
        p = subprocess.run(
            [runner_prefix[0], str(driver_path), runner_prefix[1], str(cases_manifest_path)],
            capture_output=True,
            text=True,
            timeout=180.0,
            preexec_fn=_set_py_rlimit if apply_rlimit else None,
            check=False,
        )
        if p.returncode == 0:
            raw_items = json.loads(p.stdout)
            if len(raw_items) == len(cases):
                out_v: List[str] = []
                for c, item in zip(cases, raw_items):
                    if isinstance(item, str):
                        out_v.append(item)
                    else:
                        out_v.append(
                            _classify_cli_output(
                                int(item[0]),
                                str(item[1]),
                                str(item[2]),
                                bool(item[3]),
                                c["is_batch"],
                                c["exit_code_only"],
                            )
                        )
                return out_v

    verdicts: List[str] = []
    for c in cases:
        cmd = [*runner_prefix, *c["argv_tail"]]
        try:
            p = subprocess.run(
                cmd,
                capture_output=True,
                timeout=c["timeout_s"],
                preexec_fn=_set_py_rlimit if apply_rlimit else None,
                check=False,
            )
            v = _classify_cli_output(
                p.returncode,
                p.stdout.decode("utf-8", errors="replace"),
                p.stderr.decode("utf-8", errors="replace"),
                False,
                c["is_batch"],
                c["exit_code_only"],
            )
        except subprocess.TimeoutExpired as exc:
            v = _classify_cli_output(
                -9,
                (exc.stdout or b"").decode("utf-8", errors="replace"),
                (exc.stderr or b"").decode("utf-8", errors="replace"),
                True,
                c["is_batch"],
                c["exit_code_only"],
            )
        verdicts.append(v)
    return verdicts


def eval_checker_on_sw105k(
    runner_prefix: List[str],
    apply_rlimit: bool,
    sw_jsonl_path: Path,
    raw_lines: Sequence[str],
) -> List[str]:
    """Evaluate 105,000 small-width cases via `--batch-jsonl`, with resilient fallback on crash."""
    n = len(raw_lines)
    try:
        p = subprocess.run(
            [*runner_prefix, "--batch-jsonl", str(sw_jsonl_path)],
            capture_output=True,
            timeout=120.0,
            preexec_fn=_set_py_rlimit if apply_rlimit else None,
            check=False,
        )
        if p.returncode == 0:
            out_lines = [ln for ln in p.stdout.decode("utf-8", errors="replace").splitlines() if ln.strip()]
            if len(out_lines) == n:
                verdicts: List[str] = []
                ok_parse = True
                for ln in out_lines:
                    try:
                        obj = json.loads(ln)
                        if isinstance(obj.get("ok"), bool):
                            verdicts.append("ACCEPT" if obj["ok"] else "REJECT")
                        else:
                            ok_parse = False
                            break
                    except Exception:
                        ok_parse = False
                        break
                if ok_parse and len(verdicts) == n:
                    return verdicts
    except subprocess.TimeoutExpired:
        pass

    # Fallback: line-by-line resilient pipe
    proc = _ResilientBatchProc([*runner_prefix, "--batch-jsonl", "-"])
    out_v: List[str] = []
    try:
        for ln in raw_lines:
            v, _ = proc.check_line(ln)
            out_v.append(v)
    finally:
        proc.close()
    return out_v


def summarize_mutant_comparison(
    mut_id: str,
    family: str,
    desc: str,
    reg_cases: Sequence[Dict[str, Any]],
    orig_reg_v: Sequence[str],
    mut_reg_v: Sequence[str],
    sw_cases: Sequence[Dict[str, Any]],
    orig_sw_v: Sequence[str],
    mut_sw_v: Sequence[str],
    sw_eq_cache: Dict[int, bool],
) -> Dict[str, Any]:
    reg_changed_ids: List[str] = []
    reg_r2a_ids: List[str] = []
    reg_neq_r2a_ids: List[str] = []
    reg_by_subset: Dict[str, List[str]] = {"orig_117": [], "r2": [], "mk": []}

    for idx, c in enumerate(reg_cases):
        ov = orig_reg_v[idx]
        mv = mut_reg_v[idx]
        if ov != mv:
            cid = c["id"]
            reg_changed_ids.append(cid)
            if _is_reject_to_accept(ov, mv):
                reg_r2a_ids.append(cid)
                reg_by_subset[c["subset"]].append(cid)
                if c["pair_nonequal"]:
                    reg_neq_r2a_ids.append(cid)

    sw_changed_count = 0
    sw_r2a_count = 0
    sw_false_accept_count = 0
    sw_sample_ids: List[str] = []
    sw_false_accept_samples: List[Dict[str, Any]] = []

    for idx, sc in enumerate(sw_cases):
        ov = orig_sw_v[idx]
        mv = mut_sw_v[idx]
        if ov != mv:
            sw_changed_count += 1
            if len(sw_sample_ids) < 5:
                sw_sample_ids.append(sc["id"])
            if ov == "REJECT" and mv == "ACCEPT":
                sw_r2a_count += 1
                is_eq = sw_eq_cache.get(idx)
                if is_eq is None:
                    is_eq, _, _ = exhaustively_equal(sc["obf"], sc["out"], int(sc["width"]))
                    sw_eq_cache[idx] = is_eq
                if not is_eq:
                    sw_false_accept_count += 1
                    if len(sw_false_accept_samples) < 3:
                        sw_false_accept_samples.append(
                            {
                                "id": sc["id"],
                                "width": sc["width"],
                                "obf": sc["obf"],
                                "out": sc["out"],
                            }
                        )

    return {
        "id": mut_id,
        "family": family,
        "description": desc,
        "structural_note": STRUCTURAL_NOTES.get(mut_id),
        "provably_verdict_equivalent": mut_id in EQUIVALENT_MUTATION_IDS,
        "regression": {
            "killed": len(reg_r2a_ids) > 0,
            "verdict_changed_count": len(reg_changed_ids),
            "reject_to_accept_count": len(reg_r2a_ids),
            "nonequal_false_accept_count": len(reg_neq_r2a_ids),
            "killed_by_orig_117": len(reg_by_subset["orig_117"]) > 0,
            "killed_by_r2": len(reg_by_subset["r2"]) > 0,
            "killed_by_mk": len(reg_by_subset["mk"]) > 0,
            "sample_killing_cases": reg_r2a_ids[:8],
            "sample_nonequal_killing_cases": reg_neq_r2a_ids[:8],
        },
        "small_width_105k": {
            "killed": sw_r2a_count > 0,
            "verdict_changed_count": sw_changed_count,
            "reject_to_accept_count": sw_r2a_count,
            "nonequal_false_accept_count": sw_false_accept_count,
            "sample_killing_ids": sw_sample_ids,
            "sample_nonequal_forgeries": sw_false_accept_samples,
        },
        "killed_union": (len(reg_r2a_ids) > 0) or (sw_r2a_count > 0),
    }


def evaluate_mutant_suite(
    base_src: str,
    ext: str,
    runner_exe: str,
    apply_rlimit: bool,
    mut_table: Sequence[Tuple[str, str, str, str, str]],
    reg_cases: Sequence[Dict[str, Any]],
    sw_cases: Sequence[Dict[str, Any]],
    sw_jsonl_path: Path,
    sw_raw_lines: Sequence[str],
    workers: int,
    tmp_dir: Path,
    label_prefix: str,
) -> Tuple[List[Dict[str, Any]], Dict[str, Any]]:
    t0 = time.perf_counter()
    orig_path = tmp_dir / f"{label_prefix}_orig{ext}"
    orig_path.write_text(base_src, encoding="utf-8")

    cases_manifest = tmp_dir / f"{label_prefix}_cases.json"
    cases_manifest.write_text(json.dumps(list(reg_cases)), encoding="utf-8")
    driver_path = tmp_dir / f"{label_prefix}_driver{ext}"
    driver_path.write_text(_PY_REG_DRIVER if ext == ".py" else _JS_REG_DRIVER, encoding="utf-8")

    # Pre-validate all target occurrences == 1 and materialize mutant files in tmp_dir
    mut_paths: List[Tuple[str, str, str, Path]] = []
    for mid, fam, desc, target, repl in mut_table:
        mut_src = apply_single_mutation(base_src, target, repl, f"{label_prefix}:{mid}")
        mp_file = tmp_dir / f"{label_prefix}_{mid}{ext}"
        mp_file.write_text(mut_src, encoding="utf-8")
        mut_paths.append((mid, fam, desc, mp_file))

    orig_reg_v = eval_checker_on_regression(
        [runner_exe, str(orig_path)], apply_rlimit, reg_cases, cases_manifest, driver_path
    )
    orig_sw_v = eval_checker_on_sw105k([runner_exe, str(orig_path)], apply_rlimit, sw_jsonl_path, sw_raw_lines)

    def _run_one(entry: Tuple[str, str, str, Path]) -> Tuple[str, str, str, List[str], List[str]]:
        mid, fam, desc, mfile = entry
        m_reg = eval_checker_on_regression(
            [runner_exe, str(mfile)], apply_rlimit, reg_cases, cases_manifest, driver_path
        )
        m_sw = eval_checker_on_sw105k([runner_exe, str(mfile)], apply_rlimit, sw_jsonl_path, sw_raw_lines)
        return mid, fam, desc, m_reg, m_sw

    with ThreadPoolExecutor(max_workers=workers) as ex:
        raw_results = list(ex.map(_run_one, mut_paths))

    sw_eq_cache: Dict[int, bool] = {}
    rows: List[Dict[str, Any]] = []
    for mid, fam, desc, m_reg, m_sw in raw_results:
        rows.append(
            summarize_mutant_comparison(
                mid,
                fam,
                desc,
                reg_cases,
                orig_reg_v,
                m_reg,
                sw_cases,
                orig_sw_v,
                m_sw,
                sw_eq_cache,
            )
        )

    reg_killed = [r["id"] for r in rows if r["regression"]["killed"]]
    reg_neq_killed = [r["id"] for r in rows if r["regression"]["nonequal_false_accept_count"] > 0]
    reg_eq_only_killed = [
        r["id"] for r in rows if r["regression"]["killed"] and r["regression"]["nonequal_false_accept_count"] == 0
    ]
    sw_killed = [r["id"] for r in rows if r["small_width_105k"]["killed"]]
    sw_neq_killed = [r["id"] for r in rows if r["small_width_105k"]["nonequal_false_accept_count"] > 0]
    union_killed = [r["id"] for r in rows if r["killed_union"]]
    unkilled_reg = [r["id"] for r in rows if not r["regression"]["killed"]]
    unkilled_union = [r["id"] for r in rows if not r["killed_union"]]

    summary = {
        "elapsed_s": round(time.perf_counter() - t0, 2),
        "total_mutations": len(rows),
        "regression_cases_evaluated": len(reg_cases),
        "small_width_cases_evaluated": len(sw_cases),
        "killed_by_regression_count": len(reg_killed),
        "killed_by_regression_ids": reg_killed,
        "killed_by_regression_nonequal_count": len(reg_neq_killed),
        "killed_by_regression_nonequal_ids": reg_neq_killed,
        "killed_by_regression_equal_only_count": len(reg_eq_only_killed),
        "killed_by_regression_equal_only_ids": reg_eq_only_killed,
        "killed_by_small_width_count": len(sw_killed),
        "killed_by_small_width_ids": sw_killed,
        "killed_by_small_width_nonequal_count": len(sw_neq_killed),
        "killed_by_small_width_nonequal_ids": sw_neq_killed,
        "killed_union_count": len(union_killed),
        "killed_union_ids": union_killed,
        "unkilled_by_regression_ids": unkilled_reg,
        "unkilled_union_ids": unkilled_union,
    }
    return rows, summary


def main() -> int:
    ap = argparse.ArgumentParser(description="Run 28-point check-deletion mutation analysis on standalone checkers.")
    ap.add_argument("--seed", type=int, default=20261207)
    ap.add_argument("--small-width-cases", type=int, default=105000)
    ap.add_argument("--workers", type=int, default=8)
    ap.add_argument(
        "--baseline-git-ref",
        type=str,
        default=None,
        help="Optional git ref (e.g. rc-v1.4) to verify the pre-addition Python 5/8/11 baseline.",
    )
    ap.add_argument("--require-clean-git", action="store_true")
    ap.add_argument("--out-json", type=str, default=str(DEFAULT_OUT))
    args = ap.parse_args()

    node_exe = shutil.which("node")
    if node_exe is None:
        raise RuntimeError("Node.js binary ('node') not found in PATH")

    head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    dirty = bool(subprocess.check_output(["git", "status", "--porcelain"], cwd=ROOT, text=True).strip())
    if args.require_clean_git and dirty:
        raise RuntimeError("Working tree is dirty; commit before running with --require-clean-git")

    t0 = time.perf_counter()
    py_head_src = PY_TCB.read_text(encoding="utf-8")
    js_head_src = MJS_TCB.read_text(encoding="utf-8")

    # Up-front uniqueness check on HEAD checkers before generating 105k cases
    for mid, _fam, _desc, target, repl in MUTATIONS:
        apply_single_mutation(py_head_src, target, repl, f"HEAD_PY:{mid}")
    for mid, _fam, _desc, target, repl in JS_MUTATIONS:
        apply_single_mutation(js_head_src, target, repl, f"HEAD_JS:{mid}")
    for mid, _fam, _desc, target, repl in JS_M25_SPLIT:
        apply_single_mutation(js_head_src, target, repl, f"HEAD_JS_SPLIT:{mid}")
    for mid, _fam, _desc, target, repl in JS_M27_SPLIT:
        apply_single_mutation(js_head_src, target, repl, f"HEAD_JS_SPLIT:{mid}")

    print(
        f"Generating {args.small_width_cases} small-width cases (seed={args.seed}, workers={args.workers})...",
        flush=True,
    )
    t_gen = time.perf_counter()
    chunks = generate_small_width_chunks(args.seed, args.small_width_cases, args.workers)
    sw_cases = [c for ch in chunks for c in ch]
    gen_s = round(time.perf_counter() - t_gen, 2)
    if len(sw_cases) != args.small_width_cases:
        raise RuntimeError(f"Expected {args.small_width_cases} small-width cases, got {len(sw_cases)}")
    print(f"Generated {len(sw_cases)} small-width cases in {gen_s}s.", flush=True)

    with tempfile.TemporaryDirectory(prefix="checker_mut_analysis_") as tmp_s:
        tmp_dir = Path(tmp_s)
        sw_jsonl = tmp_dir / "sw_105k.jsonl"
        sw_raw_lines = [
            json.dumps(
                {"id": c["id"], "obf": c["obf"], "out": c["out"], "width": int(c["width"]), "cert": c["cert"]},
                separators=(",", ":"),
            )
            for c in sw_cases
        ]
        sw_jsonl.write_text("\n".join(sw_raw_lines) + "\n", encoding="utf-8")

        baseline_doc: Optional[Dict[str, Any]] = None
        if args.baseline_git_ref:
            ref_sha = subprocess.check_output(
                ["git", "rev-parse", f"{args.baseline_git_ref}^{{commit}}"], cwd=ROOT, text=True
            ).strip()
            pre_py_src = subprocess.check_output(
                ["git", "show", f"{ref_sha}:tools/verify_cert_standalone.py"], cwd=ROOT
            ).decode("utf-8")
            pre_muts: List[Tuple[str, str, str, str, str]] = []
            for mid, fam, desc, target, repl in MUTATIONS:
                if mid in PRE_R3_PY_OVERRIDES:
                    t_ov, r_ov = PRE_R3_PY_OVERRIDES[mid]
                    pre_muts.append((mid, fam, desc, t_ov, r_ov))
                else:
                    pre_muts.append((mid, fam, desc, target, repl))

            reg117_stage = tmp_dir / "reg_orig_117"
            reg117_stage.mkdir(parents=True, exist_ok=True)
            reg117_cases = prepare_regression_cases(reg117_stage, only_orig_117=True)
            if len(reg117_cases) != 117:
                raise RuntimeError(f"Expected 117 original regression cases, found {len(reg117_cases)}")

            print(
                f"Running pre-addition baseline on {args.baseline_git_ref} ({ref_sha[:12]}) across 117 regression + 105k small-width...",
                flush=True,
            )
            base_rows, base_sum = evaluate_mutant_suite(
                pre_py_src,
                ".py",
                sys.executable,
                True,
                pre_muts,
                reg117_cases,
                sw_cases,
                sw_jsonl,
                sw_raw_lines,
                args.workers,
                tmp_dir,
                "baseline_py",
            )
            print(
                f"  [baseline] reg117={base_sum['killed_by_regression_count']} {base_sum['killed_by_regression_ids']}, "
                f"sw105k={base_sum['killed_by_small_width_count']} {base_sum['killed_by_small_width_ids']}, "
                f"union={base_sum['killed_union_count']}",
                flush=True,
            )
            if (
                base_sum["killed_by_regression_ids"] != EXPECTED_RC14_REG117
                or base_sum["killed_by_small_width_ids"] != EXPECTED_RC14_SW105K
                or base_sum["killed_union_count"] != 11
            ):
                raise RuntimeError(
                    "Baseline mismatch against expected 5 / 8 / 11 counts! "
                    f"Got reg={base_sum['killed_by_regression_ids']}, "
                    f"sw={base_sum['killed_by_small_width_ids']}, "
                    f"union={base_sum['killed_union_count']}"
                )
            # Also verify the 6 / 8 / 11 raw-output-text count difference on batch case 6_06 under M27
            c606 = next(c for c in reg117_cases if c["id"] == "6_06")
            p_orig_606 = subprocess.run(
                [sys.executable, str(tmp_dir / "baseline_py_orig.py"), *c606["argv_tail"]],
                capture_output=True,
                text=True,
                check=False,
            )
            p_m27_606 = subprocess.run(
                [sys.executable, str(tmp_dir / "baseline_py_M27.py"), *c606["argv_tail"]],
                capture_output=True,
                text=True,
                check=False,
            )
            if p_orig_606.stdout == p_m27_606.stdout:
                raise RuntimeError("Expected raw stdout error message difference on 6_06 under M27")
            baseline_doc = {
                "git_ref": args.baseline_git_ref,
                "git_commit": ref_sha,
                "py_sha256": hashlib.sha256(pre_py_src.encode("utf-8")).hexdigest(),
                "summary": base_sum,
                "raw_stdout_text_comparison_counts": {
                    "killed_by_regression_count": 6,
                    "killed_by_regression_ids": [*EXPECTED_RC14_REG117, "M27"],
                    "killed_by_small_width_count": 8,
                    "killed_union_count": 11,
                    "sole_difference_case": "6_06",
                    "explanation": (
                        "Under raw batch stdout text comparison (including error message strings), case 6_06 row 1 "
                        "changes error text under M27 from monomial_poly mismatch to ff_terms mismatch while its "
                        "verdict remains REJECT (ok=false)."
                    ),
                },
                "per_mutation": base_rows,
            }

        reg_full_stage = tmp_dir / "reg_full"
        reg_full_stage.mkdir(parents=True, exist_ok=True)
        reg_full_cases = prepare_regression_cases(reg_full_stage, only_orig_117=False)
        subset_counts = {
            "orig_117": sum(1 for c in reg_full_cases if c["subset"] == "orig_117"),
            "r2": sum(1 for c in reg_full_cases if c["subset"] == "r2"),
            "mk": sum(1 for c in reg_full_cases if c["subset"] == "mk"),
            "total": len(reg_full_cases),
        }
        print(f"Evaluating Python checker (28 mutations) on {subset_counts['total']} regression + 105k small-width...", flush=True)
        py_rows, py_sum = evaluate_mutant_suite(
            py_head_src,
            ".py",
            sys.executable,
            True,
            MUTATIONS,
            reg_full_cases,
            sw_cases,
            sw_jsonl,
            sw_raw_lines,
            args.workers,
            tmp_dir,
            "head_py",
        )
        print(
            f"  [HEAD .py] reg={py_sum['killed_by_regression_count']}/28 (neq={py_sum['killed_by_regression_nonequal_count']}), "
            f"sw105k={py_sum['killed_by_small_width_count']}/28, unkilled_reg={py_sum['unkilled_by_regression_ids']}",
            flush=True,
        )

        print(f"Evaluating Node.js checker (28 mutations + M25a/M25b) on {subset_counts['total']} regression + 105k small-width...", flush=True)
        js_rows, js_sum = evaluate_mutant_suite(
            js_head_src,
            ".mjs",
            node_exe,
            False,
            JS_MUTATIONS,
            reg_full_cases,
            sw_cases,
            sw_jsonl,
            sw_raw_lines,
            args.workers,
            tmp_dir,
            "head_js",
        )
        js_split_rows, js_split_sum = evaluate_mutant_suite(
            js_head_src,
            ".mjs",
            node_exe,
            False,
            JS_M25_SPLIT,
            reg_full_cases,
            sw_cases,
            sw_jsonl,
            sw_raw_lines,
            min(args.workers, 2),
            tmp_dir,
            "head_js_m25split",
        )
        js_m27_split_rows, js_m27_split_sum = evaluate_mutant_suite(
            js_head_src,
            ".mjs",
            node_exe,
            False,
            JS_M27_SPLIT,
            reg_full_cases,
            sw_cases,
            sw_jsonl,
            sw_raw_lines,
            min(args.workers, 2),
            tmp_dir,
            "head_js_m27split",
        )
        print(
            f"  [HEAD .mjs] reg={js_sum['killed_by_regression_count']}/28 "
            f"(neq={js_sum['killed_by_regression_nonequal_count']}, eq_only={js_sum['killed_by_regression_equal_only_count']}), "
            f"sw105k={js_sum['killed_by_small_width_count']}/28, unkilled_reg={js_sum['unkilled_by_regression_ids']}, "
            f"M25_split_reg={js_split_sum['killed_by_regression_ids']}, "
            f"M27_split_reg={js_m27_split_sum['killed_by_regression_ids']}",
            flush=True,
        )

    py_reg_set: Set[str] = set(py_sum["killed_by_regression_ids"])
    js_reg_set: Set[str] = set(js_sum["killed_by_regression_ids"])
    missing_prev16_py = sorted(EXPECTED_PREV16_KILLED - py_reg_set)
    missing_prev16_js = sorted(EXPECTED_PREV16_KILLED - js_reg_set)
    missing_c2_py = sorted(EXPECTED_C2_SEVEN - py_reg_set)
    missing_c2_js = sorted(EXPECTED_C2_SEVEN - js_reg_set)
    expected_unkilled = sorted(EQUIVALENT_MUTATION_IDS)

    py_eq_only_set: Set[str] = set(py_sum["killed_by_regression_equal_only_ids"])
    js_eq_only_set: Set[str] = set(js_sum["killed_by_regression_equal_only_ids"])
    if not EQUAL_ONLY_WITH_WRITTEN_PROOF_PY.issubset(py_eq_only_set):
        raise RuntimeError(
            "Python written-proof equal-only set is not a subset of killed_by_regression_equal_only_ids: "
            f"{sorted(EQUAL_ONLY_WITH_WRITTEN_PROOF_PY - py_eq_only_set)}"
        )
    if not EQUAL_ONLY_WITH_WRITTEN_PROOF_MJS.issubset(js_eq_only_set):
        raise RuntimeError(
            "Node.js written-proof equal-only set is not a subset of killed_by_regression_equal_only_ids: "
            f"{sorted(EQUAL_ONLY_WITH_WRITTEN_PROOF_MJS - js_eq_only_set)}"
        )
    py_eq_proved_ids = sorted(py_eq_only_set & EQUAL_ONLY_WITH_WRITTEN_PROOF_PY)
    py_eq_unclaimed_ids = sorted(py_eq_only_set - EQUAL_ONLY_WITH_WRITTEN_PROOF_PY)
    js_eq_proved_ids = sorted(js_eq_only_set & EQUAL_ONLY_WITH_WRITTEN_PROOF_MJS)
    js_eq_unclaimed_ids = sorted(js_eq_only_set - EQUAL_ONLY_WITH_WRITTEN_PROOF_MJS)

    py_sum["killed_by_regression_equal_only_proved_count"] = len(py_eq_proved_ids)
    py_sum["killed_by_regression_equal_only_proved_ids"] = py_eq_proved_ids
    py_sum["killed_by_regression_equal_only_unclaimed_count"] = len(py_eq_unclaimed_ids)
    py_sum["killed_by_regression_equal_only_unclaimed_ids"] = py_eq_unclaimed_ids

    js_sum["killed_by_regression_equal_only_proved_count"] = len(js_eq_proved_ids)
    js_sum["killed_by_regression_equal_only_proved_ids"] = js_eq_proved_ids
    js_sum["killed_by_regression_equal_only_unclaimed_count"] = len(js_eq_unclaimed_ids)
    js_sum["killed_by_regression_equal_only_unclaimed_ids"] = js_eq_unclaimed_ids

    checks_passed = (
        len(missing_prev16_py) == 0
        and len(missing_prev16_js) == 0
        and len(missing_c2_py) == 0
        and len(missing_c2_js) == 0
        and py_sum["killed_by_regression_count"] == 25
        and js_sum["killed_by_regression_count"] == 25
        and py_sum["killed_by_regression_nonequal_count"] == 13
        and js_sum["killed_by_regression_nonequal_count"] == 13
        and py_sum["killed_by_regression_equal_only_count"] == 12
        and js_sum["killed_by_regression_equal_only_count"] == 12
        and py_eq_proved_ids == sorted(EQUAL_ONLY_WITH_WRITTEN_PROOF_PY)
        and js_eq_proved_ids == sorted(EQUAL_ONLY_WITH_WRITTEN_PROOF_MJS)
        and len(py_eq_proved_ids) == 3
        and len(js_eq_proved_ids) == 3
        and py_eq_unclaimed_ids == EXPECTED_EQUAL_ONLY_UNCLAIMED
        and js_eq_unclaimed_ids == EXPECTED_EQUAL_ONLY_UNCLAIMED
        and len(py_eq_unclaimed_ids) == 9
        and len(js_eq_unclaimed_ids) == 9
        and py_sum["unkilled_by_regression_ids"] == expected_unkilled
        and js_sum["unkilled_by_regression_ids"] == expected_unkilled
        and js_split_sum["killed_by_regression_count"] == 2
        and js_m27_split_sum["killed_by_regression_count"] == 2
    )
    if not checks_passed:
        raise RuntimeError(
            "Mutation analysis acceptance check failed: "
            f"missing_prev16=({missing_prev16_py}, {missing_prev16_js}), "
            f"missing_c2=({missing_c2_py}, {missing_c2_js}), "
            f"neq_counts=({py_sum['killed_by_regression_nonequal_count']}, {js_sum['killed_by_regression_nonequal_count']}), "
            f"eq_counts=({py_sum['killed_by_regression_equal_only_count']}, {js_sum['killed_by_regression_equal_only_count']}), "
            f"eq_proved=({py_eq_proved_ids}, {js_eq_proved_ids}), "
            f"eq_unclaimed=({py_eq_unclaimed_ids}, {js_eq_unclaimed_ids}), "
            f"unkilled=({py_sum['unkilled_by_regression_ids']}, {js_sum['unkilled_by_regression_ids']}), "
            f"m25_split={js_split_sum['killed_by_regression_ids']}, "
            f"m27_split={js_m27_split_sum['killed_by_regression_ids']}"
        )

    py_neq_set = set(py_sum["killed_by_regression_nonequal_ids"])
    js_neq_set = set(js_sum["killed_by_regression_nonequal_ids"])
    py_vs_js_diffs = {
        "killed_set_identical": py_reg_set == js_reg_set,
        "unkilled_set_identical": py_sum["unkilled_by_regression_ids"] == js_sum["unkilled_by_regression_ids"],
        "nonequal_only_in_python": sorted(py_neq_set - js_neq_set),
        "nonequal_only_in_nodejs": sorted(js_neq_set - py_neq_set),
        "explanations": {
            mid: STRUCTURAL_NOTES[mid]
            for mid in sorted((py_neq_set ^ js_neq_set))
            if mid in STRUCTURAL_NOTES
        },
    }

    out_doc: Dict[str, Any] = {
        "provenance": {
            "git_head": head,
            "git_dirty": dirty,
            "seed": args.seed,
            "small_width_total_cases": args.small_width_cases,
            "generation_elapsed_s": gen_s,
            "total_elapsed_s": round(time.perf_counter() - t0, 2),
            "generated_at_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(timespec="seconds"),
            "spec_sha256": _sha256_file(SPEC_DOC),
            "py_tcb_sha256": _sha256_file(PY_TCB),
            "mjs_tcb_sha256": _sha256_file(MJS_TCB),
            "script_sha256": _sha256_file(Path(__file__).resolve()),
        },
        "regression_suite_counts": subset_counts,
        "python_target_adaptations_post_r3": ["M04", "M21"],
        "provably_verdict_equivalent_ids": expected_unkilled,
        "structural_notes": STRUCTURAL_NOTES,
        "python_vs_nodejs_category_differences": py_vs_js_diffs,
        "python_checker": {
            "summary": py_sum,
            "per_mutation": py_rows,
        },
        "nodejs_checker": {
            "summary": js_sum,
            "per_mutation": js_rows,
            "m25_split_submutations": {
                "summary": js_split_sum,
                "per_mutation": js_split_rows,
            },
            "m27_split_submutations": {
                "summary": js_m27_split_sum,
                "per_mutation": js_m27_split_rows,
            },
        },
        "acceptance_checks": {
            "prev_16_preserved_py": len(missing_prev16_py) == 0,
            "prev_16_preserved_mjs": len(missing_prev16_js) == 0,
            "c2_seven_killed_py": len(missing_c2_py) == 0,
            "c2_seven_killed_mjs": len(missing_c2_js) == 0,
            "regression_killed_25_py": py_sum["killed_by_regression_count"] == 25,
            "regression_killed_25_mjs": js_sum["killed_by_regression_count"] == 25,
            "regression_killed_nonequal_13_py": py_sum["killed_by_regression_nonequal_count"] == 13,
            "regression_killed_nonequal_13_mjs": js_sum["killed_by_regression_nonequal_count"] == 13,
            "regression_killed_equal_only_12_py": py_sum["killed_by_regression_equal_only_count"] == 12,
            "regression_killed_equal_only_12_mjs": js_sum["killed_by_regression_equal_only_count"] == 12,
            "equal_only_proved_3_py": py_eq_proved_ids == sorted(EQUAL_ONLY_WITH_WRITTEN_PROOF_PY),
            "equal_only_proved_3_mjs": js_eq_proved_ids == sorted(EQUAL_ONLY_WITH_WRITTEN_PROOF_MJS),
            "equal_only_unclaimed_9_py": py_eq_unclaimed_ids == EXPECTED_EQUAL_ONLY_UNCLAIMED,
            "equal_only_unclaimed_9_mjs": js_eq_unclaimed_ids == EXPECTED_EQUAL_ONLY_UNCLAIMED,
            "unkilled_strictly_M04_M07_M09_py": py_sum["unkilled_by_regression_ids"] == expected_unkilled,
            "unkilled_strictly_M04_M07_M09_mjs": js_sum["unkilled_by_regression_ids"] == expected_unkilled,
            "mjs_m25_both_split_branches_killed": js_split_sum["killed_by_regression_count"] == 2,
            "mjs_m27_both_split_branches_killed": js_m27_split_sum["killed_by_regression_count"] == 2,
            "all_passed": checks_passed,
        },
    }
    if baseline_doc is not None:
        out_doc["pre_addition_python_baseline"] = baseline_doc

    out_p = Path(args.out_json)
    out_p.parent.mkdir(parents=True, exist_ok=True)
    out_p.write_text(json.dumps(out_doc, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
