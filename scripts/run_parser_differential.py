#!/usr/bin/env python3
"""Three-way randomized expression-parser differential test (`>= 1,000,000` strings)
comparing:
  1. Reference prover parser (`src.parser.parse_expr`),
  2. Standalone Python certificate-checker parser (`tools.verify_cert_standalone.parse_standalone`),
  3. Standalone Node.js certificate-checker parser (`tools/verify_cert_standalone.mjs:parseStandalone`).

Covers multi-width bitwidths (`1 <= w <= 4096`), composite constant shift and
exponent subexpressions, ASCII and non-ASCII Unicode whitespace, leading/embedded
UTF-8 BOM characters, `>4096`-digit integer literals and `>= 2^16384` constant
overflows, deep iterative parenthesis nesting, and malformed/illegal tokens.
"""

from __future__ import annotations

import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import datetime
import hashlib
import json
import multiprocessing as mp
import os
from pathlib import Path
import random
import shutil
import subprocess
import sys
import tempfile
import time
from typing import Any, Dict, List, Optional, Sequence, Tuple

os.environ["RAYON_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"

ROOT = Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from src.ir import BINARY_OPS as REF_BINARY_OPS, UNARY_OPS as REF_UNARY_OPS, ExprDAG
from src.parser import ParseError, parse_expr
from tools.verify_cert_standalone import (
    BINARY_OPS as PY_BINARY_OPS,
    UNARY_OPS as PY_UNARY_OPS,
    ParsedGraph,
    StandaloneParseError,
    VerifierLimitError,
    parse_standalone,
)

PY_TCB = ROOT / "tools" / "verify_cert_standalone.py"
MJS_TCB = ROOT / "tools" / "verify_cert_standalone.mjs"
REF_PARSER = ROOT / "src" / "parser.py"
DEFAULT_OUT = ROOT / "results" / "d06" / "d06e_d5_parser_differential.json"

ASCII_WS_SET = frozenset({" ", "\t", "\r", "\n"})
WIDTH_POOL: Tuple[int, ...] = (1, 2, 3, 4, 8, 16, 32, 64, 128, 512, 4096)
VAR_POOL: Tuple[str, ...] = ("x", "y", "z", "w0", "_v1", "a_2", "X9")
NON_ASCII4_PY_WS: Tuple[str, ...] = (
    "\x0b",  # \v
    "\x0c",  # \f
    "\x1c",
    "\x1d",
    "\x1e",
    "\x1f",
    "\x85",
    "\xa0",
    "\u1680",
    "\u2000",
    "\u2001",
    "\u2002",
    "\u2003",
    "\u2008",
    "\u200a",
    "\u2028",
    "\u2029",
    "\u202f",
    "\u205f",
    "\u3000",
)
ILLEGAL_SNIPPETS: Tuple[str, ...] = (
    "rotl64(x, 1)",
    "rotr64(x, 7)",
    "f(x)",
    "x / y",
    "x ! y",
    "!x",
    "x @ y",
    "x $ 1",
    "x ? 1 : 0",
    "x ; y",
    "x , y",
    "()",
    "0x",
    "0X",
    "1.5",
    "0e0",
    "123abc",
    "x y",
    "x +",
    "* x",
    "x **",
    "<< 2",
    "\"x\"",
    "[x]",
    "{x}",
    "\ufeffx + 1",
    "x + \ufeff1",
    "\x00",
)

_NODE_WORKER_MJS = r"""
import readline from "node:readline";
import { pathToFileURL } from "node:url";

const mod = await import(pathToFileURL(process.argv[2]).href);

function dagDigest(g) {
  const n = g.nodes.length;
  const state = new Uint8Array(n);
  const stack = [g.root];
  const idMap = new Int32Array(n).fill(-1);
  const intern = new Map();
  const table = [];

  while (stack.length > 0) {
    const u = stack[stack.length - 1];
    const st = state[u];
    if (st === 0) {
      state[u] = 1;
      const nd = g.nodes[u];
      if (nd.rhs >= 0 && state[nd.rhs] === 0) stack.push(nd.rhs);
      if (nd.lhs >= 0 && state[nd.lhs] === 0) stack.push(nd.lhs);
    } else {
      stack.pop();
      if (st === 1) {
        state[u] = 2;
        const nd = g.nodes[u];
        let entry;
        if (nd.op === "VAR") {
          entry = `V:${nd.name}`;
        } else if (nd.op === "CONST") {
          entry = `C:${nd.val.toString(16)}`;
        } else if (nd.rhs === -1) {
          entry = `U:${nd.op}:${idMap[nd.lhs]}`;
        } else {
          entry = `B:${nd.op}:${idMap[nd.lhs]},${idMap[nd.rhs]}`;
        }
        let cid = intern.get(entry);
        if (cid === undefined) {
          cid = table.length;
          table.push(entry);
          intern.set(entry, cid);
        }
        idMap[u] = cid;
      }
    }
  }
  return `${idMap[g.root]}|${table.join(";")}`;
}

const rl = readline.createInterface({ input: process.stdin, crlfDelay: Infinity });
for await (const line of rl) {
  if (!line) continue;
  const batch = JSON.parse(line);
  const out = new Array(batch.length);
  for (let i = 0; i < batch.length; i++) {
    const [expr, w] = batch[i];
    try {
      const g = mod.parseStandalone(expr, w);
      out[i] = [true, dagDigest(g)];
    } catch (err) {
      out[i] = [false, err instanceof Error ? err.message : String(err)];
    }
  }
  process.stdout.write(JSON.stringify(out) + "\n");
}
"""


def _sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        while True:
            blk = f.read(1 << 20)
            if not blk:
                break
            h.update(blk)
    return h.hexdigest()


def ref_dag_digest(dag: ExprDAG) -> str:
    """Deterministic structural serialization of `ExprDAG` reachable from `dag.root`."""
    n = len(dag.nodes)
    state = [0] * n
    stack = [dag.root]
    id_map = [-1] * n
    intern: Dict[str, int] = {}
    table: List[str] = []

    while stack:
        u = stack[-1]
        st = state[u]
        if st == 0:
            state[u] = 1
            nd = dag.nodes[u]
            if nd.op in REF_BINARY_OPS:
                if state[nd.rhs] == 0:
                    stack.append(nd.rhs)
                if state[nd.lhs] == 0:
                    stack.append(nd.lhs)
            elif nd.op in REF_UNARY_OPS:
                if state[nd.lhs] == 0:
                    stack.append(nd.lhs)
        else:
            stack.pop()
            if st == 1:
                state[u] = 2
                nd = dag.nodes[u]
                if nd.op == "VAR":
                    entry = f"V:{dag.var_names[nd.lhs]}"
                elif nd.op == "CONST":
                    entry = f"C:{nd.val:x}"
                elif nd.op in REF_UNARY_OPS:
                    entry = f"U:{nd.op}:{id_map[nd.lhs]}"
                else:
                    entry = f"B:{nd.op}:{id_map[nd.lhs]},{id_map[nd.rhs]}"
                cid = intern.get(entry)
                if cid is None:
                    cid = len(table)
                    table.append(entry)
                    intern[entry] = cid
                id_map[u] = cid

    return f"{id_map[dag.root]}|{';'.join(table)}"


def py_standalone_dag_digest(g: ParsedGraph) -> str:
    """Deterministic structural serialization of `ParsedGraph` reachable from `g.root`."""
    n = len(g.nodes)
    state = [0] * n
    stack = [g.root]
    id_map = [-1] * n
    intern: Dict[str, int] = {}
    table: List[str] = []

    while stack:
        u = stack[-1]
        st = state[u]
        if st == 0:
            state[u] = 1
            nd = g.nodes[u]
            if nd.op in PY_BINARY_OPS:
                if state[nd.rhs] == 0:
                    stack.append(nd.rhs)
                if state[nd.lhs] == 0:
                    stack.append(nd.lhs)
            elif nd.op in PY_UNARY_OPS:
                if state[nd.lhs] == 0:
                    stack.append(nd.lhs)
        else:
            stack.pop()
            if st == 1:
                state[u] = 2
                nd = g.nodes[u]
                if nd.op == "VAR":
                    entry = f"V:{nd.var_name}"
                elif nd.op == "CONST":
                    entry = f"C:{nd.val:x}"
                elif nd.op in PY_UNARY_OPS:
                    entry = f"U:{nd.op}:{id_map[nd.lhs]}"
                else:
                    entry = f"B:{nd.op}:{id_map[nd.lhs]},{id_map[nd.rhs]}"
                cid = intern.get(entry)
                if cid is None:
                    cid = len(table)
                    table.append(entry)
                    intern[entry] = cid
                id_map[u] = cid

    return f"{id_map[g.root]}|{';'.join(table)}"


def _rand_ascii_ws(rng: random.Random) -> str:
    r = rng.random()
    if r < 0.65:
        return " "
    if r < 0.82:
        return ""
    return rng.choice(("  ", "\t", "\n", "\r\n", " \t "))


def _fmt_int_lit(v: int, rng: random.Random) -> str:
    if v < 0:
        return f"(-{_fmt_int_lit(-v, rng)})"
    if rng.random() < 0.35:
        prefix = "0x" if rng.random() < 0.7 else "0X"
        body = format(v, "x")
        if rng.random() < 0.3:
            body = body.upper()
        if rng.random() < 0.15:
            body = ("0" * rng.randint(1, 5)) + body
        return prefix + body
    s = str(v)
    if rng.random() < 0.12:
        s = ("0" * rng.randint(1, 4)) + s
    return s


def _gen_const_shift_subexpr(w: int, rng: random.Random, mode: str) -> str:
    """Generate constant or non-constant shift RHS covering valid and invalid shift values."""
    if mode == "nonconst":
        v = rng.choice(VAR_POOL)
        return v if rng.random() < 0.6 else f"({v} + 1)"

    cap_in_range = (1 << min(w, 20)) - 1
    if mode == "in_range":
        if rng.random() < 0.65:
            target = rng.randint(0, min(w - 1, cap_in_range))
        elif w <= 20:
            target = rng.randint(0, (1 << w) - 1)
        else:
            target = rng.choice((w, w + 1, (1 << min(w, 30)) - 1))
    elif mode == "negative":
        target = -rng.randint(1, 65)
    else:
        # Out-of-range >= 2^w: for w <= 64 construct exact 2^w + delta via literal or shift
        if w <= 64:
            delta = rng.randint(0, 7)
            if rng.random() < 0.5:
                return _fmt_int_lit((1 << w) + delta, rng)
            return f"((1 << {w - 1}) + (1 << {w - 1}) + {delta})"
        # For w > 64 (e.g. 128, 512, 4096), use negative or nested shift / power > 2^w if small
        return f"(-{rng.randint(1, 17)})"

    style = rng.randint(0, 5)
    if style == 0 or target < 0:
        return _fmt_int_lit(target, rng)
    if style == 1:
        a = rng.randint(0, target)
        return f"({_fmt_int_lit(a, rng)} + {_fmt_int_lit(target - a, rng)})"
    if style == 2:
        d = rng.randint(1, 31)
        return f"({_fmt_int_lit(target + d, rng)} - {_fmt_int_lit(d, rng)})"
    if style == 3:
        mask = (1 << max(4, target.bit_length() + 1)) - 1
        return f"({_fmt_int_lit(target | (1 << 12), rng)} & {_fmt_int_lit(target & mask, rng)})"
    if style == 4 and target > 0 and (target & (target - 1)) == 0 and target.bit_length() - 1 <= w - 1:
        sh = target.bit_length() - 1
        return f"(1 << {_fmt_int_lit(sh, rng)})"
    return f"(~(~{_fmt_int_lit(target, rng)}))"


def _gen_pow_rhs(rng: random.Random, valid: bool) -> str:
    if not valid:
        choice = rng.randint(0, 3)
        if choice == 0:
            return f"(-{rng.randint(1, 10)})"
        if choice == 1:
            return str(rng.randint(1025, 4096))
        if choice == 2:
            return rng.choice(VAR_POOL)
        return "(1 << 2)"  # SHL inside ** exponent is forbidden by both _eval_const_node and eval_pow_exp_z

    e = rng.choice((0, 1, 2, 3, 4, 5, 7, 8, 15, 16, 32, 64, 128, 512, 1024)) if rng.random() < 0.45 else rng.randint(0, 32)
    style = rng.randint(0, 5)
    if style == 0:
        return _fmt_int_lit(e, rng)
    if style == 1:
        a = rng.randint(0, e)
        return f"({_fmt_int_lit(a, rng)} + {_fmt_int_lit(e - a, rng)})"
    if style == 2:
        d = rng.randint(1, 25)
        return f"({_fmt_int_lit(e + d, rng)} - {_fmt_int_lit(d, rng)})"
    if style == 3 and e % 2 == 0:
        return f"(2 * {_fmt_int_lit(e // 2, rng)})"
    if style == 4 and e == 8:
        return "(2 ** 3)"
    return f"(-(-{_fmt_int_lit(e, rng)}))"


def _gen_valid_expr(w: int, rng: random.Random, depth: int = 0, max_depth: int = 4) -> str:
    ws = _rand_ascii_ws(rng)
    if depth >= max_depth or (depth >= 1 and rng.random() < 0.36):
        if rng.random() < 0.62:
            leaf = rng.choice(VAR_POOL)
        else:
            c_pick = rng.random()
            if c_pick < 0.7:
                leaf = _fmt_int_lit(rng.randint(0, (1 << min(w, 64)) - 1), rng)
            elif c_pick < 0.9:
                leaf = _fmt_int_lit(rng.getrandbits(rng.randint(65, 256)), rng)
            else:
                leaf = _fmt_int_lit(0, rng)
        while rng.random() < 0.25:
            uop = rng.choice(("+", "-", "~"))
            leaf = f"{uop}{_rand_ascii_ws(rng)}{leaf}" if rng.random() < 0.5 else f"({uop}{leaf})"
        return leaf

    pick = rng.random()
    if pick < 0.54:
        op = rng.choice(("+", "-", "*", "&", "|", "^", ">>", "//", "%"))
        lhs = _gen_valid_expr(w, rng, depth + 1, max_depth)
        rhs = _gen_valid_expr(w, rng, depth + 1, max_depth)
        s = f"{lhs}{ws}{op}{ws}{rhs}"
        return f"({s})" if rng.random() < 0.65 else s
    if pick < 0.74:
        lhs = _gen_valid_expr(w, rng, depth + 1, max_depth)
        rhs = _gen_const_shift_subexpr(w, rng, "in_range")
        s = f"{lhs}{ws}<<{ws}{rhs}"
        return f"({s})" if rng.random() < 0.75 else s
    if pick < 0.90:
        lhs = _gen_valid_expr(w, rng, depth + 1, max_depth)
        rhs = _gen_pow_rhs(rng, valid=True)
        s = f"({lhs}){ws}**{ws}{rhs}" if rng.random() < 0.7 else f"{lhs}{ws}**{ws}{rhs}"
        return f"({s})" if rng.random() < 0.5 else s

    uop = rng.choice(("+", "-", "~"))
    inner = _gen_valid_expr(w, rng, depth + 1, max_depth)
    return f"({uop}{ws}({inner}))" if rng.random() < 0.5 else f"{uop}({inner})"


def generate_test_case(rng: random.Random) -> Tuple[str, int, str]:
    """Generate `(expr_str, width, family_tag)` across 7 targeted families."""
    w = rng.choice(WIDTH_POOL)
    u = rng.random()

    # Family 1 (~46%): valid grammar expressions (all precedence levels, composite shifts/exponents, unary chains)
    if u < 0.46:
        md = rng.choice((2, 3, 4, 5))
        return _gen_valid_expr(w, rng, 0, md), w, "valid_grammar"

    # Family 2 (~14%): shift boundary & out-of-range / non-constant / pow-zero-masked shifts
    if u < 0.60:
        sub = rng.random()
        base = _gen_valid_expr(w, rng, 0, 2)
        if sub < 0.30:
            sh = _gen_const_shift_subexpr(w, rng, "out_of_range")
            expr = f"(({base}) << {sh}) ** 0" if rng.random() < 0.35 else f"({base}) << {sh}"
        elif sub < 0.55:
            sh = _gen_const_shift_subexpr(w, rng, "negative")
            expr = f"({base}) << {sh}"
        elif sub < 0.80:
            sh = _gen_const_shift_subexpr(w, rng, "nonconst")
            expr = f"({base}) << {sh}"
        else:
            sh = _gen_const_shift_subexpr(w, rng, "in_range")
            expr = f"({base}) << {sh}"
        return expr, w, "shift_boundary"

    # Family 3 (~10%): exponent boundary (valid composite, >1024, negative, variable, SHL-in-exp)
    if u < 0.70:
        base = _gen_valid_expr(w, rng, 0, 2)
        rhs = _gen_pow_rhs(rng, valid=(rng.random() < 0.35))
        return f"({base}) ** {rhs}", w, "exponent_boundary"

    # Family 4 (~10%): whitespace & BOM variations (ASCII-4 vs Python Unicode \s vs UTF-8 BOM)
    if u < 0.80:
        base = _gen_valid_expr(w, rng, 0, 2)
        sub = rng.random()
        if sub < 0.55:
            bad_ws = rng.choice(NON_ASCII4_PY_WS)
            pos_choice = rng.randint(0, 2)
            if pos_choice == 0:
                expr = bad_ws + base
            elif pos_choice == 1:
                expr = base + bad_ws
            else:
                expr = f"({base}){bad_ws}+{bad_ws}1"
        elif sub < 0.75:
            a_ws = "".join(rng.choice((" ", "\t", "\r", "\n")) for _ in range(rng.randint(1, 8)))
            expr = f"{a_ws}{base}{a_ws}"
        elif sub < 0.90:
            expr = "\ufeff" + base if rng.random() < 0.5 else f"{base} + \ufeff1"
        else:
            expr = "".join(rng.choice((" ", "\t", "\r", "\n", *NON_ASCII4_PY_WS)) for _ in range(rng.randint(0, 5)))
        return expr, w, "whitespace_and_bom"

    # Family 5 (~6%): literal digit limits (4095..5000 dec/hex digits) & >= 2^16384 constant overflows
    if u < 0.86:
        sub = rng.random()
        if sub < 0.30:
            n_dig = rng.choice((4095, 4096, 4097, 4100, 4250, 4500))
            lit = "1" + ("0" * (n_dig - 1))
            expr = f"x + {lit}"
        elif sub < 0.65:
            n_hex = rng.choice((4095, 4096, 4097, 4120, 4600))
            lit = "0x1" + ("f" * (n_hex - 1))
            expr = f"x ^ {lit}"
        elif sub < 0.85:
            # Overflow 2^16384 inside constant shift or constant power evaluation
            big_hex = "0x1" + ("0" * 4095)  # 4096 hex digits = 2^16380 (<= 4096 digits, < 2^16384)
            expr = f"x << (({big_hex} * 16) * 0)" if rng.random() < 0.5 else f"x ** (({big_hex} * 16) * 0)"
        else:
            big_hex = "0x1" + ("0" * 4095)
            expr = f"x + {big_hex}"
        return expr, w, "literal_and_const_limits"

    # Family 6 (~6%): deep parenthesis nesting (balanced 15..120 vs unbalanced off-by-1)
    if u < 0.92:
        d = rng.randint(15, 120)
        core = _gen_valid_expr(w, rng, 0, 2)
        sub = rng.random()
        if sub < 0.60:
            expr = ("(" * d) + core + (")" * d)
        elif sub < 0.80:
            expr = ("(" * (d + 1)) + core + (")" * d)
        else:
            expr = ("(" * d) + core + (")" * (d + 1))
        return expr, w, "deep_parentheses"

    # Family 7 (~8%): illegal tokens, syntax mutations, and random ASCII noise
    sub = rng.random()
    if sub < 0.55:
        expr = rng.choice(ILLEGAL_SNIPPETS)
    elif sub < 0.85:
        base = _gen_valid_expr(w, rng, 0, 2)
        if len(base) >= 2:
            cut = rng.randrange(len(base))
            bad_tok = rng.choice(("/", "!", "@", "?", ",", ";", "** **", "+ *"))
            expr = base[:cut] + bad_tok + base[cut:]
        else:
            expr = base + " +"
    else:
        alphabet = "xyz0123456789+-*&|^~()<>%/!@# \t\n"
        expr = "".join(rng.choice(alphabet) for _ in range(rng.randint(0, 24)))
    return expr, w, "illegal_and_mutated"


def _classify_ref_accept_standalone_reject(expr: str, py_err: str) -> str:
    if "[SHIFT_RANGE]" in py_err:
        return "shift"
    if "[INT_DIGITS]" in py_err or "[CONST_OVERFLOW]" in py_err:
        return "limit"
    if any((ch not in ASCII_WS_SET) and ch.isspace() for ch in expr):
        return "whitespace"
    return "other"


def _run_worker_chunk(params: Tuple[int, int, int, str]) -> Dict[str, Any]:
    chunk_id, chunk_seed, count, mjs_path_s = params
    rng = random.Random(chunk_seed)

    with tempfile.TemporaryDirectory(prefix="parser_diff_node_") as td:
        worker_mjs = Path(td) / "node_parser_worker.mjs"
        worker_mjs.write_text(_NODE_WORKER_MJS, encoding="utf-8")
        node_proc = subprocess.Popen(
            ["node", str(worker_mjs), mjs_path_s],
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            encoding="utf-8",
            bufsize=1,
        )
        assert node_proc.stdin is not None and node_proc.stdout is not None
        return _drive_worker_batches(chunk_id, rng, count, node_proc)


def _drive_worker_batches(
    chunk_id: int,
    rng: random.Random,
    count: int,
    node_proc: subprocess.Popen[str],
) -> Dict[str, Any]:
    assert node_proc.stdin is not None and node_proc.stdout is not None

    counts: Counter[str] = Counter()
    reason_counts: Counter[str] = Counter()
    family_counts: Counter[str] = Counter()
    width_counts: Counter[str] = Counter()
    anomaly_samples: List[Dict[str, Any]] = []
    reason_samples: Dict[str, List[Dict[str, Any]]] = {"shift": [], "whitespace": [], "limit": []}

    batch_size = 2500
    generated = 0
    try:
        while generated < count:
            cur_n = min(batch_size, count - generated)
            batch_items: List[Tuple[str, int, str]] = []
            node_payload: List[Tuple[str, int]] = []
            for _ in range(cur_n):
                expr, w, fam = generate_test_case(rng)
                batch_items.append((expr, w, fam))
                node_payload.append((expr, w))
                family_counts[fam] += 1
                width_counts[str(w)] += 1

            node_proc.stdin.write(json.dumps(node_payload, separators=(",", ":")) + "\n")
            node_proc.stdin.flush()
            resp_line = node_proc.stdout.readline()
            if not resp_line:
                err_out = node_proc.stderr.read() if node_proc.stderr else ""
                raise RuntimeError(f"Node worker exited unexpectedly in chunk {chunk_id}: {err_out[:400]}")
            mjs_results: List[Tuple[bool, str]] = json.loads(resp_line)
            if len(mjs_results) != cur_n:
                raise RuntimeError(f"Node worker count mismatch: {len(mjs_results)} != {cur_n}")

            for idx, (expr, w, fam) in enumerate(batch_items):
                mjs_ok, mjs_val = mjs_results[idx]

                try:
                    ref_dag = parse_expr(expr)
                    ref_ok = True
                    ref_val = ref_dag_digest(ref_dag)
                except (ParseError, ValueError) as exc:
                    ref_ok = False
                    ref_val = str(exc)

                try:
                    py_g = parse_standalone(expr, w)
                    py_ok = True
                    py_val = py_standalone_dag_digest(py_g)
                except (StandaloneParseError, VerifierLimitError) as exc:
                    py_ok = False
                    py_val = str(exc)

                if py_ok != mjs_ok:
                    counts["standalone_py_vs_mjs_disagreement"] += 1
                    if len(anomaly_samples) < 10:
                        anomaly_samples.append(
                            {
                                "kind": "standalone_py_vs_mjs_disagreement",
                                "chunk": chunk_id,
                                "width": w,
                                "family": fam,
                                "expr_preview": expr[:200],
                                "py_ok": py_ok,
                                "py": py_val[:200],
                                "mjs_ok": mjs_ok,
                                "mjs": mjs_val[:200],
                            }
                        )
                    continue

                if py_ok and not ref_ok:
                    counts["standalone_accept_ref_reject"] += 1
                    if len(anomaly_samples) < 10:
                        anomaly_samples.append(
                            {
                                "kind": "standalone_accept_ref_reject",
                                "chunk": chunk_id,
                                "width": w,
                                "family": fam,
                                "expr_preview": expr[:200],
                                "ref_err": ref_val[:200],
                            }
                        )
                    continue

                if ref_ok and py_ok and mjs_ok:
                    if ref_val == py_val == mjs_val:
                        counts["all_three_accept_same_ast"] += 1
                    else:
                        counts["ast_mismatch"] += 1
                        if len(anomaly_samples) < 10:
                            anomaly_samples.append(
                                {
                                    "kind": "ast_mismatch",
                                    "chunk": chunk_id,
                                    "width": w,
                                    "family": fam,
                                    "expr_preview": expr[:200],
                                    "ref_digest": ref_val[:200],
                                    "py_digest": py_val[:200],
                                    "mjs_digest": mjs_val[:200],
                                }
                            )
                elif (not ref_ok) and (not py_ok) and (not mjs_ok):
                    counts["all_three_reject"] += 1
                else:
                    # ref_ok is True, py_ok is False, mjs_ok is False
                    counts["ref_accept_standalone_reject_total"] += 1
                    reason = _classify_ref_accept_standalone_reject(expr, py_val)
                    reason_counts[reason] += 1
                    if reason == "other":
                        if len(anomaly_samples) < 10:
                            anomaly_samples.append(
                                {
                                    "kind": "ref_accept_standalone_reject_other",
                                    "chunk": chunk_id,
                                    "width": w,
                                    "family": fam,
                                    "expr_preview": expr[:200],
                                    "py_err": py_val[:200],
                                    "mjs_err": mjs_val[:200],
                                }
                            )
                    elif len(reason_samples[reason]) < 3:
                        reason_samples[reason].append(
                            {
                                "width": w,
                                "family": fam,
                                "expr_preview": expr[:120],
                                "py_err": py_val[:120],
                                "mjs_err": mjs_val[:120],
                            }
                        )

            generated += cur_n
    finally:
        try:
            node_proc.stdin.close()
        except Exception:
            pass
        try:
            node_proc.wait(timeout=5.0)
        except Exception:
            node_proc.kill()
            node_proc.wait()

    return {
        "total": generated,
        "counts": dict(counts),
        "reason_counts": dict(reason_counts),
        "family_counts": dict(family_counts),
        "width_counts": dict(width_counts),
        "anomaly_samples": anomaly_samples,
        "reason_samples": reason_samples,
    }


def main() -> int:
    ap = argparse.ArgumentParser(description="Run >=1,000,000-string three-way expression parser differential test.")
    ap.add_argument("--seed", type=int, default=20261208)
    ap.add_argument("--total-strings", type=int, default=1000000)
    ap.add_argument("--workers", type=int, default=8)
    ap.add_argument("--require-clean-git", action="store_true")
    ap.add_argument("--out-json", type=str, default=str(DEFAULT_OUT))
    args = ap.parse_args()

    if shutil.which("node") is None:
        raise RuntimeError("Node.js binary ('node') not found in PATH")

    head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    dirty = bool(subprocess.check_output(["git", "status", "--porcelain"], cwd=ROOT, text=True).strip())
    if args.require_clean_git and dirty:
        raise RuntimeError("Working tree is dirty; commit before running with --require-clean-git")

    t0 = time.perf_counter()
    n_chunks = max(1, args.workers * 2)
    base_cnt = args.total_strings // n_chunks
    rem = args.total_strings % n_chunks
    chunk_params: List[Tuple[int, int, int, str]] = [
        (cid, args.seed + cid * 1_000_003, base_cnt + (1 if cid < rem else 0), str(MJS_TCB))
        for cid in range(n_chunks)
    ]

    print(
        f"Running three-way parser differential across {args.total_strings:,} strings "
        f"(seed={args.seed}, workers={args.workers})...",
        flush=True,
    )
    ctx = mp.get_context("spawn")
    with ProcessPoolExecutor(max_workers=args.workers, mp_context=ctx) as ex:
        parts = list(ex.map(_run_worker_chunk, chunk_params))

    total = 0
    tot_counts: Counter[str] = Counter()
    tot_reasons: Counter[str] = Counter()
    tot_families: Counter[str] = Counter()
    tot_widths: Counter[str] = Counter()
    anomalies: List[Dict[str, Any]] = []
    reason_samples: Dict[str, List[Dict[str, Any]]] = {"shift": [], "whitespace": [], "limit": []}

    for pr in parts:
        total += int(pr["total"])
        tot_counts.update(pr["counts"])
        tot_reasons.update(pr["reason_counts"])
        tot_families.update(pr["family_counts"])
        tot_widths.update(pr["width_counts"])
        for a in pr["anomaly_samples"]:
            if len(anomalies) < 20:
                anomalies.append(a)
        for rk in ("shift", "whitespace", "limit"):
            for s in pr["reason_samples"].get(rk, []):
                if len(reason_samples[rk]) < 5:
                    reason_samples[rk].append(s)

    categories = {
        "all_three_accept_same_ast": int(tot_counts.get("all_three_accept_same_ast", 0)),
        "all_three_reject": int(tot_counts.get("all_three_reject", 0)),
        "ref_accept_standalone_reject": {
            "total": int(tot_counts.get("ref_accept_standalone_reject_total", 0)),
            "by_reason": {
                "shift": int(tot_reasons.get("shift", 0)),
                "whitespace": int(tot_reasons.get("whitespace", 0)),
                "limit": int(tot_reasons.get("limit", 0)),
                "other": int(tot_reasons.get("other", 0)),
            },
        },
        "standalone_py_vs_mjs_disagreement": int(tot_counts.get("standalone_py_vs_mjs_disagreement", 0)),
        "standalone_accept_ref_reject": int(tot_counts.get("standalone_accept_ref_reject", 0)),
        "ast_mismatch": int(tot_counts.get("ast_mismatch", 0)),
    }

    sum_partition = (
        categories["all_three_accept_same_ast"]
        + categories["all_three_reject"]
        + categories["ref_accept_standalone_reject"]["total"]
        + categories["standalone_py_vs_mjs_disagreement"]
        + categories["standalone_accept_ref_reject"]
        + categories["ast_mismatch"]
    )
    sum_reasons = sum(categories["ref_accept_standalone_reject"]["by_reason"].values())

    elapsed_s = round(time.perf_counter() - t0, 2)
    print(
        f"Completed {total:,} strings in {elapsed_s}s: "
        f"accept_same_ast={categories['all_three_accept_same_ast']:,}, "
        f"all_reject={categories['all_three_reject']:,}, "
        f"ref_only={categories['ref_accept_standalone_reject']['total']:,} "
        f"(shift={categories['ref_accept_standalone_reject']['by_reason']['shift']:,}, "
        f"ws={categories['ref_accept_standalone_reject']['by_reason']['whitespace']:,}, "
        f"limit={categories['ref_accept_standalone_reject']['by_reason']['limit']:,}, "
        f"other={categories['ref_accept_standalone_reject']['by_reason']['other']}), "
        f"py_vs_mjs_diff={categories['standalone_py_vs_mjs_disagreement']}, "
        f"standalone_only={categories['standalone_accept_ref_reject']}, "
        f"ast_mismatch={categories['ast_mismatch']}",
        flush=True,
    )

    all_pass = (
        total >= 1_000_000
        and total == args.total_strings
        and sum_partition == total
        and sum_reasons == categories["ref_accept_standalone_reject"]["total"]
        and categories["ref_accept_standalone_reject"]["by_reason"]["shift"] > 0
        and categories["ref_accept_standalone_reject"]["by_reason"]["whitespace"] > 0
        and categories["ref_accept_standalone_reject"]["by_reason"]["limit"] > 0
        and categories["ref_accept_standalone_reject"]["by_reason"]["other"] == 0
        and categories["standalone_py_vs_mjs_disagreement"] == 0
        and categories["standalone_accept_ref_reject"] == 0
        and categories["ast_mismatch"] == 0
    )

    out_doc: Dict[str, Any] = {
        "provenance": {
            "git_head": head,
            "git_dirty": dirty,
            "seed": args.seed,
            "elapsed_s": elapsed_s,
            "generated_at_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(timespec="seconds"),
            "ref_parser_sha256": _sha256_file(REF_PARSER),
            "py_tcb_sha256": _sha256_file(PY_TCB),
            "mjs_tcb_sha256": _sha256_file(MJS_TCB),
            "script_sha256": _sha256_file(Path(__file__).resolve()),
        },
        "total_strings_tested": total,
        "categories": categories,
        "by_generator_family": dict(sorted(tot_families.items())),
        "by_bitwidth": {k: tot_widths[k] for k in sorted(tot_widths, key=int)},
        "reason_samples": reason_samples,
        "anomaly_samples": anomalies,
        "all_zero_invariants_passed": (
            categories["ref_accept_standalone_reject"]["by_reason"]["other"] == 0
            and categories["standalone_py_vs_mjs_disagreement"] == 0
            and categories["standalone_accept_ref_reject"] == 0
            and categories["ast_mismatch"] == 0
        ),
        "all_checks_passed": all_pass,
    }

    out_p = Path(args.out_json)
    out_p.parent.mkdir(parents=True, exist_ok=True)
    out_p.write_text(json.dumps(out_doc, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")

    if not out_doc["all_zero_invariants_passed"]:
        raise RuntimeError(f"Parser differential zero-invariant failed! Anomalies: {anomalies[:5]}")
    if args.total_strings >= 1_000_000 and not all_pass:
        raise RuntimeError(f"Parser differential check failed: {categories}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
