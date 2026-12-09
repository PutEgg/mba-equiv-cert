#!/usr/bin/env python3
"""Re-verify all 92,864 archived genuine and tampered certificates with the repaired
Python and Node.js standalone checkers, and scan all benchmark corpora and archived
certificates for shift counts, exponent degrees, and resource-limit maximums.
"""

from __future__ import annotations

import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor, ThreadPoolExecutor, as_completed
import datetime
import gzip
import hashlib
import json
import multiprocessing as mp
import os
from pathlib import Path
import re
import subprocess
import sys
import time
from typing import Any, Dict, Iterable, List, Optional, Tuple

os.environ["RAYON_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"

ROOT = Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from scripts.build_splits_and_classify import iter_dataset_rows
from scripts.run_d06_sec4_4_cross_verify import (
    HARDSET_NAMES,
    J2_DIR,
    MANIFEST_REPO,
    MJS_TCB,
    OUT_JSON as PRE_FIX_SEC44_JSON,
    PY_TCB,
    _track2_root,
    build_j2_cert_lookup,
    run_j1_tamper_dual_check,
    verify_one_j2_shard,
)
from scripts.run_j1_eval import _load_dev_rows_with_exprs
from src.joint.dispatcher import prove_joint_pair
from tools.verify_cert_standalone import (
    MAX_CONST_BITS,
    MAX_DAG_NODE_ID,
    MAX_INT_DIGITS,
    MAX_MONOMIAL_EXP,
    MAX_STREAM_VARS,
    MAX_WIDTH,
    POLY_CAP,
    eval_const_graph_z,
    parse_standalone,
)

SPEC_DOC = ROOT / "docs" / "CERTIFICATE_FORMAT.md"
OUT_JSON = ROOT / "results" / "d06" / "d06d_a8_corpus_and_reverify.json"

_HEX_DEC_RE = re.compile(r"0[xX][0-9a-fA-F]+|[0-9]+")
_LONG_DIGITS_RE = re.compile(r"[0-9]{4,}")
_RAW_TOK_RE = re.compile(
    r"[ \t\r\n]*(?:"
    r"(?P<HEX>0[xX][0-9a-fA-F]+)"
    r"|(?P<DEC>[0-9]+)"
    r"|(?P<IDENT>[A-Za-z_][A-Za-z0-9_]*)"
    r"|(?P<OP2>\*\*|<<|>>|//)"
    r"|(?P<OP1>[+\-*&|^~()%])"
    r"|(?P<BAD>.)"
    r")"
)
_RAW_PREC: Dict[str, Tuple[int, bool]] = {
    "|": (10, False),
    "^": (20, False),
    "&": (30, False),
    "<<": (40, False),
    ">>": (40, False),
    "+": (50, False),
    "-": (50, False),
    "*": (60, False),
    "//": (60, False),
    "%": (60, False),
    "**": (80, True),
}


def _sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        while True:
            blk = f.read(1 << 20)
            if not blk:
                break
            h.update(blk)
    return h.hexdigest()


def _count_sloc_py(path: Path) -> Tuple[int, int]:
    lines = path.read_text(encoding="utf-8").splitlines()
    sloc = 0
    in_doc = False
    delim = ""
    for raw in lines:
        s = raw.strip()
        if not s:
            continue
        if in_doc:
            if delim in s:
                in_doc = False
            continue
        if s.startswith("#"):
            continue
        if (s.startswith('"""') or s.startswith("'''")) and len(s) >= 3:
            d = s[:3]
            if s.count(d) == 1:
                in_doc = True
                delim = d
            continue
        sloc += 1
    return len(lines), sloc


def _count_sloc_mjs(path: Path) -> Tuple[int, int]:
    lines = path.read_text(encoding="utf-8").splitlines()
    sloc = 0
    in_block = False
    for raw in lines:
        s = raw.strip()
        if not s:
            continue
        if in_block:
            if "*/" in s:
                in_block = False
            continue
        if s.startswith("//"):
            continue
        if s.startswith("/*"):
            if "*/" not in s[2:]:
                in_block = True
            continue
        sloc += 1
    return len(lines), sloc


def _provenance() -> Dict[str, Any]:
    head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    porcelain = subprocess.check_output(["git", "status", "--porcelain"], cwd=ROOT, text=True).strip()
    j1_commit = subprocess.check_output(["git", "rev-parse", "j1-frozen^{commit}"], cwd=ROOT, text=True).strip()
    diff_src = subprocess.check_output(["git", "diff", j1_commit, "--", "src/"], cwd=ROOT, text=True)
    node_ver = subprocess.check_output(["node", "--version"], cwd=ROOT, text=True).strip()
    py_loc, py_sloc = _count_sloc_py(PY_TCB)
    mjs_loc, mjs_sloc = _count_sloc_mjs(MJS_TCB)
    return {
        "git_head": head,
        "git_dirty": bool(porcelain),
        "j1_frozen_commit": j1_commit,
        "src_diff_vs_j1_frozen_bytes": len(diff_src),
        "python_version": sys.version.split()[0],
        "node_version": node_ver,
        "spec_sha256": _sha256_file(SPEC_DOC),
        "py_tcb_sha256": _sha256_file(PY_TCB),
        "mjs_tcb_sha256": _sha256_file(MJS_TCB),
        "py_tcb_loc": py_loc,
        "py_tcb_sloc": py_sloc,
        "mjs_tcb_loc": mjs_loc,
        "mjs_tcb_sloc": mjs_sloc,
        "script_sha256": _sha256_file(Path(__file__).resolve()),
    }


def _parse_raw_ast(expr: str) -> Optional[Tuple[List[Tuple[Any, ...]], int]]:
    """Parse expression without expanding `**` or hash-consing so every syntactic `<<` and `**` is counted."""
    s = expr.strip(" \t\r\n")
    if not s:
        return None
    nodes: List[Tuple[Any, ...]] = []
    ops: List[Tuple[str, str, int, bool]] = []
    vals: List[int] = []
    expect = True

    def apply_top() -> None:
        kind, op, _, _ = ops.pop()
        if kind == "U":
            a = vals.pop()
            if op == "+":
                vals.append(a)
            elif op == "-":
                if nodes[a][0] == "CONST":
                    nodes.append(("CONST", -nodes[a][1], True))
                    vals.append(len(nodes) - 1)
                else:
                    nodes.append(("NEG", a))
                    vals.append(len(nodes) - 1)
            elif op == "~":
                nodes.append(("NOT", a))
                vals.append(len(nodes) - 1)
        else:
            r = vals.pop()
            l = vals.pop()
            nodes.append((op, l, r))
            vals.append(len(nodes) - 1)

    pos = 0
    n = len(s)
    while pos < n:
        m = _RAW_TOK_RE.match(s, pos)
        if m is None:
            return None
        pos = m.end()
        grp = m.lastgroup
        assert grp is not None
        tok = m.group(grp)
        if grp == "BAD":
            return None
        if expect:
            if grp == "HEX":
                nodes.append(("CONST", int(tok, 16), False))
                vals.append(len(nodes) - 1)
                expect = False
            elif grp == "DEC":
                nodes.append(("CONST", int(tok, 10), False))
                vals.append(len(nodes) - 1)
                expect = False
            elif grp == "IDENT":
                nodes.append(("VAR", tok))
                vals.append(len(nodes) - 1)
                expect = False
            elif tok == "(":
                ops.append(("LP", "(", 0, False))
            elif tok in ("+", "-", "~"):
                ops.append(("U", tok, 70, True))
            else:
                return None
        else:
            if tok == ")":
                while ops and ops[-1][0] != "LP":
                    apply_top()
                if not ops:
                    return None
                ops.pop()
            elif tok in _RAW_PREC:
                pr, ra = _RAW_PREC[tok]
                while ops and ops[-1][0] != "LP":
                    _, _, tpr, _ = ops[-1]
                    if tpr > pr or (tpr == pr and not ra):
                        apply_top()
                    else:
                        break
                ops.append(("B", tok, pr, ra))
                expect = True
            else:
                return None
    if expect:
        return None
    while ops:
        if ops[-1][0] == "LP":
            return None
        apply_top()
    if len(vals) != 1:
        return None
    return nodes, vals[0]


def _eval_raw_const_z(nodes: List[Tuple[Any, ...]], u: int) -> Optional[int]:
    nd = nodes[u]
    op = nd[0]
    if op == "CONST":
        return int(nd[1])
    if op == "VAR":
        return None
    if op in ("NEG", "NOT"):
        v = _eval_raw_const_z(nodes, nd[1])
        return None if v is None else (-v if op == "NEG" else ~v)
    a = _eval_raw_const_z(nodes, nd[1])
    b = _eval_raw_const_z(nodes, nd[2])
    if a is None or b is None:
        return None
    if op == "+":
        return a + b
    if op == "-":
        return a - b
    if op == "*":
        return a * b
    if op == "&":
        return a & b
    if op == "|":
        return a | b
    if op == "^":
        return a ^ b
    if op == "<<":
        return None if (b < 0 or b > 4096) else (a << b)
    if op == "**":
        return None if (b < 0 or b > 1024) else (a ** b)
    return None


class ExprCorpusAccumulator:
    def __init__(self) -> None:
        self.rows_scanned = 0
        self.exprs_parsed = 0
        self.exprs_unparseable = 0
        self.shl_total_nodes = 0
        self.shl_literal_rhs = 0
        self.shl_composite_const_rhs = 0
        self.shl_nonconst_rhs = 0
        self.shl_in_0_to_w_minus_1 = 0
        self.shl_in_w_to_2w_minus_1 = 0
        self.shl_outside_0_to_2w_minus_1 = 0
        self.shl_max_value = 0
        self.pow_total_nodes = 0
        self.pow_max_exponent = 0
        self.max_decimal_literal_digits = 0
        self.max_hex_literal_digits = 0
        self.max_const_bits = 0

    def add_expr(self, expr: str, width: int) -> None:
        for m in _HEX_DEC_RE.finditer(expr):
            tok = m.group(0)
            if tok.startswith(("0x", "0X")):
                dlen = len(tok) - 2
                if dlen > self.max_hex_literal_digits:
                    self.max_hex_literal_digits = dlen
                bl = int(tok, 16).bit_length()
            else:
                dlen = len(tok)
                if dlen > self.max_decimal_literal_digits:
                    self.max_decimal_literal_digits = dlen
                bl = int(tok, 10).bit_length()
            if bl > self.max_const_bits:
                self.max_const_bits = bl

        if "<<" not in expr and "**" not in expr:
            self.exprs_parsed += 1
            return

        parsed = _parse_raw_ast(expr)
        if parsed is None:
            self.exprs_unparseable += 1
            return

        self.exprs_parsed += 1
        nodes, _root = parsed
        two_w = 1 << width
        for nd in nodes:
            op = nd[0]
            if op == "<<":
                self.shl_total_nodes += 1
                rhs = nodes[nd[2]]
                is_lit = rhs[0] == "CONST" and not rhs[2]
                if is_lit:
                    self.shl_literal_rhs += 1
                sv = _eval_raw_const_z(nodes, nd[2])
                if sv is None:
                    self.shl_nonconst_rhs += 1
                    self.shl_outside_0_to_2w_minus_1 += 1
                else:
                    if not is_lit:
                        self.shl_composite_const_rhs += 1
                    bl = abs(int(sv)).bit_length()
                    if bl > self.max_const_bits:
                        self.max_const_bits = bl
                    if sv > self.shl_max_value:
                        self.shl_max_value = int(sv)
                    if 0 <= sv < width:
                        self.shl_in_0_to_w_minus_1 += 1
                    elif width <= sv < two_w:
                        self.shl_in_w_to_2w_minus_1 += 1
                    else:
                        self.shl_outside_0_to_2w_minus_1 += 1
            elif op == "**":
                self.pow_total_nodes += 1
                ev = _eval_raw_const_z(nodes, nd[2])
                if ev is not None and ev > self.pow_max_exponent:
                    self.pow_max_exponent = int(ev)

    def merge_from(self, other: "ExprCorpusAccumulator") -> None:
        self.rows_scanned += other.rows_scanned
        self.exprs_parsed += other.exprs_parsed
        self.exprs_unparseable += other.exprs_unparseable
        self.shl_total_nodes += other.shl_total_nodes
        self.shl_literal_rhs += other.shl_literal_rhs
        self.shl_composite_const_rhs += other.shl_composite_const_rhs
        self.shl_nonconst_rhs += other.shl_nonconst_rhs
        self.shl_in_0_to_w_minus_1 += other.shl_in_0_to_w_minus_1
        self.shl_in_w_to_2w_minus_1 += other.shl_in_w_to_2w_minus_1
        self.shl_outside_0_to_2w_minus_1 += other.shl_outside_0_to_2w_minus_1
        self.shl_max_value = max(self.shl_max_value, other.shl_max_value)
        self.pow_total_nodes += other.pow_total_nodes
        self.pow_max_exponent = max(self.pow_max_exponent, other.pow_max_exponent)
        self.max_decimal_literal_digits = max(self.max_decimal_literal_digits, other.max_decimal_literal_digits)
        self.max_hex_literal_digits = max(self.max_hex_literal_digits, other.max_hex_literal_digits)
        self.max_const_bits = max(self.max_const_bits, other.max_const_bits)

    def to_dict(self) -> Dict[str, Any]:
        return {
            "rows_scanned": self.rows_scanned,
            "exprs_parsed": self.exprs_parsed,
            "exprs_unparseable": self.exprs_unparseable,
            "shl_total_nodes": self.shl_total_nodes,
            "shl_literal_rhs": self.shl_literal_rhs,
            "shl_composite_const_rhs": self.shl_composite_const_rhs,
            "shl_nonconst_rhs": self.shl_nonconst_rhs,
            "shl_in_0_to_w_minus_1": self.shl_in_0_to_w_minus_1,
            "shl_in_w_to_2w_minus_1": self.shl_in_w_to_2w_minus_1,
            "shl_outside_0_to_2w_minus_1": self.shl_outside_0_to_2w_minus_1,
            "shl_max_value": self.shl_max_value,
            "pow_total_nodes": self.pow_total_nodes,
            "pow_max_exponent": self.pow_max_exponent,
            "max_decimal_literal_digits": self.max_decimal_literal_digits,
            "max_hex_literal_digits": self.max_hex_literal_digits,
            "max_const_bits": self.max_const_bits,
        }


class CertBoundsAccumulator:
    def __init__(self) -> None:
        self.certs_scanned = 0
        self.by_cert_type: Counter[str] = Counter()
        self.min_width = 10**9
        self.max_width = 0
        self.max_var_names = 0
        self.max_rule1_var_names = 0
        self.max_atom_streams = 0
        self.max_union_streams = 0
        self.max_potential_streams = 0
        self.max_json_int_digits = 0
        self.max_const_bits = 0
        self.max_dag_node_id = 0
        self.max_dag_nodes = 0
        self.dag_id_ge_len_count = 0
        self.max_atoms_per_cert = 0
        self.max_derivs_per_cert = 0
        self.max_states_per_layer = 0
        self.max_bitwise_state_product = 0
        self.max_potential_states_per_layer = 0
        self.max_rule1_multiset_degree = 0
        self.max_rule1_poly_terms = 0
        self.max_rule2_per_var_exponent = 0
        self.max_rule2_total_degree = 0
        self.max_rule2_monomial_terms = 0
        self.max_rule2_ff_terms = 0

    def _scan_cert_dag(self, dag: Dict[str, Any]) -> None:
        nodes = dag.get("nodes", [])
        nlen = len(nodes)
        if nlen > self.max_dag_nodes:
            self.max_dag_nodes = nlen
        rt = int(dag.get("root", 0))
        if rt > self.max_dag_node_id:
            self.max_dag_node_id = rt
        has_gap = False
        for nd in nodes:
            nid = int(nd["id"])
            if nid > self.max_dag_node_id:
                self.max_dag_node_id = nid
            if nid >= nlen:
                has_gap = True
            if nd.get("op") == "CONST":
                bl = abs(int(nd["val"])).bit_length()
                if bl > self.max_const_bits:
                    self.max_const_bits = bl
        if has_gap:
            self.dag_id_ge_len_count += 1

    def _scan_atoms_derivs(self, atoms: List[Dict[str, Any]], derivs: List[Dict[str, Any]]) -> None:
        if len(atoms) > self.max_atoms_per_cert:
            self.max_atoms_per_cert = len(atoms)
        if len(derivs) > self.max_derivs_per_cert:
            self.max_derivs_per_cert = len(derivs)
        for a in atoms:
            st = a.get("streams", [])
            if len(st) > self.max_atom_streams:
                self.max_atom_streams = len(st)
            for ly in a.get("outs", []):
                if len(ly) > self.max_states_per_layer:
                    self.max_states_per_layer = len(ly)
        for d in derivs:
            aid = int(d["atom_id"])
            u_set = set(atoms[aid].get("streams", []))
            kind = d["kind"]
            if kind == "BITWISE":
                a1 = atoms[int(d["lhs"])]
                a2 = atoms[int(d["rhs"])]
                u_set.update(a1.get("streams", []))
                u_set.update(a2.get("streams", []))
                for i in range(int(d["width"])):
                    prod = len(a1["outs"][i]) * len(a2["outs"][i])
                    if prod > self.max_bitwise_state_product:
                        self.max_bitwise_state_product = prod
            elif kind in ("TRUNC", "SHL_CONST", "NOT"):
                u_set.update(atoms[int(d["src"])].get("streams", []))
            elif kind == "CARRY_DET":
                for taid, _ in d.get("terms", []):
                    u_set.update(atoms[int(taid)].get("streams", []))
            if len(u_set) > self.max_union_streams:
                self.max_union_streams = len(u_set)

    def add_cert(self, raw_json: str, cert: Dict[str, Any], expr_acc: ExprCorpusAccumulator) -> None:
        self.certs_scanned += 1
        ctype = str(cert["cert_type"])
        self.by_cert_type[ctype] += 1
        w = int(cert["width"])
        if w < self.min_width:
            self.min_width = w
        if w > self.max_width:
            self.max_width = w
        vns = cert.get("var_names", [])
        if len(vns) > self.max_var_names:
            self.max_var_names = len(vns)

        if self.max_json_int_digits < len(str(w)):
            self.max_json_int_digits = len(str(w))
        for m in _LONG_DIGITS_RE.finditer(raw_json):
            dlen = m.end() - m.start()
            if dlen > self.max_json_int_digits:
                self.max_json_int_digits = dlen

        if ctype == "A6_CARRY_AUTOMATON_POTENTIAL":
            self._scan_cert_dag(cert["dag1"])
            self._scan_cert_dag(cert["dag2"])
            self._scan_atoms_derivs(cert["atoms"], cert["derivations"])
            pot = cert["potential"]
            p_st = pot.get("streams", [])
            if len(p_st) > self.max_potential_streams:
                self.max_potential_streams = len(p_st)
            for ly in pot.get("layers", []):
                if len(ly) > self.max_potential_states_per_layer:
                    self.max_potential_states_per_layer = len(ly)

        elif ctype in ("RULE1_SYNTACTIC_MINTERM_POLY", "RULE1_ATOM_SIMP_MINTERM_POLY"):
            if len(vns) > self.max_rule1_var_names:
                self.max_rule1_var_names = len(vns)
            if ctype == "RULE1_SYNTACTIC_MINTERM_POLY":
                for ent in cert.get("opaque_atoms", []):
                    expr_acc.add_expr(ent["expr"], w)
                for ent in cert.get("atom_expansions", []):
                    expr_acc.add_expr(ent["expr"], w)
                    plist = ent.get("poly", [])
                    if len(plist) > self.max_rule1_poly_terms:
                        self.max_rule1_poly_terms = len(plist)
                    for mon, _ in plist:
                        if len(mon) > self.max_rule1_multiset_degree:
                            self.max_rule1_multiset_degree = len(mon)
            else:
                self._scan_atoms_derivs(cert["atoms"], cert["derivations"])
                for ent in cert.get("simplified_subtrees", []):
                    expr_acc.add_expr(ent["expr"], w)
                    self._scan_cert_dag(ent["subdag"])
                    plist = ent.get("poly", [])
                    if len(plist) > self.max_rule1_poly_terms:
                        self.max_rule1_poly_terms = len(plist)
                    for mon, _ in plist:
                        if len(mon) > self.max_rule1_multiset_degree:
                            self.max_rule1_multiset_degree = len(mon)

        elif ctype == "RULE2_FALLING_FACTORIAL":
            mp = cert.get("monomial_poly", [])
            ff = cert.get("ff_terms", [])
            if len(mp) > self.max_rule2_monomial_terms:
                self.max_rule2_monomial_terms = len(mp)
            if len(ff) > self.max_rule2_ff_terms:
                self.max_rule2_ff_terms = len(ff)
            for ent in mp + ff:
                exps = [int(e) for e in ent.get("exps", [])]
                if exps:
                    me = max(exps)
                    te = sum(exps)
                    if me > self.max_rule2_per_var_exponent:
                        self.max_rule2_per_var_exponent = me
                    if te > self.max_rule2_total_degree:
                        self.max_rule2_total_degree = te

    def merge_from(self, other: "CertBoundsAccumulator") -> None:
        self.certs_scanned += other.certs_scanned
        self.by_cert_type.update(other.by_cert_type)
        self.min_width = min(self.min_width, other.min_width)
        self.max_width = max(self.max_width, other.max_width)
        self.max_var_names = max(self.max_var_names, other.max_var_names)
        self.max_rule1_var_names = max(self.max_rule1_var_names, other.max_rule1_var_names)
        self.max_atom_streams = max(self.max_atom_streams, other.max_atom_streams)
        self.max_union_streams = max(self.max_union_streams, other.max_union_streams)
        self.max_potential_streams = max(self.max_potential_streams, other.max_potential_streams)
        self.max_json_int_digits = max(self.max_json_int_digits, other.max_json_int_digits)
        self.max_const_bits = max(self.max_const_bits, other.max_const_bits)
        self.max_dag_node_id = max(self.max_dag_node_id, other.max_dag_node_id)
        self.max_dag_nodes = max(self.max_dag_nodes, other.max_dag_nodes)
        self.dag_id_ge_len_count += other.dag_id_ge_len_count
        self.max_atoms_per_cert = max(self.max_atoms_per_cert, other.max_atoms_per_cert)
        self.max_derivs_per_cert = max(self.max_derivs_per_cert, other.max_derivs_per_cert)
        self.max_states_per_layer = max(self.max_states_per_layer, other.max_states_per_layer)
        self.max_bitwise_state_product = max(self.max_bitwise_state_product, other.max_bitwise_state_product)
        self.max_potential_states_per_layer = max(
            self.max_potential_states_per_layer, other.max_potential_states_per_layer
        )
        self.max_rule1_multiset_degree = max(self.max_rule1_multiset_degree, other.max_rule1_multiset_degree)
        self.max_rule1_poly_terms = max(self.max_rule1_poly_terms, other.max_rule1_poly_terms)
        self.max_rule2_per_var_exponent = max(self.max_rule2_per_var_exponent, other.max_rule2_per_var_exponent)
        self.max_rule2_total_degree = max(self.max_rule2_total_degree, other.max_rule2_total_degree)
        self.max_rule2_monomial_terms = max(self.max_rule2_monomial_terms, other.max_rule2_monomial_terms)
        self.max_rule2_ff_terms = max(self.max_rule2_ff_terms, other.max_rule2_ff_terms)


def _scan_one_cert_shard(
    shard_rel: str,
    meta_rows: List[Tuple[int, str, str, str, int, str]],
) -> Tuple[ExprCorpusAccumulator, CertBoundsAccumulator]:
    e_acc = ExprCorpusAccumulator()
    c_acc = CertBoundsAccumulator()
    shard_path = J2_DIR / shard_rel
    with gzip.open(shard_path, "rt", encoding="utf-8") as gf:
        for idx, raw_line in enumerate(gf, start=1):
            s = raw_line.strip()
            ln_no, _qid, obf, out_e, w, _ctype = meta_rows[idx - 1]
            assert ln_no == idx
            e_acc.rows_scanned += 1
            e_acc.add_expr(obf, w)
            e_acc.add_expr(out_e, w)
            cert_obj = json.loads(s)
            c_acc.add_cert(s, cert_obj, e_acc)
    return e_acc, c_acc


def _scan_expr_batch(items: List[Tuple[str, Optional[str], Optional[str], int]]) -> ExprCorpusAccumulator:
    acc = ExprCorpusAccumulator()
    for e1, e2, e3, w in items:
        acc.rows_scanned += 1
        if e1 is not None:
            acc.add_expr(e1, w)
        if e2 is not None:
            acc.add_expr(e2, w)
        if e3 is not None:
            acc.add_expr(e3, w)
    return acc


def scan_corpora_and_dev_certificates(
    j2_cert_exprs: ExprCorpusAccumulator,
    j2_cert_bounds: CertBoundsAccumulator,
    workers: int,
) -> Dict[str, Any]:
    t0 = time.perf_counter()
    mf = json.loads(MANIFEST_REPO.read_text(encoding="utf-8"))
    t2 = _track2_root()
    ctx = mp.get_context("spawn")

    manifest_batches: List[List[Tuple[str, Optional[str], Optional[str], int]]] = []
    cur_b: List[Tuple[str, Optional[str], Optional[str], int]] = []
    for ds in mf["datasets"]:
        w = int(ds.get("bitwidth", 64))
        for _ridx, obf, gt in iter_dataset_rows(ds):
            cur_b.append((obf, gt, None, w))
            if len(cur_b) >= 4000:
                manifest_batches.append(cur_b)
                cur_b = []
    if cur_b:
        manifest_batches.append(cur_b)

    deploy_batches: List[List[Tuple[str, Optional[str], Optional[str], int]]] = []
    cur_d: List[Tuple[str, Optional[str], Optional[str], int]] = []
    deploy_full = t2 / "results" / "deploy_queries_v1_split_global.jsonl"
    with deploy_full.open(encoding="utf-8") as f:
        for ln in f:
            r = json.loads(ln)
            w = int(r.get("width", 64))
            cur_d.append((r["obf"], r["out"], None, w))
            if len(cur_d) >= 4000:
                deploy_batches.append(cur_d)
                cur_d = []
    if cur_d:
        deploy_batches.append(cur_d)

    hardset_batches: List[List[Tuple[str, Optional[str], Optional[str], int]]] = []
    hardsets_dir = t2 / "results" / "hardsets_v1"
    for ds_name in HARDSET_NAMES:
        hb: List[Tuple[str, Optional[str], Optional[str], int]] = []
        with (hardsets_dir / f"{ds_name}.jsonl").open(encoding="utf-8") as f:
            for ln in f:
                r = json.loads(ln)
                w = int(r.get("width", 64))
                e1 = r["obf"] if isinstance(r.get("obf"), str) else None
                e2 = r["out"] if (isinstance(r.get("out"), str) and r.get("out_parseable")) else None
                e3 = r["tgt"] if (isinstance(r.get("tgt"), str) and r.get("tgt_parseable")) else None
                hb.append((e1, e2, e3, w))
        hardset_batches.append(hb)

    acc_sample = ExprCorpusAccumulator()
    sample_path = ROOT / "benchmarks" / "permissive_repro_sample.jsonl"
    if sample_path.exists():
        with sample_path.open(encoding="utf-8") as f:
            for ln in f:
                r = json.loads(ln)
                w = int(r.get("width", 64))
                acc_sample.rows_scanned += 1
                acc_sample.add_expr(r["obf"], w)
                acc_sample.add_expr(r["out"], w)

    acc_manifest = ExprCorpusAccumulator()
    acc_deploy = ExprCorpusAccumulator()
    acc_hardsets = ExprCorpusAccumulator()
    acc_cert_exprs = ExprCorpusAccumulator()
    acc_cert_bounds = CertBoundsAccumulator()
    acc_cert_exprs.merge_from(j2_cert_exprs)
    acc_cert_bounds.merge_from(j2_cert_bounds)

    with ProcessPoolExecutor(max_workers=workers, mp_context=ctx) as ex:
        f_man = [ex.submit(_scan_expr_batch, b) for b in manifest_batches]
        f_dep = [ex.submit(_scan_expr_batch, b) for b in deploy_batches]
        f_hs = [ex.submit(_scan_expr_batch, b) for b in hardset_batches]

        for fut in f_man:
            acc_manifest.merge_from(fut.result())
        for fut in f_dep:
            acc_deploy.merge_from(fut.result())
        for fut in f_hs:
            acc_hardsets.merge_from(fut.result())

    # Include the 183 J1 dev honest certificates (exact same seed 20261204 as run_d06_sec4_4_cross_verify.py)
    import random

    dev_rows = _load_dev_rows_with_exprs()
    rng = random.Random(20261204)
    in_rows = [r for r in dev_rows if r["row_class"] == "IN"]
    out_rows = [r for r in dev_rows if r["row_class"] == "OUT"]
    rng.shuffle(in_rows)
    rng.shuffle(out_rows)

    collected_counts: Counter[str] = Counter()
    stateful_a6 = 0
    for r in in_rows:
        if collected_counts["A6_CARRY_AUTOMATON_POTENTIAL"] >= 50 and stateful_a6 >= 15:
            break
        res = prove_joint_pair(r["obf"], r["gt"], w=64, timeout_s=5.0, emit_cert=True)
        if res.verdict == "PROVED_EQUAL" and res.cert_obj is not None and res.cert_type == "A6_CARRY_AUTOMATON_POTENTIAL":
            has_ms = any(len(ly) >= 2 for a in res.cert_obj["atoms"] for ly in a["outs"])
            take = False
            if collected_counts["A6_CARRY_AUTOMATON_POTENTIAL"] < 50:
                take = True
                if has_ms:
                    stateful_a6 += 1
            elif has_ms and stateful_a6 < 15:
                take = True
                stateful_a6 += 1
            if take:
                collected_counts[res.cert_type] += 1
                acc_cert_exprs.rows_scanned += 1
                acc_cert_exprs.add_expr(r["obf"], 64)
                acc_cert_exprs.add_expr(r["gt"], 64)
                raw_s = json.dumps(res.cert_obj, separators=(",", ":"))
                acc_cert_bounds.add_cert(raw_s, res.cert_obj, acc_cert_exprs)

    targets_out = {
        "RULE1_SYNTACTIC_MINTERM_POLY": 50,
        "RULE1_ATOM_SIMP_MINTERM_POLY": 25,
        "RULE2_FALLING_FACTORIAL": 50,
    }
    for r in out_rows:
        if all(collected_counts[k] >= v for k, v in targets_out.items()):
            break
        res = prove_joint_pair(r["obf"], r["gt"], w=64, timeout_s=5.0, emit_cert=True)
        if res.verdict == "PROVED_EQUAL" and res.cert_obj is not None and res.cert_type in targets_out:
            if collected_counts[res.cert_type] < targets_out[res.cert_type]:
                collected_counts[res.cert_type] += 1
                acc_cert_exprs.rows_scanned += 1
                acc_cert_exprs.add_expr(r["obf"], 64)
                acc_cert_exprs.add_expr(r["gt"], 64)
                raw_s = json.dumps(res.cert_obj, separators=(",", ":"))
                acc_cert_bounds.add_cert(raw_s, res.cert_obj, acc_cert_exprs)

    combined_eval_benchmarks = ExprCorpusAccumulator()
    for sub in (acc_manifest, acc_deploy, acc_hardsets):
        combined_eval_benchmarks.merge_from(sub)

    combined_eval_and_certs = ExprCorpusAccumulator()
    combined_eval_and_certs.merge_from(combined_eval_benchmarks)
    combined_eval_and_certs.merge_from(acc_cert_exprs)

    obs_max_stream_vars = max(
        acc_cert_bounds.max_atom_streams,
        acc_cert_bounds.max_union_streams,
        acc_cert_bounds.max_potential_streams,
        acc_cert_bounds.max_rule1_var_names,
    )
    obs_max_int_digits = max(
        acc_cert_bounds.max_json_int_digits,
        combined_eval_and_certs.max_decimal_literal_digits,
        combined_eval_and_certs.max_hex_literal_digits,
    )
    obs_max_const_bits = max(acc_cert_bounds.max_const_bits, combined_eval_and_certs.max_const_bits)
    obs_max_mon_exp = max(
        acc_cert_bounds.max_rule2_per_var_exponent,
        acc_cert_bounds.max_rule1_multiset_degree,
        combined_eval_and_certs.pow_max_exponent,
    )
    obs_max_poly_terms = max(
        acc_cert_bounds.max_rule1_poly_terms,
        acc_cert_bounds.max_rule2_monomial_terms,
        acc_cert_bounds.max_rule2_ff_terms,
    )

    limits_table = {
        "MAX_WIDTH": {"configured_limit": MAX_WIDTH, "observed_max": acc_cert_bounds.max_width},
        "MAX_STREAM_VARS": {"configured_limit": MAX_STREAM_VARS, "observed_max": obs_max_stream_vars},
        "MAX_INT_DIGITS": {"configured_limit": MAX_INT_DIGITS, "observed_max": obs_max_int_digits},
        "MAX_CONST_BITS": {"configured_limit": MAX_CONST_BITS, "observed_max": obs_max_const_bits},
        "MAX_MONOMIAL_EXP": {"configured_limit": MAX_MONOMIAL_EXP, "observed_max": obs_max_mon_exp},
        "POLY_CAP": {"configured_limit": POLY_CAP, "observed_max": obs_max_poly_terms},
        "MAX_DAG_NODE_ID": {"configured_limit": MAX_DAG_NODE_ID, "observed_max": acc_cert_bounds.max_dag_node_id},
    }

    return {
        "elapsed_s": round(time.perf_counter() - t0, 2),
        "corpora": {
            "manifest_55_datasets": acc_manifest.to_dict(),
            "suite_a_deploy_queries": acc_deploy.to_dict(),
            "suite_b_hardsets_10": acc_hardsets.to_dict(),
            "evaluation_benchmarks_combined": combined_eval_benchmarks.to_dict(),
            "archived_and_dev_genuine_certs_exprs": acc_cert_exprs.to_dict(),
            "all_evaluation_benchmarks_and_certs_combined": combined_eval_and_certs.to_dict(),
            "permissive_repro_sample_with_synthetic_cli_cases": acc_sample.to_dict(),
        },
        "genuine_certificate_bounds": {
            "certs_scanned": acc_cert_bounds.certs_scanned,
            "by_cert_type": dict(sorted(acc_cert_bounds.by_cert_type.items())),
            "min_width": acc_cert_bounds.min_width,
            "max_width": acc_cert_bounds.max_width,
            "max_var_names": acc_cert_bounds.max_var_names,
            "max_rule1_var_names": acc_cert_bounds.max_rule1_var_names,
            "max_atom_streams": acc_cert_bounds.max_atom_streams,
            "max_union_streams": acc_cert_bounds.max_union_streams,
            "max_potential_streams": acc_cert_bounds.max_potential_streams,
            "max_json_int_digits": acc_cert_bounds.max_json_int_digits,
            "max_const_bits": acc_cert_bounds.max_const_bits,
            "max_dag_node_id": acc_cert_bounds.max_dag_node_id,
            "max_dag_nodes": acc_cert_bounds.max_dag_nodes,
            "dag_id_ge_len_count": acc_cert_bounds.dag_id_ge_len_count,
            "max_atoms_per_cert": acc_cert_bounds.max_atoms_per_cert,
            "max_derivs_per_cert": acc_cert_bounds.max_derivs_per_cert,
            "max_states_per_layer": acc_cert_bounds.max_states_per_layer,
            "max_bitwise_state_product": acc_cert_bounds.max_bitwise_state_product,
            "max_potential_states_per_layer": acc_cert_bounds.max_potential_states_per_layer,
            "max_rule1_multiset_degree": acc_cert_bounds.max_rule1_multiset_degree,
            "max_rule1_poly_terms": acc_cert_bounds.max_rule1_poly_terms,
            "max_rule2_per_var_exponent": acc_cert_bounds.max_rule2_per_var_exponent,
            "max_rule2_total_degree": acc_cert_bounds.max_rule2_total_degree,
            "max_rule2_monomial_terms": acc_cert_bounds.max_rule2_monomial_terms,
            "max_rule2_ff_terms": acc_cert_bounds.max_rule2_ff_terms,
        },
        "resource_limits_vs_observed_max": limits_table,
    }


def _verify_j2_shard_slice(
    params: Tuple[str, int, int, List[Tuple[int, str, str, str, int, str]]]
) -> Dict[str, Any]:
    """Verify and bounds-scan lines [start_1based .. end_1based_excl) of a J2 shard in one pass."""
    from scripts.run_d06_sec4_4_cross_verify import _StreamingBatchProc

    shard_rel, start_1based, end_1based_excl, slice_meta = params
    t0 = time.perf_counter()
    shard_path = J2_DIR / shard_rel
    py_proc = _StreamingBatchProc([sys.executable, str(PY_TCB), "--batch-jsonl", "-"])
    mjs_proc = _StreamingBatchProc(["node", str(MJS_TCB), "--batch-jsonl", "-"])

    py_ok_cnt = 0
    mjs_ok_cnt = 0
    disag_cnt = 0
    disagreements: List[Dict[str, Any]] = []
    honest_rejections: List[Dict[str, Any]] = []
    by_cert_type: Counter[str] = Counter()
    py_ms_total = 0.0
    mjs_ms_total = 0.0
    e_acc = ExprCorpusAccumulator()
    c_acc = CertBoundsAccumulator()

    def _check_py(bl: str) -> Tuple[bool, Optional[str], float]:
        ts = time.perf_counter()
        ok, err = py_proc.check_one(bl)
        return ok, err, (time.perf_counter() - ts) * 1000.0

    def _check_mjs(bl: str) -> Tuple[bool, Optional[str], float]:
        ts = time.perf_counter()
        ok, err = mjs_proc.check_one(bl)
        return ok, err, (time.perf_counter() - ts) * 1000.0

    try:
        with ThreadPoolExecutor(max_workers=2) as pair_pool:
            with gzip.open(shard_path, "rt", encoding="utf-8") as gf:
                for idx, raw_cert_line in enumerate(gf, start=1):
                    if idx < start_1based:
                        continue
                    if idx >= end_1based_excl:
                        break
                    cert_str = raw_cert_line.strip()
                    ln_no, qid, obf, out_e, w, ctype = slice_meta[idx - start_1based]
                    if ln_no != idx:
                        raise RuntimeError(f"Shard line alignment error in {shard_rel}: {ln_no} != {idx}")
                    by_cert_type[ctype] += 1
                    batch_line = json.dumps(
                        {"id": qid, "obf": obf, "out": out_e, "width": w, "cert_json": cert_str},
                        separators=(",", ":"),
                        ensure_ascii=False,
                    )
                    f_py = pair_pool.submit(_check_py, batch_line)
                    f_mjs = pair_pool.submit(_check_mjs, batch_line)

                    # Scan expression & certificate bounds in parallel while subprocesses verify batch_line
                    e_acc.rows_scanned += 1
                    e_acc.add_expr(obf, w)
                    e_acc.add_expr(out_e, w)
                    c_acc.add_cert(cert_str, json.loads(cert_str), e_acc)

                    py_ok, py_err, py_dt = f_py.result()
                    mjs_ok, mjs_err, mjs_dt = f_mjs.result()
                    py_ms_total += py_dt
                    mjs_ms_total += mjs_dt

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
        "start_1based": start_1based,
        "n_certs": len(slice_meta),
        "py_accepted": py_ok_cnt,
        "mjs_accepted": mjs_ok_cnt,
        "disagreements_count": disag_cnt,
        "disagreement_samples": disagreements,
        "honest_rejection_samples": honest_rejections,
        "by_cert_type": dict(by_cert_type),
        "py_stream_ms": py_ms_total,
        "mjs_stream_ms": mjs_ms_total,
        "wall_s": round(time.perf_counter() - t0, 2),
        "expr_acc": e_acc,
        "cert_acc": c_acc,
    }


def main() -> int:
    ap = argparse.ArgumentParser(description="Re-verify 92,864 certificates and scan benchmark/certificate bounds.")
    ap.add_argument("--workers", type=int, default=8)
    ap.add_argument("--require-clean-git", action="store_true")
    ap.add_argument("--out-json", type=str, default=str(OUT_JSON))
    args = ap.parse_args()

    prov = _provenance()
    if args.require_clean_git and prov["git_dirty"]:
        raise RuntimeError("Working tree is dirty; commit before running with --require-clean-git.")
    if prov["src_diff_vs_j1_frozen_bytes"] != 0:
        raise RuntimeError("src/ differs from j1-frozen.")

    t0 = time.perf_counter()
    certs_mf = json.loads((J2_DIR / "certs_manifest.json").read_text(encoding="utf-8"))
    shard_entries = certs_mf["shards"]
    print(f"Building expression lookup across {len(shard_entries)} certificate shards...", flush=True)
    by_shard = build_j2_cert_lookup()

    slice_tasks: List[Tuple[str, int, int, List[Tuple[int, str, str, str, int, str]]]] = []
    slice_size = 500
    for sh in shard_entries:
        sh_rel = sh["shard"]
        act_sha = _sha256_file(J2_DIR / sh_rel)
        if act_sha != sh["sha256"]:
            raise RuntimeError(f"Shard SHA-256 mismatch for {sh_rel}")
        rows = by_shard[sh_rel]
        if len(rows) != int(sh["n_certs"]):
            raise RuntimeError(f"Shard count mismatch for {sh_rel}")
        for st0 in range(0, len(rows), slice_size):
            ed0 = min(len(rows), st0 + slice_size)
            slice_tasks.append((sh_rel, st0 + 1, ed0 + 1, rows[st0:ed0]))

    print(
        f"Re-verifying and bounds-scanning 90,336 primary-evaluation certificates across {len(slice_tasks)} slices ({args.workers} workers)...",
        flush=True,
    )
    slices_by_shard: Dict[str, List[Dict[str, Any]]] = {sh["shard"]: [] for sh in shard_entries}
    j2_cert_exprs = ExprCorpusAccumulator()
    j2_cert_bounds = CertBoundsAccumulator()
    ctx = mp.get_context("spawn")
    with ProcessPoolExecutor(max_workers=args.workers, mp_context=ctx) as ex:
        futs = [ex.submit(_verify_j2_shard_slice, task) for task in slice_tasks]
        for fut in as_completed(futs):
            sr = fut.result()
            j2_cert_exprs.merge_from(sr.pop("expr_acc"))
            j2_cert_bounds.merge_from(sr.pop("cert_acc"))
            slices_by_shard[sr["shard"]].append(sr)

    shard_results: List[Dict[str, Any]] = []
    for sh in sorted(shard_entries, key=lambda x: x["shard"]):
        sh_rel = sh["shard"]
        parts = sorted(slices_by_shard[sh_rel], key=lambda x: x["start_1based"])
        by_ct: Counter[str] = Counter()
        dis_s: List[Dict[str, Any]] = []
        rej_s: List[Dict[str, Any]] = []
        for pt in parts:
            by_ct.update(pt["by_cert_type"])
            for d in pt["disagreement_samples"]:
                if len(dis_s) < 25:
                    dis_s.append(d)
            for r in pt["honest_rejection_samples"]:
                if len(rej_s) < 25:
                    rej_s.append(r)
        agg = {
            "shard": sh_rel,
            "n_certs": sum(p["n_certs"] for p in parts),
            "py_accepted": sum(p["py_accepted"] for p in parts),
            "mjs_accepted": sum(p["mjs_accepted"] for p in parts),
            "disagreements_count": sum(p["disagreements_count"] for p in parts),
            "disagreement_samples": dis_s,
            "honest_rejection_samples": rej_s,
            "by_cert_type": dict(sorted(by_ct.items())),
            "py_stream_ms": round(sum(p["py_stream_ms"] for p in parts), 2),
            "mjs_stream_ms": round(sum(p["mjs_stream_ms"] for p in parts), 2),
            "wall_s": round(max(p["wall_s"] for p in parts), 2),
        }
        shard_results.append(agg)
        print(
            f"  [{sh_rel}] n={agg['n_certs']} py_ok={agg['py_accepted']} "
            f"mjs_ok={agg['mjs_accepted']} disag={agg['disagreements_count']}",
            flush=True,
        )

    print("Re-verifying 183 dev honest + 2,345 tampered/edge inputs...", flush=True)
    tamper_res = run_j1_tamper_dual_check()

    # Compare item-by-item against pre-fix sec4_4_dual_verifier_summary.json
    pre_doc = json.loads(PRE_FIX_SEC44_JSON.read_text(encoding="utf-8"))
    verdict_changes: List[Dict[str, Any]] = []
    pre_shards = {s["shard"]: s for s in pre_doc["j2_honest_certificates"]["per_shard"]}
    for sr in shard_results:
        ps = pre_shards.get(sr["shard"])
        if ps is None or (
            sr["n_certs"] != ps["n_certs"]
            or sr["py_accepted"] != ps["py_accepted"]
            or sr["mjs_accepted"] != ps["mjs_accepted"]
            or sr["disagreements_count"] != ps["disagreements_count"]
        ):
            verdict_changes.append({"scope": sr["shard"], "post": sr, "pre": ps})

    pre_t = pre_doc["j1_s3_5_4_honest_and_tampers"]
    for key in (
        "dev_honest_checked",
        "dev_honest_both_accepted",
        "semantic_tamper_checked_total",
        "semantic_tamper_both_rejected_total",
        "semantic_tamper_by_kind_checked",
        "semantic_tamper_by_kind_both_rejected",
        "random_tamper_checked_total",
        "random_tamper_both_rejected_total",
        "random_tamper_by_type_checked",
        "random_tamper_by_type_both_rejected",
        "strict_json_edge_cases_checked",
        "strict_json_edge_cases_both_rejected",
        "disagreement_count",
    ):
        if tamper_res[key] != pre_t[key]:
            verdict_changes.append({"scope": f"j1_tamper.{key}", "post": tamper_res[key], "pre": pre_t[key]})

    j2_total = sum(s["n_certs"] for s in shard_results)
    j2_py_acc = sum(s["py_accepted"] for s in shard_results)
    j2_mjs_acc = sum(s["mjs_accepted"] for s in shard_results)
    j2_disag = sum(int(s["disagreements_count"]) for s in shard_results)
    total_disagreements = j2_disag + int(tamper_res["disagreement_count"])
    total_checks = (
        j2_total
        + tamper_res["dev_honest_checked"]
        + tamper_res["semantic_tamper_checked_total"]
        + tamper_res["random_tamper_checked_total"]
        + tamper_res["strict_json_edge_cases_checked"]
    )
    genuine_both_accepted = j2_py_acc + int(tamper_res["dev_honest_both_accepted"])
    tamper_both_rejected = (
        int(tamper_res["semantic_tamper_both_rejected_total"])
        + int(tamper_res["random_tamper_both_rejected_total"])
        + int(tamper_res["strict_json_edge_cases_both_rejected"])
    )

    print("Scanning all benchmark corpora and 183 dev certificates for bounds...", flush=True)
    scan_res = scan_corpora_and_dev_certificates(j2_cert_exprs, j2_cert_bounds, args.workers)

    limits_ok = all(
        v["observed_max"] <= v["configured_limit"]
        for v in scan_res["resource_limits_vs_observed_max"].values()
    )
    outside_shl = scan_res["corpora"]["all_evaluation_benchmarks_and_certs_combined"]["shl_outside_0_to_2w_minus_1"]

    all_pass = (
        total_checks == 92864
        and j2_total == 90336
        and j2_py_acc == 90336
        and j2_mjs_acc == 90336
        and genuine_both_accepted == 90519
        and tamper_both_rejected == 2345
        and total_disagreements == 0
        and len(verdict_changes) == 0
        and limits_ok
        and outside_shl == 0
    )

    out_doc = {
        "provenance": prov,
        "elapsed_s": round(time.perf_counter() - t0, 2),
        "j2_honest_certificates": {
            "total_checked": j2_total,
            "python_tcb_accepted": j2_py_acc,
            "nodejs_tcb_accepted": j2_mjs_acc,
            "disagreement_count": j2_disag,
            "per_shard": shard_results,
        },
        "j1_s3_5_4_honest_and_tampers": tamper_res,
        "comparison_vs_pre_fix_sec4_4": {
            "verdict_change_count": len(verdict_changes),
            "verdict_changes": verdict_changes,
        },
        "grand_totals": {
            "total_certificate_checks": total_checks,
            "genuine_certificates_both_accepted": genuine_both_accepted,
            "tampered_and_edge_both_rejected": tamper_both_rejected,
            "total_disagreements": total_disagreements,
            "verdict_change_count": len(verdict_changes),
            "all_checks_passed": all_pass,
        },
        "corpus_and_certificate_scan": scan_res,
    }

    out_p = Path(args.out_json)
    out_p.parent.mkdir(parents=True, exist_ok=True)
    out_p.write_text(json.dumps(out_doc, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(
        f"DONE in {out_doc['elapsed_s']}s: total_checks={total_checks}, genuine_accepted={genuine_both_accepted}, "
        f"tamper_rejected={tamper_both_rejected}, disagreements={total_disagreements}, "
        f"verdict_changes={len(verdict_changes)}, outside_shl={outside_shl}, all_pass={all_pass}",
        flush=True,
    )
    return 0 if all_pass else 1


if __name__ == "__main__":
    raise SystemExit(main())
