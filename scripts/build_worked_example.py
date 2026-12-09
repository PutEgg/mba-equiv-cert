#!/usr/bin/env python3
"""Emit the end-to-end 4-bit carry-automaton worked example certificate
(`docs/examples/a6_w4_carry_split.cert.json`), verify it with both standalone certificate
checkers, and extract every atom, derivation, weighted form, and backward potential value
into `results/d06/d06d_sec5_3_worked_example.json`.
"""

from __future__ import annotations

import argparse
import datetime
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
import time
from typing import Any, Dict, List

ROOT = Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from src.joint.dispatcher import prove_joint_pair

PY_TCB = ROOT / "tools" / "verify_cert_standalone.py"
MJS_TCB = ROOT / "tools" / "verify_cert_standalone.mjs"
CERT_OUT = ROOT / "docs" / "examples" / "a6_w4_carry_split.cert.json"
SUMMARY_OUT = ROOT / "results" / "d06" / "d06d_sec5_3_worked_example.json"

OBF_EXPR = "((x + y) & z) + ((x + y) & ~z)"
OUT_EXPR = "x + y"
WIDTH = 4


def _sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        while True:
            b = f.read(1 << 20)
            if not b:
                break
            h.update(b)
    return h.hexdigest()


def main() -> int:
    ap = argparse.ArgumentParser(description="Generate and verify the 4-bit carry-automaton worked example.")
    ap.add_argument("--require-clean-git", action="store_true")
    ap.add_argument("--cert-out", type=str, default=str(CERT_OUT))
    ap.add_argument("--out-json", type=str, default=str(SUMMARY_OUT))
    args = ap.parse_args()

    head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    dirty = bool(subprocess.check_output(["git", "status", "--porcelain"], cwd=ROOT, text=True).strip())
    if args.require_clean_git and dirty:
        raise RuntimeError("Working tree is dirty; commit before running with --require-clean-git.")

    t0 = time.perf_counter()
    res = prove_joint_pair(OBF_EXPR, OUT_EXPR, w=WIDTH, timeout_s=5.0, emit_cert=True)
    if res.verdict != "PROVED_EQUAL" or res.cert_obj is None or res.cert_type != "A6_CARRY_AUTOMATON_POTENTIAL":
        raise RuntimeError(f"Unexpected prover outcome on worked example: {res}")

    cert = res.cert_obj
    cert_p = Path(args.cert_out)
    cert_p.parent.mkdir(parents=True, exist_ok=True)
    cert_p.write_text(json.dumps(cert, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")

    # Verify with both standalone checkers
    p_py = subprocess.run(
        [sys.executable, str(PY_TCB), "--obf", OBF_EXPR, "--out", OUT_EXPR, "--width", str(WIDTH), "--cert", str(cert_p)],
        capture_output=True,
        text=True,
        check=False,
    )
    node_exe = shutil.which("node")
    if node_exe is None:
        raise RuntimeError("node executable not found in PATH.")
    p_mjs = subprocess.run(
        [node_exe, str(MJS_TCB), "--obf", OBF_EXPR, "--out", OUT_EXPR, "--width", str(WIDTH), "--cert", str(cert_p)],
        capture_output=True,
        text=True,
        check=False,
    )
    py_resp = json.loads(p_py.stdout.strip())
    mjs_resp = json.loads(p_mjs.stdout.strip())
    if p_py.returncode != 0 or not py_resp.get("ok") or p_mjs.returncode != 0 or not mjs_resp.get("ok"):
        raise RuntimeError(f"Checker failed on worked example: py={py_resp} mjs={mjs_resp}")

    # Extract per-layer potential table, transitions, and local weights g_i(q, sig)
    atoms = cert["atoms"]
    derivs = cert["derivations"]
    var_names = cert["var_names"]
    pot = cert["potential"]
    pot_streams = pot["streams"]
    sf_pos = pot["stateful_pos"]
    term_pairs = pot["terms"]
    term_atoms = [atoms[aid] for aid, _ in term_pairs]
    term_coeffs = [int(c) for _, c in term_pairs]
    S = 1 << len(pot_streams)

    def _proj(sub: List[int], sup: List[int]) -> List[int]:
        pos = [sup.index(s) for s in sub]
        out_t: List[int] = []
        for sig in range(1 << len(sup)):
            v = 0
            for sb_i, p_i in enumerate(pos):
                if (sig >> p_i) & 1:
                    v |= 1 << sb_i
            out_t.append(v)
        return out_t

    p_term = [_proj(at["streams"], pot_streams) for at in term_atoms]

    layer_rows: List[Dict[str, Any]] = []
    for i in range(WIDTH):
        modulus = 1 << (WIDTH - i)
        mod_mask = modulus - 1
        states_i = pot["layers"][i]
        u_vals_i = pot["U"][i]
        for q_idx, qt in enumerate(states_i):
            u_cur = int(u_vals_i[q_idx])
            g_by_sig: List[int] = []
            next_q_by_sig: List[Any] = []
            u_next_by_sig: List[int] = []
            for sig in range(S):
                g_val = 0
                for j, at in enumerate(term_atoms):
                    q_j = qt[sf_pos.index(j)] if j in sf_pos else 0
                    bit_j = (int(at["outs"][i][q_j]) >> p_term[j][sig]) & 1
                    if bit_j:
                        g_val = (g_val + term_coeffs[j]) & mod_mask
                g_by_sig.append(g_val)
                if i < WIDTH - 1:
                    nq = [
                        term_atoms[sf_pos[pos_k]]["nexts"][i][qt[pos_k]][p_term[sf_pos[pos_k]][sig]]
                        for pos_k in range(len(sf_pos))
                    ]
                    nq_idx = pot["layers"][i + 1].index(nq)
                    u_nxt = int(pot["U"][i + 1][nq_idx])
                    next_q_by_sig.append(nq)
                    u_next_by_sig.append(u_nxt)
                else:
                    next_q_by_sig.append(None)
                    u_next_by_sig.append(0)
                assert ((g_val + 2 * u_next_by_sig[-1]) & mod_mask) == u_cur

            layer_rows.append(
                {
                    "layer": i,
                    "modulus": modulus,
                    "state_index": q_idx,
                    "state_tuple": qt,
                    "U_val": u_cur,
                    "g_by_sig": g_by_sig,
                    "distinct_g_values": sorted(set(g_by_sig)),
                    "next_state_by_sig": next_q_by_sig,
                    "u_next_by_sig": u_next_by_sig,
                }
            )

    atom_summaries = []
    for a in atoms:
        state_counts = [len(ly) for ly in a["outs"]]
        atom_summaries.append(
            {
                "id": a["id"],
                "width": a["width"],
                "streams": [var_names[s] for s in a["streams"]],
                "state_counts_per_layer": state_counts,
                "max_states": max(state_counts),
            }
        )

    deriv_summaries = []
    for d in derivs:
        ds: Dict[str, Any] = {"deriv_id": d["deriv_id"], "atom_id": d["atom_id"], "kind": d["kind"]}
        if d["kind"] == "VAR":
            ds["var"] = var_names[d["stream"]]
        elif d["kind"] == "CONST":
            ds["val"] = d["val"]
        elif d["kind"] == "NOT":
            ds["src"] = d["src"]
        elif d["kind"] == "BITWISE":
            ds["op"] = d["op"]
            ds["lhs"] = d["lhs"]
            ds["rhs"] = d["rhs"]
        elif d["kind"] == "CARRY_DET":
            ds["K"] = d["K"]
            ds["terms"] = d["terms"]
        deriv_summaries.append(ds)

    root1 = str(cert["dag1"]["root"])
    root2 = str(cert["dag2"]["root"])
    w1 = cert["node_proofs_1"][root1]["weighted"]
    w2 = cert["node_proofs_2"][root2]["weighted"]

    out_doc = {
        "provenance": {
            "git_head": head,
            "git_dirty": dirty,
            "elapsed_s": round(time.perf_counter() - t0, 3),
            "generated_at_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(timespec="seconds"),
            "script_sha256": _sha256_file(Path(__file__).resolve()),
        },
        "example": {
            "obf": OBF_EXPR,
            "out": OUT_EXPR,
            "width": WIDTH,
            "var_names": var_names,
            "cert_rel_path": "docs/examples/a6_w4_carry_split.cert.json",
            "cert_sha256": _sha256_file(cert_p),
            "cert_bytes": cert_p.stat().st_size,
            "python_checker_ok": True,
            "nodejs_checker_ok": True,
            "atoms_count": len(atoms),
            "derivations_count": len(derivs),
            "dag1_nodes_count": len(cert["dag1"]["nodes"]),
            "dag2_nodes_count": len(cert["dag2"]["nodes"]),
            "root_weighted_obf": w1,
            "root_weighted_out": w2,
            "diff_weighted": cert["diff_weighted"],
            "potential_K": int(pot["K"]),
            "potential_terms": pot["terms"],
            "potential_streams": [var_names[s] for s in pot_streams],
            "potential_stateful_atom_ids": [term_pairs[idx][0] for idx in sf_pos],
            "potential_states_per_layer": [len(ly) for ly in pot["layers"]],
            "potential_total_layer_states": len(layer_rows),
            "u0_initial": int(pot["U"][0][0]),
            "atoms": atom_summaries,
            "derivations": deriv_summaries,
            "potential_table_rows": layer_rows,
        },
    }

    out_p = Path(args.out_json)
    out_p.parent.mkdir(parents=True, exist_ok=True)
    out_p.write_text(json.dumps(out_doc, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(
        f"Worked example built and verified by both checkers: atoms={len(atoms)}, derivs={len(derivs)}, "
        f"layers={out_doc['example']['potential_states_per_layer']}, sha256={out_doc['example']['cert_sha256'][:12]}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
