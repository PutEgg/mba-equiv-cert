#!/usr/bin/env python3
"""Build the local redistributable data-only benchmark directory
(`../mba-equiv-cert-benchmarks`), expression-free Suite C frozen verdict index
(`benchmarks/j2_suite_c_verdicts_redacted.jsonl.gz`), and summary JSON
(`results/d06/d06b_sec2_1_subset_manifest.json`).

License policy (DIRECTIVE_06B §2.1 items 1–3, verified against primary upstream repositories
and `third_party/CoBRA/THIRD_PARTY_LICENSES`):
  - Included ONLY when an unbroken open-source license chain exists back to the original
    dataset creator (`mit/`, `lgpl-2.1/`, `gpl-3.0/`, `agpl-3.0/`), with full license text
    placed in each directory and simplifier outputs placed alongside their source dataset.
  - Excluded whenever the original creator's repository lacks a LICENSE file or stems from a
    commercial binary (`MBA-Blast-64bit`, `Official-SaMBA-ASIA26`, `NeuReduce`,
    `QSynth-TigressEA`, `Syntia-USENIX`, `GAMBA-Flatten` in Suite A; `cobra_oses_all`,
    `real_cobra_obfuscatorx`, `real_samba_tigress_c`, `qsynth_ea_full` in Suite B).
"""

from __future__ import annotations

import argparse
import datetime
import getpass
import gzip
import hashlib
import json
from pathlib import Path
import shutil
import socket
import subprocess
import sys
import tempfile
import time
from typing import Any, Dict, List, Tuple

ROOT = Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from scripts.upstream_repos import UPSTREAM_REPOS_ALL

SUITE_A_ALLOWED: Dict[str, Dict[str, str]] = {
    "MBA-Obf-NonPoly": {
        "lic_dir": "mit",
        "spdx": "MIT",
        "repo_url": UPSTREAM_REPOS_ALL["MBA-Obfuscator"]["url"],
        "commit": UPSTREAM_REPOS_ALL["MBA-Obfuscator"]["commit"],
        "evidence": "MBA-Obfuscator/LICENSE (MIT, original creator)",
    },
    "MBA-Obf-Poly": {
        "lic_dir": "mit",
        "spdx": "MIT",
        "repo_url": UPSTREAM_REPOS_ALL["MBA-Obfuscator"]["url"],
        "commit": UPSTREAM_REPOS_ALL["MBA-Obfuscator"]["commit"],
        "evidence": "MBA-Obfuscator/LICENSE (MIT, original creator)",
    },
    "GAMBA-Nonlinear": {
        "lic_dir": "gpl-3.0",
        "spdx": "GPL-3.0-only",
        "repo_url": UPSTREAM_REPOS_ALL["GAMBA"]["url"],
        "commit": UPSTREAM_REPOS_ALL["GAMBA"]["commit"],
        "evidence": "Derived from MBA-Obfuscator (MIT) with fixes redistributed under GAMBA/LICENSE (GPL-3.0-only)",
    },
    "PLDI-NonPoly": {
        "lic_dir": "gpl-3.0",
        "spdx": "GPL-3.0-or-later",
        "repo_url": UPSTREAM_REPOS_ALL["MBA-Solver"]["url"],
        "commit": UPSTREAM_REPOS_ALL["MBA-Solver"]["commit"],
        "evidence": "MBA-Solver/license (GNU GPL v3 or later, original creator)",
    },
    "PLDI-Poly": {
        "lic_dir": "gpl-3.0",
        "spdx": "GPL-3.0-or-later",
        "repo_url": UPSTREAM_REPOS_ALL["MBA-Solver"]["url"],
        "commit": UPSTREAM_REPOS_ALL["MBA-Solver"]["commit"],
        "evidence": "MBA-Solver/license (GNU GPL v3 or later, original creator)",
    },
    "LOKI-HardTail": {
        "lic_dir": "agpl-3.0",
        "spdx": "AGPL-3.0-only",
        "repo_url": UPSTREAM_REPOS_ALL["loki"]["url"],
        "commit": UPSTREAM_REPOS_ALL["loki"]["commit"],
        "evidence": "RUB-SysSec/loki/LICENSE (GNU AGPL v3, original creator)",
    },
}

SUITE_A_EXCLUDED: Dict[str, str] = {
    "MBA-Blast-64bit": f"{UPSTREAM_REPOS_ALL['MBA-Blast']['slug']} has no LICENSE file (CoBRA THIRD_PARTY_LICENSES L27, L92-94)",
    "Official-SaMBA-ASIA26": f"{UPSTREAM_REPOS_ALL['SaMBA']['slug']} has no LICENSE file",
    "NeuReduce": "Original repository fvrmatteo/NeuReduce has no LICENSE file (CoBRA THIRD_PARTY_LICENSES L30, L100-102)",
    "QSynth-TigressEA": "Original repository werew/qsynth-artifacts has no LICENSE file (CoBRA THIRD_PARTY_LICENSES L33, L126-127)",
    "Syntia-USENIX": "Sourced via MBA-Flatten (GAMBA README L134), which has no LICENSE file (CoBRA THIRD_PARTY_LICENSES L32, L135-136)",
    "GAMBA-Flatten": "Sourced via MBA-Flatten (GAMBA README L135), which has no LICENSE file (CoBRA THIRD_PARTY_LICENSES L34, L135-136)",
}

SUITE_B_ALLOWED: Dict[str, Dict[str, str]] = {
    "greysynth_xyntia_b2_combined": {
        "lic_dir": "lgpl-2.1",
        "spdx": "LGPL-2.1-only",
        "repo_url": UPSTREAM_REPOS_ALL["greysynth"]["url"],
        "commit": UPSTREAM_REPOS_ALL["greysynth"]["commit"],
        "evidence": "binsec/greysynth & binsec/xyntia LICENSE (LGPL-2.1, CEA/BINSEC original creator)",
    },
    "simplifier_bools_with_consts": {
        "lic_dir": "gpl-3.0",
        "spdx": "GPL-3.0-only",
        "repo_url": UPSTREAM_REPOS_ALL["Simplifier"]["url"],
        "commit": UPSTREAM_REPOS_ALL["Simplifier"]["commit"],
        "evidence": "mazeworks-security/Simplifier/LICENSE.txt (GPL-3.0-only, original creator)",
    },
    "simplifier_permutation64": {
        "lic_dir": "gpl-3.0",
        "spdx": "GPL-3.0-only",
        "repo_url": UPSTREAM_REPOS_ALL["Simplifier"]["url"],
        "commit": UPSTREAM_REPOS_ALL["Simplifier"]["commit"],
        "evidence": "mazeworks-security/Simplifier/LICENSE.txt (GPL-3.0-only, original creator)",
    },
    "simplifier_msimba": {
        "lic_dir": "gpl-3.0",
        "spdx": "GPL-3.0-only",
        "repo_url": UPSTREAM_REPOS_ALL["Simplifier"]["url"],
        "commit": UPSTREAM_REPOS_ALL["Simplifier"]["commit"],
        "evidence": "mazeworks-security/Simplifier/LICENSE.txt & MSiMBA/LICENSE.txt (GPL-3.0-only, derived from MSiMBA/SiMBA/MBA-Obfuscator)",
    },
    "simplifier_univariate64": {
        "lic_dir": "gpl-3.0",
        "spdx": "GPL-3.0-only",
        "repo_url": UPSTREAM_REPOS_ALL["Simplifier"]["url"],
        "commit": UPSTREAM_REPOS_ALL["Simplifier"]["commit"],
        "evidence": "mazeworks-security/Simplifier/LICENSE.txt (GPL-3.0-only, original creator)",
    },
    "simplifier_multivariate64": {
        "lic_dir": "gpl-3.0",
        "spdx": "GPL-3.0-only",
        "repo_url": UPSTREAM_REPOS_ALL["Simplifier"]["url"],
        "commit": UPSTREAM_REPOS_ALL["Simplifier"]["commit"],
        "evidence": "mazeworks-security/Simplifier/LICENSE.txt (GPL-3.0-only, original creator)",
    },
}

SUITE_B_EXCLUDED: Dict[str, str] = {
    "cobra_oses_all": "fvrmatteo/oracle-synthesis-meets-equality-saturation has no LICENSE file (CoBRA THIRD_PARTY_LICENSES L35, L143-144)",
    "real_cobra_obfuscatorx": "Expressions extracted from commercial binary, license unknown (CoBRA THIRD_PARTY_LICENSES L36, L150)",
    "real_samba_tigress_c": f"{UPSTREAM_REPOS_ALL['SaMBA']['slug']} has no LICENSE file",
    "qsynth_ea_full": "Original repository werew/qsynth-artifacts has no LICENSE file (CoBRA THIRD_PARTY_LICENSES L33, L126-127)",
}


def _sha256_file(p: Path) -> str:
    h = hashlib.sha256()
    with p.open("rb") as f:
        while True:
            b = f.read(1 << 20)
            if not b:
                break
            h.update(b)
    return h.hexdigest()


def _pct(num: int, den: int) -> float:
    return round(100.0 * num / den, 2) if den > 0 else 0.0


def main() -> int:
    ap = argparse.ArgumentParser(description="Build local redistributable benchmark data directory.")
    ap.add_argument(
        "--out-bench-dir",
        type=str,
        default=str(ROOT.parent / "mba-equiv-cert-benchmarks"),
    )
    ap.add_argument(
        "--track2-root",
        type=str,
        default=str(ROOT.parent / "mba_neurosym_lab"),
    )
    ap.add_argument(
        "--cache-dir",
        type=str,
        default=str(ROOT.parent / "external_corpora_cache"),
    )
    ap.add_argument(
        "--out-suite-c-gz",
        type=str,
        default=str(ROOT / "benchmarks" / "j2_suite_c_verdicts_redacted.jsonl.gz"),
    )
    ap.add_argument(
        "--out-summary-json",
        type=str,
        default=str(ROOT / "results" / "d06" / "d06b_sec2_1_subset_manifest.json"),
    )
    args = ap.parse_args()

    t0 = time.perf_counter()
    bench_dir = Path(args.out_bench_dir).resolve()
    t2_root = Path(args.track2_root).resolve()
    cache_dir = Path(args.cache_dir).resolve()

    head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    dirty = bool(subprocess.check_output(["git", "status", "--porcelain"], cwd=ROOT, text=True).strip())

    # Update LOKI commit dynamically if present in cache_dir
    loki_dir = cache_dir / "loki"
    if loki_dir.exists():
        SUITE_A_ALLOWED["LOKI-HardTail"]["commit"] = subprocess.check_output(
            ["git", "-C", str(loki_dir), "rev-parse", "HEAD"], text=True
        ).strip()

    if bench_dir.exists():
        shutil.rmtree(bench_dir)
    for sub in ("mit", "lgpl-2.1", "gpl-3.0", "agpl-3.0"):
        (bench_dir / sub).mkdir(parents=True, exist_ok=True)

    # Copy full verbatim license texts into each directory
    shutil.copy2(cache_dir / "MBA-Obfuscator" / "LICENSE", bench_dir / "mit" / "LICENSE")
    shutil.copy2(Path("/usr/share/common-licenses/LGPL-2.1"), bench_dir / "lgpl-2.1" / "LICENSE")
    shutil.copy2(cache_dir / "GAMBA" / "LICENSE", bench_dir / "gpl-3.0" / "LICENSE")
    shutil.copy2(cache_dir / "loki" / "LICENSE", bench_dir / "agpl-3.0" / "LICENSE")

    # 1. Index raw Suite A expressions by qid
    dep_exprs: Dict[str, Tuple[str, str, int]] = {}
    with (t2_root / "results" / "deploy_queries_v1_split_global.jsonl").open(encoding="utf-8") as f:
        for ln in f:
            r = json.loads(ln)
            dep_exprs[r["qid"]] = (r["obf"], r["out"], int(r.get("width", 64)))

    # 2. Index raw Suite B expressions by qid for allowed hardsets
    hs_exprs: Dict[str, Tuple[str, str, int]] = {}
    for ds_name in SUITE_B_ALLOWED:
        hp = t2_root / "results" / "hardsets_v1" / f"{ds_name}.jsonl"
        with hp.open(encoding="utf-8") as f:
            for ln in f:
                r = json.loads(ln)
                if r.get("status") == "ok" and r.get("out_parseable"):
                    hs_exprs[r["qid"]] = (r["obf"], r["out"], int(r.get("width", 64)))

    # 3. Export Suite A allowed deduplicated rows grouped by dataset
    sa_by_ds: Dict[str, List[Dict[str, Any]]] = {k: [] for k in SUITE_A_ALLOWED}
    with (ROOT / "results" / "j2" / "j2_suite_a.jsonl").open(encoding="utf-8") as f:
        for ln in f:
            r = json.loads(ln)
            if not (r.get("in_dedup") and r.get("simplifier_status") == "ok"):
                continue
            ds = r["dataset"]
            if ds not in SUITE_A_ALLOWED:
                continue
            obf_s, out_s, w = dep_exprs[r["qid"]]
            sa_by_ds[ds].append(
                {
                    "qid": r["qid"],
                    "suite": "suite_a",
                    "dataset": ds,
                    "row_idx": r["row_idx"],
                    "tool": r["tool"],
                    "width": w,
                    "obf": obf_s,
                    "out": out_s,
                    "j2_verdict": r["verdict"],
                    "j2_j1_certified_nosmt": bool(r["j1_certified_nosmt"]),
                    "j2_j1_total_nosmt": bool(r["j1_total_nosmt"]),
                    "j2_stage": r["stage"],
                    "j2_cert_type": r["cert_type"],
                    "j2_ms": r["ms"],
                }
            )

    # 4. Export Suite B allowed rows grouped by dataset
    sb_by_ds: Dict[str, List[Dict[str, Any]]] = {k: [] for k in SUITE_B_ALLOWED}
    with (ROOT / "results" / "j2" / "j2_suite_b.jsonl").open(encoding="utf-8") as f:
        for ln in f:
            r = json.loads(ln)
            ds = r["dataset"]
            if ds not in SUITE_B_ALLOWED:
                continue
            obf_s, out_s, w = hs_exprs[r["qid"]]
            sb_by_ds[ds].append(
                {
                    "qid": r["qid"],
                    "suite": "suite_b",
                    "dataset": ds,
                    "row_idx": r["row_idx"],
                    "tool": r["tool"],
                    "width": w,
                    "out_differs_from_obf": bool(r["out_differs_from_obf"]),
                    "obf": obf_s,
                    "out": out_s,
                    "j2_verdict": r["verdict"],
                    "j2_j1_certified_nosmt": bool(r["j1_certified_nosmt"]),
                    "j2_j1_total_nosmt": bool(r["j1_total_nosmt"]),
                    "j2_stage": r["stage"],
                    "j2_cert_type": r["cert_type"],
                    "j2_ms": r["ms"],
                }
            )

    manifest_files: List[Dict[str, Any]] = []
    sa_tot = sa_cert = sa_tot_nosmt = 0
    sb1_tot = sb1_cert = sb1_tot_nosmt = 0
    sb2_tot = sb2_cert = sb2_tot_nosmt = 0

    for ds, meta in sorted(SUITE_A_ALLOWED.items()):
        rows = sa_by_ds[ds]
        rel_fn = f"{meta['lic_dir']}/suite_a_{ds}.jsonl"
        out_p = bench_dir / rel_fn
        with out_p.open("w", encoding="utf-8") as wf:
            for item in rows:
                wf.write(json.dumps(item, ensure_ascii=False) + "\n")
        c_cnt = sum(1 for x in rows if x["j2_j1_certified_nosmt"])
        t_cnt = sum(1 for x in rows if x["j2_j1_total_nosmt"])
        sa_tot += len(rows)
        sa_cert += c_cnt
        sa_tot_nosmt += t_cnt
        manifest_files.append(
            {
                "suite": "suite_a",
                "dataset": ds,
                "license_dir": meta["lic_dir"],
                "spdx": meta["spdx"],
                "upstream_repo": meta["repo_url"],
                "upstream_commit": meta["commit"],
                "license_evidence": meta["evidence"],
                "relative_file": rel_fn,
                "sha256": _sha256_file(out_p),
                "n_rows": len(rows),
                "j2_certified_proved": c_cnt,
                "j2_certified_pct": _pct(c_cnt, len(rows)),
                "j2_total_nosmt_proved": t_cnt,
                "j2_total_nosmt_pct": _pct(t_cnt, len(rows)),
            }
        )

    for ds, meta in sorted(SUITE_B_ALLOWED.items()):
        rows = sb_by_ds[ds]
        rel_fn = f"{meta['lic_dir']}/suite_b_{ds}.jsonl"
        out_p = bench_dir / rel_fn
        with out_p.open("w", encoding="utf-8") as wf:
            for item in rows:
                wf.write(json.dumps(item, ensure_ascii=False) + "\n")
        c_cnt = sum(1 for x in rows if x["j2_j1_certified_nosmt"])
        t_cnt = sum(1 for x in rows if x["j2_j1_total_nosmt"])
        rows_b2 = [x for x in rows if x["out_differs_from_obf"]]
        c_b2 = sum(1 for x in rows_b2 if x["j2_j1_certified_nosmt"])
        t_b2 = sum(1 for x in rows_b2 if x["j2_j1_total_nosmt"])
        sb1_tot += len(rows)
        sb1_cert += c_cnt
        sb1_tot_nosmt += t_cnt
        sb2_tot += len(rows_b2)
        sb2_cert += c_b2
        sb2_tot_nosmt += t_b2
        manifest_files.append(
            {
                "suite": "suite_b",
                "dataset": ds,
                "license_dir": meta["lic_dir"],
                "spdx": meta["spdx"],
                "upstream_repo": meta["repo_url"],
                "upstream_commit": meta["commit"],
                "license_evidence": meta["evidence"],
                "relative_file": rel_fn,
                "sha256": _sha256_file(out_p),
                "n_rows": len(rows),
                "j2_certified_proved": c_cnt,
                "j2_certified_pct": _pct(c_cnt, len(rows)),
                "j2_total_nosmt_proved": t_cnt,
                "j2_total_nosmt_pct": _pct(t_cnt, len(rows)),
                "b2_nontrivial_rows": len(rows_b2),
                "b2_j2_certified_proved": c_b2,
                "b2_j2_certified_pct": _pct(c_b2, len(rows_b2)),
                "b2_j2_total_nosmt_proved": t_b2,
                "b2_j2_total_nosmt_pct": _pct(t_b2, len(rows_b2)),
            }
        )

    agg_summary = {
        "suite_a_redistributable": {
            "included_datasets_count": len(SUITE_A_ALLOWED),
            "excluded_datasets_count": len(SUITE_A_EXCLUDED),
            "n_rows": sa_tot,
            "full_j2_suite_a_rows": 11926,
            "j2_certified_proved": sa_cert,
            "j2_certified_pct": _pct(sa_cert, sa_tot),
            "j2_total_nosmt_proved": sa_tot_nosmt,
            "j2_total_nosmt_pct": _pct(sa_tot_nosmt, sa_tot),
        },
        "suite_b1_redistributable": {
            "included_datasets_count": len(SUITE_B_ALLOWED),
            "excluded_datasets_count": len(SUITE_B_EXCLUDED),
            "n_rows": sb1_tot,
            "full_j2_suite_b1_rows": 12011,
            "j2_certified_proved": sb1_cert,
            "j2_certified_pct": _pct(sb1_cert, sb1_tot),
            "j2_total_nosmt_proved": sb1_tot_nosmt,
            "j2_total_nosmt_pct": _pct(sb1_tot_nosmt, sb1_tot),
        },
        "suite_b2_redistributable": {
            "n_rows": sb2_tot,
            "full_j2_suite_b2_rows": 11420,
            "j2_certified_proved": sb2_cert,
            "j2_certified_pct": _pct(sb2_cert, sb2_tot),
            "j2_total_nosmt_proved": sb2_tot_nosmt,
            "j2_total_nosmt_pct": _pct(sb2_tot_nosmt, sb2_tot),
        },
        "combined_redistributable_rows": sa_tot + sb1_tot,
    }

    bench_manifest = {
        "name": "mba-equiv-cert-benchmarks",
        "description": "Data-only redistributable subset of Suites A and B with unbroken origin open-source licenses (zero code).",
        "generated_from_git_head": head,
        "license_directories": {
            "mit": {"license_file": "mit/LICENSE", "sha256": _sha256_file(bench_dir / "mit" / "LICENSE")},
            "lgpl-2.1": {"license_file": "lgpl-2.1/LICENSE", "sha256": _sha256_file(bench_dir / "lgpl-2.1" / "LICENSE")},
            "gpl-3.0": {"license_file": "gpl-3.0/LICENSE", "sha256": _sha256_file(bench_dir / "gpl-3.0" / "LICENSE")},
            "agpl-3.0": {"license_file": "agpl-3.0/LICENSE", "sha256": _sha256_file(bench_dir / "agpl-3.0" / "LICENSE")},
        },
        "aggregates": agg_summary,
        "included_files": manifest_files,
        "excluded_datasets": {
            "suite_a": SUITE_A_EXCLUDED,
            "suite_b": SUITE_B_EXCLUDED,
        },
    }
    (bench_dir / "MANIFEST.json").write_text(
        json.dumps(bench_manifest, indent=2, ensure_ascii=False) + "\n", encoding="utf-8"
    )
    (bench_dir / "README.md").write_text(
        "# mba-equiv-cert-benchmarks\n\n"
        "Data-only redistributable benchmark subset accompanying `mba-equiv-cert` "
        "(`https://github.com/PutEgg/mba-equiv-cert`).\n\n"
        "This repository contains expression pairs from Suites A and B whose upstream sources carry an "
        "unbroken original-creator open-source license chain (`mit/`, `lgpl-2.1/`, `gpl-3.0/`, `agpl-3.0/`), with "
        "zero executable code.\n\n"
        "## Licensing\n\n"
        "- **Dataset subdirectories (`mit/`, `lgpl-2.1/`, `gpl-3.0/`, `agpl-3.0/`)**: Each subdirectory retains its "
        "verbatim upstream license (`<subdir>/LICENSE`) and upstream provenance recorded in `MANIFEST.json`. No "
        "blanket MIT license is applied over the dataset directories.\n"
        "- **Project-authored metadata (`MANIFEST.json`, `README.md`, `.gitignore`, and `.gitattributes`)**: "
        "Copyright (c) 2026 He-Yu Zhang, distributed under the MIT License.\n\n"
        "## Summary\n\n"
        f"- Suite A redistributable subset (`6/12` datasets): `{sa_cert}/{sa_tot}` (`{_pct(sa_cert, sa_tot)}%`) Certified.\n"
        f"- Suite B1 redistributable subset (`6/10` datasets): `{sb1_cert}/{sb1_tot}` (`{_pct(sb1_cert, sb1_tot)}%`) Certified "
        f"(Suite B2 `out != obf`: `{sb2_cert}/{sb2_tot}` = `{_pct(sb2_cert, sb2_tot)}%`).\n",
        encoding="utf-8",
    )
    (bench_dir / ".gitignore").write_text("__pycache__/\n*.py[cod]\n.DS_Store\n", encoding="utf-8")
    (bench_dir / ".gitattributes").write_text("* -text\n", encoding="utf-8")

    # Mandatory hygiene, placeholder, bytecode, and `git init && git add -A` self-check on bench_dir
    cur_user = getpass.getuser().encode("utf-8")
    cur_host = socket.gethostname().encode("utf-8")
    bench_total_files = 0
    bench_total_bytes = 0
    for bp in sorted(bench_dir.rglob("*")):
        if bp.is_dir():
            if bp.name == "__pycache__":
                raise RuntimeError(f"__pycache__ found in {bench_dir}")
            continue
        bench_total_files += 1
        raw_b = bp.read_bytes()
        bench_total_bytes += len(raw_b)
        if bp.suffix in (".pyc", ".pyo"):
            raise RuntimeError(f"Bytecode file found in {bench_dir}: {bp}")
        if (b"USER_" + b"TO") in raw_b:
            raise RuntimeError(f"Unfilled placeholder found in {bp}")
        for b_bad in (cur_user, cur_host, b"/" + b"home/", b"/" + b"Users/", b".gem" + b"ini/"):
            if b_bad and b_bad in raw_b:
                raise RuntimeError(f"PII or local path ({b_bad!r}) found in {bp}")

    with tempfile.TemporaryDirectory(prefix="bench_git_add_check_") as tmp_s:
        tmp_git = Path(tmp_s) / "bench_repo"
        shutil.copytree(bench_dir, tmp_git)
        subprocess.check_call(["git", "init", "-q"], cwd=str(tmp_git))
        subprocess.check_call(["git", "add", "-A"], cwd=str(tmp_git))
        raw_ls = subprocess.check_output(["git", "ls-files", "-z"], cwd=str(tmp_git))
        tracked_rel = [x.decode("utf-8") for x in raw_ls.split(b"\x00") if x]
        tracked_files = len(tracked_rel)
        tracked_bytes = sum((tmp_git / rp).stat().st_size for rp in tracked_rel)
        if tracked_files != bench_total_files or tracked_bytes != bench_total_bytes:
            raise RuntimeError(
                f"git add -A mismatch on {bench_dir.name}: tracked=({tracked_files}, {tracked_bytes}) "
                f"vs disk=({bench_total_files}, {bench_total_bytes})"
            )

    # 5. Write expression-free redacted Suite C verdict index for clean-copy Suite C reproduction
    sc_gz_p = Path(args.out_suite_c_gz)
    sc_gz_p.parent.mkdir(parents=True, exist_ok=True)
    sc_cnt = 0
    with (ROOT / "results" / "j2" / "j2_suite_c.jsonl").open(encoding="utf-8") as fin, sc_gz_p.open(
        "wb"
    ) as raw_f, gzip.GzipFile(filename="", mode="wb", fileobj=raw_f, compresslevel=9, mtime=0) as gzf:
        for ln in fin:
            r = json.loads(ln)
            sc_cnt += 1
            gzf.write(
                (
                    json.dumps(
                        {
                            "qid": r["qid"],
                            "dataset_id": r["dataset_id"],
                            "row_idx": r["row_idx"],
                            "row_class": r["row_class"],
                            "verdict": r["verdict"],
                            "j1_certified_nosmt": bool(r["j1_certified_nosmt"]),
                            "j1_total_nosmt": bool(r["j1_total_nosmt"]),
                            "stage": r["stage"],
                            "ms": r["ms"],
                        },
                        separators=(",", ":"),
                    )
                    + "\n"
                ).encode("utf-8")
            )

    repo_summary = {
        "section": "DIRECTIVE_06B_Section_2_1_Redistributable_Subset_Manifest",
        "provenance": {
            "git_head": head,
            "git_dirty": dirty,
            "elapsed_s": round(time.perf_counter() - t0, 2),
            "generated_at_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(timespec="seconds"),
        },
        "bench_data_dir_name": bench_dir.name,
        "bench_total_files": bench_total_files,
        "bench_total_bytes": bench_total_bytes,
        "bench_git_tracked_files": tracked_files,
        "bench_git_tracked_bytes": tracked_bytes,
        "bench_manifest_sha256": _sha256_file(bench_dir / "MANIFEST.json"),
        "suite_c_redacted_verdicts_gz": "benchmarks/j2_suite_c_verdicts_redacted.jsonl.gz",
        "suite_c_redacted_verdicts_rows": sc_cnt,
        "suite_c_redacted_verdicts_sha256": _sha256_file(sc_gz_p),
        "aggregates": agg_summary,
        "included_files": manifest_files,
        "excluded_datasets": {
            "suite_a": SUITE_A_EXCLUDED,
            "suite_b": SUITE_B_EXCLUDED,
        },
    }
    out_sum_p = Path(args.out_summary_json)
    out_sum_p.parent.mkdir(parents=True, exist_ok=True)
    out_sum_p.write_text(json.dumps(repo_summary, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")

    print(
        f"Built {bench_dir.name}: Suite A={sa_cert}/{sa_tot} ({_pct(sa_cert, sa_tot)}%), "
        f"Suite B1={sb1_cert}/{sb1_tot} ({_pct(sb1_cert, sb1_tot)}%), "
        f"Suite B2={sb2_cert}/{sb2_tot} ({_pct(sb2_cert, sb2_tot)}%), Suite C index={sc_cnt} rows"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
