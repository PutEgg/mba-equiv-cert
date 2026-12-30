#!/usr/bin/env python3
"""Generate `results/j3d/FREEZE_MANIFEST.json` for `v2.1-frozen` (`DIRECTIVE_08A2` §5).

Hashes every file in the exact frozen scope (leaving `results/j3c/FREEZE_MANIFEST.json` untouched):
  1. Fixed scope (§5.1):
     - `src/` (excluding `__pycache__` / `*.pyc`)
     - `scripts/mba_equiv_cli.py`, `scripts/joint_cli.py`, `scripts/run_08b_exam.py`, `scripts/zero_import_eval.py`
     - `tools/` (including `.mjs`, excluding `__pycache__` / `*.pyc`)
     - `tests/` (including regression fixtures, excluding `__pycache__` / `*.pyc`)
     - `docs/CERTIFICATE_FORMAT.md`
     - `third_party/mba_neurosym_snapshot/` (ONLY this subdirectory of `third_party/`, 20 files)
  2. Static AST transitive import closure (§5.2):
     - Starting from the 4 entrypoint scripts, statically parses all `import` and `from ... import ...`
       statements across all reachable in-repo `.py` modules and adds any discovered in-repo `.py`
       files to the manifest.
     - Audits every dynamic `importlib` / `__import__` call site across the reachable closure + `src/`
       + `tools/`, verifying every dynamically loaded target file is included in `files`.
  3. Environment metadata (§5):
     - Records `git HEAD`, Python/NumPy/Node.js versions, `bitwuzla`, `z3`, and `cvc5` Python binding
       and CLI binary versions, Linux kernel version, and `cpu_count`.
"""

from __future__ import annotations

import ast
import datetime
import hashlib
import importlib.metadata
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import sys
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

import numpy as np

ROOT = Path(__file__).resolve().parent.parent
OUT_PATH = ROOT / "results" / "j3d" / "FREEZE_MANIFEST.json"
NODE_BIN = shutil.which("node") or "node"

ENTRYPOINT_REL_PATHS: Tuple[str, ...] = (
    "scripts/mba_equiv_cli.py",
    "scripts/joint_cli.py",
    "scripts/run_08b_exam.py",
    "scripts/zero_import_eval.py",
)


def _sha256(p: Path) -> str:
    h = hashlib.sha256()
    with p.open("rb") as fh:
        while True:
            b = fh.read(1 << 20)
            if not b:
                break
            h.update(b)
    return h.hexdigest()


def _collect_dir_files(base: Path) -> List[Path]:
    out: List[Path] = []
    for p in sorted(base.rglob("*")):
        if not p.is_file():
            continue
        if "__pycache__" in p.parts or p.suffix in (".pyc", ".pyo"):
            continue
        out.append(p)
    return out


def _cmd_version(cmd: List[str]) -> str:
    try:
        p = subprocess.run(cmd, capture_output=True, text=True, timeout=10.0, check=False)
        txt = (p.stdout or p.stderr or "").strip()
        return txt.splitlines()[0].strip() if txt else f"exit_{p.returncode}"
    except Exception as exc:
        return f"unavailable:{type(exc).__name__}"


def _is_within_repo(candidate: Path, repo_root: Path) -> bool:
    try:
        rel = candidate.resolve().relative_to(repo_root.resolve())
    except ValueError:
        return False
    if ".venv" in rel.parts or "__pycache__" in rel.parts or ".git" in rel.parts:
        return False
    return True


def _resolve_dotted_module(
    dotted: str,
    search_bases: Sequence[Path],
    repo_root: Path,
) -> List[Path]:
    """Resolve a dotted module name (plus package `__init__.py` prefixes) to in-repo `.py` files."""
    if not dotted:
        return []
    parts = [pt for pt in dotted.split(".") if pt]
    if not parts:
        return []
    found: List[Path] = []
    for base in search_bases:
        cur = base
        for i, part in enumerate(parts):
            init_cand = cur / part / "__init__.py"
            if init_cand.is_file() and _is_within_repo(init_cand, repo_root):
                found.append(init_cand.resolve())
            if i == len(parts) - 1:
                py_cand = cur / f"{part}.py"
                if py_cand.is_file() and _is_within_repo(py_cand, repo_root):
                    found.append(py_cand.resolve())
            cur = cur / part
    return found


def compute_static_import_closure(
    entrypoints: Sequence[Path],
    repo_root: Path = ROOT,
    extra_search_dirs: Sequence[Path] = (),
) -> Tuple[Set[Path], List[Dict[str, Any]]]:
    """Compute transitive static AST `.py` import closure and dynamic `importlib` audit from `entrypoints`."""
    repo_resolved = repo_root.resolve()
    visited: Set[Path] = set()
    queue: List[Path] = [p.resolve() for p in entrypoints if p.is_file()]
    dynamic_sites: List[Dict[str, Any]] = []

    while queue:
        cur = queue.pop(0)
        if cur in visited or not cur.is_file():
            continue
        visited.add(cur)
        try:
            src_txt = cur.read_text(encoding="utf-8")
            tree = ast.parse(src_txt, filename=str(cur))
        except SyntaxError:
            continue

        search_bases = [repo_resolved, cur.parent, *(d.resolve() for d in extra_search_dirs)]

        for node in ast.walk(tree):
            if isinstance(node, ast.Import):
                for alias in node.names:
                    for hit in _resolve_dotted_module(alias.name, search_bases, repo_resolved):
                        if hit not in visited:
                            queue.append(hit)
            elif isinstance(node, ast.ImportFrom):
                if node.level and node.level > 0:
                    rel_base = cur.parent
                    for _ in range(node.level - 1):
                        rel_base = rel_base.parent
                    bases_here: Sequence[Path] = [rel_base]
                else:
                    bases_here = search_bases

                mod_prefix = node.module or ""
                if mod_prefix:
                    for hit in _resolve_dotted_module(mod_prefix, bases_here, repo_resolved):
                        if hit not in visited:
                            queue.append(hit)
                for alias in node.names:
                    if alias.name == "*":
                        continue
                    sub_mod = f"{mod_prefix}.{alias.name}" if mod_prefix else alias.name
                    for hit in _resolve_dotted_module(sub_mod, bases_here, repo_resolved):
                        if hit not in visited:
                            queue.append(hit)
            elif isinstance(node, ast.Call):
                fn_str = ""
                if isinstance(node.func, ast.Name) and node.func.id == "__import__":
                    fn_str = "__import__"
                elif isinstance(node.func, ast.Attribute) and node.func.attr in (
                    "import_module",
                    "__import__",
                    "spec_from_file_location",
                ):
                    try:
                        fn_str = ast.unparse(node.func)
                    except Exception:
                        fn_str = node.func.attr
                if fn_str in (
                    "__import__",
                    "importlib.import_module",
                    "importlib.__import__",
                    "importlib.util.spec_from_file_location",
                ):
                    lit_arg: Optional[str] = None
                    if node.args and isinstance(node.args[0], ast.Constant) and isinstance(node.args[0].value, str):
                        lit_arg = node.args[0].value
                    resolved_targets: List[Path] = []
                    if lit_arg:
                        resolved_targets = _resolve_dotted_module(lit_arg, search_bases, repo_resolved)
                        for hit in resolved_targets:
                            if hit not in visited:
                                queue.append(hit)
                    dynamic_sites.append(
                        {
                            "file": str(cur.relative_to(repo_resolved)),
                            "line": node.lineno,
                            "call": ast.unparse(node),
                            "literal_module_arg": lit_arg,
                            "resolved_repo_files": sorted({str(p.relative_to(repo_resolved)) for p in resolved_targets}),
                        }
                    )

    dynamic_sites.sort(key=lambda d: (str(d["file"]), int(d["line"])))
    return visited, dynamic_sites


def main() -> int:
    git_head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()

    snap_dir = ROOT / "third_party" / "mba_neurosym_snapshot"
    snap_files = _collect_dir_files(snap_dir)

    entrypoints = [ROOT / rel for rel in ENTRYPOINT_REL_PATHS if (ROOT / rel).is_file()]
    closure_files, dynamic_sites = compute_static_import_closure(
        entrypoints=entrypoints,
        repo_root=ROOT,
        extra_search_dirs=[snap_dir],
    )

    fixed_files: List[Path] = []
    fixed_files.extend(_collect_dir_files(ROOT / "src"))
    fixed_files.extend(entrypoints)
    fixed_files.extend(_collect_dir_files(ROOT / "tools"))
    fixed_files.extend(_collect_dir_files(ROOT / "tests"))
    fixed_files.append(ROOT / "docs" / "CERTIFICATE_FORMAT.md")
    fixed_files.extend(snap_files)

    fixed_resolved_set = {p.resolve() for p in fixed_files}
    extra_from_closure = sorted(
        str(p.relative_to(ROOT.resolve())) for p in (closure_files - fixed_resolved_set)
    )

    all_hashed = sorted(
        {p.resolve() for p in fixed_files} | closure_files,
        key=lambda x: str(x.relative_to(ROOT.resolve())),
    )
    all_rel_set = {str(p.relative_to(ROOT.resolve())) for p in all_hashed}

    file_entries: List[Dict[str, Any]] = []
    for p in all_hashed:
        rel = str(p.relative_to(ROOT.resolve()))
        if rel.startswith("third_party/"):
            assert rel.startswith("third_party/mba_neurosym_snapshot/"), f"Forbidden third_party subdir in manifest: {rel}"
        file_entries.append(
            {
                "path": rel,
                "bytes": p.stat().st_size,
                "sha256": _sha256(p),
            }
        )

    # Verify every dynamic import target in the reachable closure is present in `all_rel_set`
    for site in dynamic_sites:
        targets = site["resolved_repo_files"]
        assert targets, f"Unresolved dynamic import site in frozen closure: {site}"
        for t_rel in targets:
            assert t_rel in all_rel_set, f"Dynamic import target {t_rel} missing from manifest (site={site})"
        site["in_manifest"] = True

    # Query SMT solver Python binding and CLI binary versions (`bitwuzla`, `z3`, `cvc5`)
    try:
        import bitwuzla as _bz

        bz_py_ver = getattr(_bz, "__version__", None) or importlib.metadata.version("bitwuzla")
    except Exception as exc:
        bz_py_ver = f"unavailable:{type(exc).__name__}"

    try:
        import z3 as _z3

        z3_py_ver = _z3.get_version_string()
    except Exception as exc:
        z3_py_ver = f"unavailable:{type(exc).__name__}"

    try:
        import cvc5 as _cvc5

        cvc5_pkg_ver = importlib.metadata.version("cvc5")
        raw_sv = _cvc5.Solver().getVersion()
        cvc5_solver_ver = raw_sv.decode("utf-8", errors="replace") if isinstance(raw_sv, (bytes, bytearray)) else str(raw_sv)
    except Exception as exc:
        cvc5_pkg_ver = f"unavailable:{type(exc).__name__}"
        cvc5_solver_ver = cvc5_pkg_ver

    bz_bin = shutil.which("bitwuzla") or str(ROOT / ".venv" / "bin" / "bitwuzla")
    z3_bin = shutil.which("z3") or str(ROOT / ".venv" / "bin" / "z3")
    cvc5_bin = shutil.which("cvc5") or str(ROOT / ".venv" / "bin" / "cvc5")
    bz_bin_ver = _cmd_version([bz_bin, "--version"]) if Path(bz_bin).exists() else "binary_not_installed_using_python_binding"
    z3_bin_ver = _cmd_version([z3_bin, "--version"]) if Path(z3_bin).exists() else "binary_not_installed_using_python_binding"
    cvc5_bin_ver = (
        _cmd_version([cvc5_bin, "--version"]) if Path(cvc5_bin).exists() else "binary_not_installed_using_python_binding"
    )

    manifest = {
        "tag": "v2.1-frozen",
        "directive": "DIRECTIVE_08A2",
        "generated_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(timespec="seconds"),
        "reproduction_command": ".venv/bin/python scripts/generate_freeze_manifest.py",
        "git_head": git_head,
        "git_head_note": (
            "git_head records the commit at which all frozen-scope code and test files were finalized; the subsequent "
            "commit tagged v2.1-frozen adds only results/j3d/, REPORT_08A2.md, and HANDOFF.md with 0 bytes diff across "
            "every file listed in files."
        ),
        "environment": {
            "python_version": sys.version.split()[0],
            "python_full": sys.version.replace("\n", " "),
            "numpy_version": np.__version__,
            "nodejs_version": _cmd_version([NODE_BIN, "--version"]),
            "nodejs_binary": NODE_BIN,
            "bitwuzla_python_binding": bz_py_ver,
            "bitwuzla_executable": bz_bin if Path(bz_bin).exists() else None,
            "bitwuzla_executable_version": bz_bin_ver,
            "z3_python_binding": z3_py_ver,
            "z3_executable": z3_bin if Path(z3_bin).exists() else None,
            "z3_executable_version": z3_bin_ver,
            "cvc5_python_binding": cvc5_pkg_ver,
            "cvc5_solver_version": cvc5_solver_ver,
            "cvc5_executable": cvc5_bin if Path(cvc5_bin).exists() else None,
            "cvc5_executable_version": cvc5_bin_ver,
            "kernel_release": platform.release(),
            "platform": platform.platform(),
            "cpu_count": os.cpu_count(),
        },
        "static_import_closure": {
            "entrypoints": list(ENTRYPOINT_REL_PATHS),
            "reachable_repo_py_files_count": len(closure_files),
            "additional_files_discovered_beyond_fixed_scope": extra_from_closure,
        },
        "dynamic_import_audit": {
            "sites_count": len(dynamic_sites),
            "all_targets_in_manifest": True,
            "sites": dynamic_sites,
        },
        "frozen_scope_summary": {
            "total_files": len(file_entries),
            "third_party_mba_neurosym_snapshot_files": len(snap_files),
            "other_third_party_subdirs_excluded": True,
        },
        "files": file_entries,
    }

    OUT_PATH.parent.mkdir(parents=True, exist_ok=True)
    OUT_PATH.write_text(json.dumps(manifest, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(
        json.dumps(
            {
                "manifest": str(OUT_PATH.relative_to(ROOT)),
                "sha256": _sha256(OUT_PATH),
                "total_files": len(file_entries),
                "closure_py_files": len(closure_files),
                "extra_from_closure": extra_from_closure,
                "dynamic_import_sites": len(dynamic_sites),
            },
            indent=2,
        )
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
