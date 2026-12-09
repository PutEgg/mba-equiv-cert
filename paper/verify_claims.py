#!/usr/bin/env python3
"""Verify `paper/claims.json`, generated tables, `paper/OUTLINE.md`, and `paper/main.tex`.

Checks performed:
1. `paper/generate_tables.py --check` passes (zero drift between result JSONs, `.tex` tables, and `claims.json`).
2. Every entry in `paper/claims.json` resolves against its on-disk JSON file(s) to the exact recorded `value` and `git_commit`.
3. Every `[claim: <id>]` annotation in `paper/main.tex` and `paper/OUTLINE.md`:
   - references a valid `claim_id` in `paper/claims.json`;
   - has its `formatted` value appearing verbatim on the same line;
   - has a `generating_command` referencing an on-disk Python script that ships in the exported package
     (never a development-only script excluded from export).
4. Structural LaTeX & BibTeX lint on `paper/main.tex` and `paper/tables/*.tex`:
   - Pure ASCII characters only;
   - Zero `\\resizebox` commands;
   - Balanced `\\begin{...}` / `\\end{...}` environments and balanced `{` / `}`;
   - Every `\\input{...}` file exists;
   - Every `\\cite{...}` key exists in `paper/references.bib`;
   - Every `\\ref{...}` matches a `\\label{...}` across `main.tex` + `tables/*.tex`.
5. Title consistency and disclosure lint:
   - Single-source paper title consistency across `paper/main.tex`, `README.md`, and `CITATION.cff`;
   - Exact verbatim three-sentence `Use of AI tools.` disclosure present in `paper/main.tex`.
"""
from __future__ import annotations

import json
from pathlib import Path
import re
import sys
from typing import Any, Dict, List, Set, Tuple

ROOT = Path(__file__).resolve().parent.parent
PAPER_DIR = ROOT / "paper"

sys.path.insert(0, str(PAPER_DIR))
from generate_tables import _doc_git_commit, generate_all, resolve_pointer  # noqa: E402

REPO_ONLY_SCRIPTS: Set[str] = {
    "scripts/export_cleanroom_log.py",
    "scripts/export_release_candidate.py",
    "scripts/generate_d06b_details.py",
    "scripts/make_arxiv_source.py",
    "scripts/make_report.py",
    "scripts/make_s0_handoff_table.py",
    "scripts/make_s1_handoff_table.py",
    "scripts/populate_manifest_licenses.py",
    "scripts/prepare_third_party.py",
    "scripts/run_exploratory_s2.py",
    "scripts/run_holte_carry_diag.py",
    "scripts/run_s1_dev_calibration.py",
    "scripts/run_s1_small_width.py",
    "scripts/run_s1_w64_and_smt_diff.py",
}

EXPECTED_AI_DISCLOSURE = (
    "\\paragraph{Use of AI tools.}\n"
    "The author conceived and directed this project, made the decisions on its scope, evaluation and release, "
    "and takes full responsibility for the content. AI coding and writing assistants were used to implement "
    "and test the software, run the experiments and draft the text. All numbers in this paper are generated from "
    "logged results by scripts in the accompanying repository."
)


def verify_claims_ledger(claims_doc: Dict[str, Any]) -> List[str]:
    errors: List[str] = []
    claims = claims_doc.get("claims", {})
    if not claims:
        return ["paper/claims.json contains 0 claims"]

    cache: Dict[str, Any] = {}

    def get_doc(rel: str) -> Any:
        if rel not in cache:
            p = ROOT / rel
            if not p.exists():
                raise FileNotFoundError(f"Missing result_file: {rel}")
            cache[rel] = json.loads(p.read_text(encoding="utf-8"))
        return cache[rel]

    for cid, entry in claims.items():
        deriv = entry.get("derivation")
        if deriv == "direct_pointer":
            rf = entry["result_file"]
            ptr = entry["json_pointer"]
            d = get_doc(rf)
            actual = resolve_pointer(d, ptr)
            if actual != entry["value"]:
                errors.append(f"Claim {cid}: value mismatch ({actual!r} != {entry['value']!r})")
            actual_commit = _doc_git_commit(d, rf)
            if actual_commit != entry["git_commit"]:
                errors.append(f"Claim {cid}: git_commit mismatch ({actual_commit} != {entry['git_commit']})")
        elif deriv == "sum_of_pointers":
            total = 0
            commits: List[str] = []
            for src in entry.get("source_pointers", []):
                d = get_doc(src["result_file"])
                v = resolve_pointer(d["provenance"] if False else d, src["json_pointer"])
                if v != src["value"]:
                    errors.append(f"Claim {cid} sub-pointer {src['json_pointer']}: {v!r} != {src['value']!r}")
                total += v
                c = _doc_git_commit(d, src["result_file"])
                if c not in commits:
                    commits.append(c)
            if total != entry["value"]:
                errors.append(f"Claim {cid}: sum mismatch ({total!r} != {entry['value']!r})")
            if ",".join(commits) != entry["git_commit"]:
                errors.append(f"Claim {cid}: sum git_commit mismatch")
        else:
            errors.append(f"Claim {cid}: unknown derivation {deriv!r}")
    return errors


def _check_exported_generator_script(cid: str, entry: Dict[str, Any], doc_name: str, lineno: int) -> List[str]:
    errs: List[str] = []
    if entry.get("repo_only_generator"):
        errs.append(f"{doc_name}:{lineno}: cited claim {cid!r} is marked repo_only_generator")
        return errs
    cmd = str(entry.get("generating_command", ""))
    scripts_found = re.findall(r"\b((?:scripts|paper|tools)/[A-Za-z0-9_./-]+\.py)\b", cmd)
    if not scripts_found:
        errs.append(
            f"{doc_name}:{lineno}: cited claim {cid!r} generating_command {cmd!r} does not name an exported .py script"
        )
        return errs
    for rel_s in scripts_found:
        if rel_s in REPO_ONLY_SCRIPTS:
            errs.append(
                f"{doc_name}:{lineno}: cited claim {cid!r} uses development-only script {rel_s!r} excluded from export"
            )
        elif not (ROOT / rel_s).exists():
            errs.append(
                f"{doc_name}:{lineno}: cited claim {cid!r} references missing script {rel_s!r} in generating_command"
            )
    return errs


def verify_inline_claim_annotations(
    claims: Dict[str, Dict[str, Any]], doc_path: Path, *, require_nonzero: bool = True
) -> Tuple[int, List[str]]:
    errors: List[str] = []
    tag_count = 0
    lines = doc_path.read_text(encoding="utf-8").splitlines()
    for lineno, line in enumerate(lines, 1):
        for m in re.finditer(r"\[claim:\s*([A-Za-z0-9_]+)\]", line):
            tag_count += 1
            cid = m.group(1)
            if cid not in claims:
                errors.append(f"{doc_path.name}:{lineno}: unknown claim_id {cid!r}")
                continue
            fmt = str(claims[cid]["formatted"])
            if fmt not in line:
                errors.append(
                    f"{doc_path.name}:{lineno}: claim {cid!r} formatted value {fmt!r} not found on line:\n    {line}"
                )
            errors.extend(_check_exported_generator_script(cid, claims[cid], doc_path.name, lineno))
    if require_nonzero and tag_count == 0:
        errors.append(f"{doc_path.name}: zero [claim: ...] annotations found")
    return tag_count, errors


def lint_latex_and_hygiene() -> List[str]:
    errors: List[str] = []
    main_tex = PAPER_DIR / "main.tex"
    bib_path = PAPER_DIR / "references.bib"
    tex_files = [main_tex] + sorted((PAPER_DIR / "tables").glob("*.tex"))

    # 1. Pure ASCII check and no \resizebox on all `.tex` files
    for tf in tex_files:
        txt = tf.read_text(encoding="utf-8")
        for lineno, ln in enumerate(txt.splitlines(), 1):
            check_ln = "" if ln.lstrip().startswith("%") else ln
            if "\\resizebox" in check_ln:
                errors.append(f"{tf.name}:{lineno}: forbidden \\resizebox in single-column layout")
            for ch in check_ln:
                if ord(ch) > 127:
                    errors.append(f"{tf.name}:{lineno}: non-ASCII char {ch!r} (U+{ord(ch):04X}) in LaTeX body")
                    break

    # 2. Balanced environments & braces, labels, refs, inputs, and cites
    bib_txt = bib_path.read_text(encoding="utf-8")
    bib_keys: Set[str] = set(re.findall(r"@\w+\{\s*([^,\s]+)\s*,", bib_txt))
    labels: Set[str] = set()
    refs: List[Tuple[str, int, str]] = []

    for tf in tex_files:
        raw_lines = tf.read_text(encoding="utf-8").splitlines()
        stripped_lines: List[str] = []
        for ln in raw_lines:
            m = re.search(r"(?<!\\)%", ln)
            stripped_lines.append(ln[: m.start()] if m else ln)
        body = "\n".join(stripped_lines)

        clean_braces = body.replace("\\{", "").replace("\\}", "")
        depth = 0
        for ch in clean_braces:
            if ch == "{":
                depth += 1
            elif ch == "}":
                depth -= 1
                if depth < 0:
                    errors.append(f"{tf.name}: unmatched closing brace `}}`")
                    break
        if depth != 0:
            errors.append(f"{tf.name}: unbalanced braces (net depth={depth})")

        env_stack: List[Tuple[str, int]] = []
        for lineno, ln in enumerate(stripped_lines, 1):
            for em in re.finditer(r"\\(begin|end)\{([^}]+)\}", ln):
                kind, ename = em.group(1), em.group(2)
                if kind == "begin":
                    env_stack.append((ename, lineno))
                else:
                    if not env_stack or env_stack[-1][0] != ename:
                        errors.append(f"{tf.name}:{lineno}: unmatched \\end{{{ename}}}")
                    else:
                        env_stack.pop()
            for lm in re.finditer(r"\\label\{([^}]+)\}", ln):
                labels.add(lm.group(1))
            for rm in re.finditer(r"\\ref\{([^}]+)\}", ln):
                refs.append((tf.name, lineno, rm.group(1)))
            for im in re.finditer(r"\\input\{([^}]+)\}", ln):
                inc = im.group(1)
                if not inc.endswith(".tex"):
                    inc += ".tex"
                if not (PAPER_DIR / inc).exists():
                    errors.append(f"{tf.name}:{lineno}: missing \\input{{{im.group(1)}}}")
            for cm in re.finditer(r"\\cite\{([^}]+)\}", ln):
                for key in cm.group(1).split(","):
                    k = key.strip()
                    if k and k not in bib_keys:
                        errors.append(f"{tf.name}:{lineno}: missing BibTeX key {k!r} in references.bib")
        if env_stack:
            errors.append(f"{tf.name}: unclosed environments {env_stack}")

    for fname, lineno, rkey in refs:
        if rkey not in labels:
            errors.append(f"{fname}:{lineno}: unresolved \\ref{{{rkey}}}")

    # Check exact verbatim 3-sentence AI disclosure in main.tex
    main_txt = main_tex.read_text(encoding="utf-8")
    norm_main = re.sub(r"\s+", " ", main_txt)
    norm_disc = re.sub(r"\s+", " ", EXPECTED_AI_DISCLOSURE)
    if norm_disc not in norm_main:
        errors.append("main.tex: verbatim three-sentence `Use of AI tools.` paragraph missing or altered")

    # Check single-source paper title consistency across main.tex, README.md, and CITATION.cff (§1.1)
    m_title = re.search(r"\\newcommand\{\\papertitle\}\{([^}]+)\}", main_txt)
    if not m_title:
        errors.append("main.tex: missing \\newcommand{\\papertitle}{...}")
    else:
        paper_title = m_title.group(1).strip()
        readme_p = ROOT / "README.md"
        if readme_p.exists() and paper_title not in readme_p.read_text(encoding="utf-8"):
            errors.append(f"README.md: does not contain exact \\papertitle {paper_title!r}")
        cff_p = ROOT / "CITATION.cff"
        if cff_p.exists() and f'title: "{paper_title}"' not in cff_p.read_text(encoding="utf-8"):
            errors.append(f"CITATION.cff: preferred-citation title does not match \\papertitle {paper_title!r}")

    ph_token = "USER_" + "TO"
    for root_doc in ("README.md", "LICENSE", "THIRD_PARTY_NOTICES.md", "CITATION.cff", "pyproject.toml"):
        rp = ROOT / root_doc
        if rp.exists() and ph_token in rp.read_text(encoding="utf-8"):
            errors.append(f"{root_doc}: contains unfilled placeholder token")

    return errors


def main() -> int:
    if generate_all(check_only=True) != 0:
        return 1

    claims_doc = json.loads((PAPER_DIR / "claims.json").read_text(encoding="utf-8"))
    errors: List[str] = []
    errors.extend(verify_claims_ledger(claims_doc))

    claims_map = claims_doc["claims"]
    tex_tags, tex_errs = verify_inline_claim_annotations(claims_map, PAPER_DIR / "main.tex")
    out_tags, out_errs = verify_inline_claim_annotations(claims_map, PAPER_DIR / "OUTLINE.md")
    readme_tags = 0
    if (ROOT / "README.md").exists():
        readme_tags, rm_errs = verify_inline_claim_annotations(
            claims_map, ROOT / "README.md", require_nonzero=False
        )
        errors.extend(rm_errs)
    errors.extend(tex_errs)
    errors.extend(out_errs)
    errors.extend(lint_latex_and_hygiene())

    if errors:
        print(f"[FAIL] {len(errors)} verification error(s):", file=sys.stderr)
        for e in errors:
            print(f"  - {e}", file=sys.stderr)
        return 1

    n_tables = len(list((PAPER_DIR / "tables").glob("*.tex")))
    print(
        f"[PASS] Verified {len(claims_map)} JSON-pointer claims in paper/claims.json, "
        f"{tex_tags} inline claim tags in paper/main.tex, {out_tags} inline claim tags in paper/OUTLINE.md, "
        f"{readme_tags} inline claim tags in README.md, "
        f"all {n_tables} generated LaTeX tables, exported generator scripts, BibTeX citations, cross-references, and hygiene."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
