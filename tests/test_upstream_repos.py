"""Tests for canonical upstream repository URLs/commits and non-interactive clone failure."""

from __future__ import annotations

import json
from pathlib import Path
import sys
import pytest

ROOT = Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from scripts import fetch_third_party_datasets as ftpd
from scripts.upstream_repos import (
    DATASET_FETCH_REPO_NAMES,
    PROVENANCE_SCAN_REPO_NAMES,
    UPSTREAM_REPOS_ALL,
)


def _strip_git_suffix(url: str) -> str:
    return url[:-4] if url.endswith(".git") else url


def test_upstream_repos_match_manifest_json() -> None:
    manifest_path = ROOT / "data" / "third_party" / "MANIFEST.json"
    if not manifest_path.exists():
        pytest.skip("data/third_party/MANIFEST.json absent in export copy without data/")
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))

    # 1. Verify third_party_clones URLs and commits match UPSTREAM_REPOS_ALL
    for name, info in manifest.get("third_party_clones", {}).items():
        assert name in UPSTREAM_REPOS_ALL
        assert _strip_git_suffix(UPSTREAM_REPOS_ALL[name]["url"]) == _strip_git_suffix(info["url"])
        assert UPSTREAM_REPOS_ALL[name]["commit"] == info["commit"]

    # 2. Verify every GitHub upstream_repo in MANIFEST datasets that corresponds to a registered repo matches URL
    by_slug = {meta["slug"].lower(): meta for meta in UPSTREAM_REPOS_ALL.values()}
    manifest_urls = {d["upstream_repo"] for d in manifest["datasets"] if "github.com/" in d.get("upstream_repo", "")}
    assert "https://github.com/CDL-AsTra/SaMBA" in manifest_urls

    for murl in manifest_urls:
        clean = _strip_git_suffix(murl)
        slug = clean.split("github.com/", 1)[1].lower()
        if slug in by_slug:
            assert _strip_git_suffix(by_slug[slug]["url"]) == clean

    # 3. Verify fetch_third_party_datasets uses DATASET_FETCH_REPO_NAMES from upstream_repos
    assert len(DATASET_FETCH_REPO_NAMES) == 8
    assert len(PROVENANCE_SCAN_REPO_NAMES) == 8
    for name in DATASET_FETCH_REPO_NAMES:
        assert ftpd.UPSTREAM_REPOS[name] == (
            UPSTREAM_REPOS_ALL[name]["url"],
            UPSTREAM_REPOS_ALL[name]["commit"],
        )

    # 4. Ensure the stale invalid SaMBA organization never appears in scripts/
    bad_org = "s2lab" + "viennacloud"
    for py_file in (ROOT / "scripts").rglob("*.py"):
        txt = py_file.read_text(encoding="utf-8")
        assert bad_org not in txt, f"Stale SaMBA URL found in {py_file}"


def test_clone_at_non_interactive_failure(tmp_path: Path) -> None:
    bad_dst = tmp_path / "should_fail_clone"
    with pytest.raises(SystemExit) as exc_info:
        ftpd._clone_at(
            name="NonExistentTestRepo",
            url=f"file://{tmp_path / 'does_not_exist_at_all.git'}",
            commit="HEAD",
            dst=bad_dst,
            timeout_s=10,
        )
    assert exc_info.value.code == 1
    assert not bad_dst.exists()


def test_no_duplicate_commit_literals_in_scripts() -> None:
    """Ensure scripts/upstream_repos.py is the single source of truth for registered 40-hex commit hashes."""
    allowlisted_exceptions: dict[str, dict[str, str]] = {}
    registered_commits = {meta["commit"]: repo_name for repo_name, meta in UPSTREAM_REPOS_ALL.items()}
    assert all(len(c) == 40 for c in registered_commits)

    for py_file in sorted((ROOT / "scripts").rglob("*.py")):
        rel = py_file.relative_to(ROOT).as_posix()
        if rel == "scripts/upstream_repos.py":
            continue
        txt = py_file.read_text(encoding="utf-8")
        if rel in allowlisted_exceptions:
            for repo_name, expected_commit in allowlisted_exceptions[rel].items():
                assert expected_commit == UPSTREAM_REPOS_ALL[repo_name]["commit"]
                assert expected_commit in txt
            continue
        for commit_hex, repo_name in registered_commits.items():
            assert commit_hex not in txt, (
                f"{rel} hardcodes 40-char commit literal {commit_hex} ({repo_name}); "
                "import from scripts/upstream_repos.py instead."
            )


def test_populate_manifest_licenses_check_mode_zero_diff() -> None:
    pop_script = ROOT / "scripts" / "populate_manifest_licenses.py"
    if not pop_script.exists():
        pytest.skip("scripts/populate_manifest_licenses.py is development-repo-only and absent in exported package.")
    import subprocess

    manifest_path = ROOT / "data" / "third_party" / "MANIFEST.json"
    if not manifest_path.exists():
        pytest.skip("data/third_party/MANIFEST.json absent in export copy without data/")
    before_bytes = manifest_path.read_bytes()
    proc = subprocess.run(
        [sys.executable, str(pop_script), "--check"],
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc.returncode == 0, f"populate_manifest_licenses.py --check failed: {proc.stderr}\n{proc.stdout}"
    assert manifest_path.read_bytes() == before_bytes
