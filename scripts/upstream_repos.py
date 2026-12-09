"""Canonical registry of pinned upstream MBA repositories (URLs, commits, and license metadata).

All dataset-fetching, subset-packaging, and source-provenance scripts import repository
URLs and commit hashes from this single module so they stay strictly synchronized with
`data/third_party/MANIFEST.json`.
"""

from __future__ import annotations

from typing import Dict, Tuple

# Mapping: canonical_name -> {url, slug, commit, license}
UPSTREAM_REPOS_ALL: Dict[str, Dict[str, str]] = {
    "CoBRA": {
        "url": "https://github.com/trailofbits/CoBRA.git",
        "slug": "trailofbits/CoBRA",
        "commit": "af44b8ad7c8ec548d431463475e93b0118e77a29",
        "license": "Apache-2.0",
    },
    "MSiMBA": {
        "url": "https://github.com/mazeworks-security/MSiMBA.git",
        "slug": "mazeworks-security/MSiMBA",
        "commit": "7a0fa6d24f2171158c726a9bd89554c530738a35",
        "license": "GPL-3.0-only",
    },
    "Simplifier": {
        "url": "https://github.com/mazeworks-security/Simplifier.git",
        "slug": "mazeworks-security/Simplifier",
        "commit": "813cdc7cdb34ef64ea42223e3261325dc73494c6",
        "license": "GPL-3.0-only",
    },
    "GAMBA": {
        "url": "https://github.com/DenuvoSoftwareSolutions/GAMBA.git",
        "slug": "DenuvoSoftwareSolutions/GAMBA",
        "commit": "96691c0f1c7fd1be66bd11a6f2b60ce6865ce68c",
        "license": "GPL-3.0-only",
    },
    "SiMBA": {
        "url": "https://github.com/DenuvoSoftwareSolutions/SiMBA.git",
        "slug": "DenuvoSoftwareSolutions/SiMBA",
        "commit": "228179970f5906ed763afb33fc8649de2846696e",
        "license": "GPL-3.0-only",
    },
    "MBA-Solver": {
        "url": "https://github.com/softsec-unh/MBA-Solver.git",
        "slug": "softsec-unh/MBA-Solver",
        "commit": "c76231aadb8b033d9e8e6be2baa05ff1464f247e",
        "license": "GPL-3.0 (paper/license file in repository)",
    },
    "MBA-Blast": {
        "url": "https://github.com/softsec-unh/MBA-Blast.git",
        "slug": "softsec-unh/MBA-Blast",
        "commit": "ceb12c28ac25ada0b5b9f3ffbf4dcec8e8fa3c39",
        "license": "UNSPECIFIED (no LICENSE file in upstream repository)",
    },
    "MBA-Obfuscator": {
        "url": "https://github.com/nhpcc502/MBA-Obfuscator.git",
        "slug": "nhpcc502/MBA-Obfuscator",
        "commit": "8574ef8537f884ed7bd38da7b7bc630e8e8fc8f6",
        "license": "MIT",
    },
    "SaMBA": {
        "url": "https://github.com/CDL-AsTra/SaMBA.git",
        "slug": "CDL-AsTra/SaMBA",
        "commit": "74ccd067f9d0b0b255f1140d0f581f499ed71cb9",
        "license": "UNSPECIFIED (no LICENSE file in upstream repository)",
    },
    "loki": {
        "url": "https://github.com/RUB-SysSec/loki.git",
        "slug": "RUB-SysSec/loki",
        "commit": "b5ba2b9db2129d4b37cf1f90e0e143ca8f92e418",
        "license": "AGPL-3.0-only",
    },
    "greysynth": {
        "url": "https://github.com/binsec/greysynth.git",
        "slug": "binsec/greysynth",
        "commit": "ec490c757d43b3b6de159be144e1b61277227ee8",
        "license": "LGPL-2.1-only",
    },
}

# The 8 repositories cloned by scripts/fetch_third_party_datasets.py to reconstruct the 55-dataset corpus
DATASET_FETCH_REPO_NAMES: Tuple[str, ...] = (
    "CoBRA",
    "MSiMBA",
    "Simplifier",
    "GAMBA",
    "MBA-Solver",
    "MBA-Blast",
    "MBA-Obfuscator",
    "SaMBA",
)

# The 8 upstream MBA tool repositories scanned by scripts/scan_code_provenance.py
PROVENANCE_SCAN_REPO_NAMES: Tuple[str, ...] = (
    "GAMBA",
    "SiMBA",
    "Simplifier",
    "MSiMBA",
    "CoBRA",
    "MBA-Blast",
    "MBA-Solver",
    "SaMBA",
)
