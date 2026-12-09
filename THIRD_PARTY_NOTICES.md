# Third-Party Notices and Bundled Component Provenance

## 1. Bundled Permissive Benchmark Samples (`MIT`)

- `data/third_party/mba_obfuscator/ground.linear.nonpoly.txt` and
  `data/third_party/mba_obfuscator/ground.linear.poly.txt` originate from
  `https://github.com/nhpcc502/MBA-Obfuscator` (pinned commit
  `8574ef8537f884ed7bd38da7b7bc630e8e8fc8f6`, Copyright (c) 2021 nhpcc502, MIT License).
  The full upstream MIT license text is preserved verbatim at
  `data/third_party/mba_obfuscator/LICENSE`.

## 2. Non-Permissive Upstream Benchmark Datasets (Not Bundled in Raw Form)

- All 53 non-permissive benchmark datasets listed in `data/third_party/MANIFEST.json`
  (`GPL-3.0-only`, `GPL-3.0-or-later`, `AGPL-3.0-only`, `LGPL-2.1-only`, `UNSPECIFIED`, or
  `COMMERCIAL_UNKNOWN`) are **not** bundled in raw expression form in this repository.
- Scripts to fetch pinned public upstream repositories locally are provided in
  `scripts/fetch_third_party_datasets.py` and `scripts/upstream_repos.py`.
- Origin-licensed benchmark subsets carrying an unbroken original-creator open-source license
  chain (`mit/`, `lgpl-2.1/`, `gpl-3.0/`, `agpl-3.0/`) are distributed separately in the
  data-only repository `https://github.com/PutEgg/mba-equiv-cert-benchmarks`, where each
  subdirectory retains its verbatim upstream license.

## 3. Bundled Earlier Prototype Snapshot (`third_party/mba_neurosym_snapshot/`)

- The 14 Python modules in `third_party/mba_neurosym_snapshot/` are the author's own earlier
  prototype code (Copyright (c) 2026 He-Yu Zhang), retained to support uncertified Stage 7
  (`src/a4x_wrapper.py`) and the prototype baseline parser (`external_parser.py`). They contain
  zero third-party source lines and are distributed under the same MIT License (`LICENSE`) as
  this repository.

## 4. External Runtime Dependencies (Not Bundled in Source)

- Runtime and optional baseline packages installed via `pip` (`requirements-lock.txt` /
  `pyproject.toml`) carry their own permissive open-source licenses: `numpy` (BSD-3-Clause),
  `egglog` (MIT), `pytest` (MIT), `bitwuzla` (MIT), `z3-solver` (MIT), `cvc5` (BSD-3-Clause),
  and `dd` / CUDD (BSD-3-Clause).
- Both standalone certificate checkers (`tools/verify_cert_standalone.py` and
  `tools/verify_cert_standalone.mjs`) use zero third-party packages.
