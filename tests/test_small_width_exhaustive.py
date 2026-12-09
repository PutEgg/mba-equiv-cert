"""Unit tests for small-width (w in {1, 2, 3, 4}, t <= 3) exhaustive truth-table oracle check."""

from __future__ import annotations

from pathlib import Path
import shutil
import sys

ROOT = Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from scripts.run_small_width_exhaustive import (
    MJS_TCB,
    PY_TCB,
    evaluate_cases_parallel,
    generate_small_width_chunks,
)


def test_small_width_exhaustive_oracle_batch() -> None:
    chunks = generate_small_width_chunks(seed=20261207, total_cases=300, workers=2)
    mjs_path: Path | None = MJS_TCB if shutil.which("node") is not None else None
    res = evaluate_cases_parallel(chunks, PY_TCB, mjs_path, workers=2)
    assert res["total_cases"] == 300
    assert res["either_accepted_total"] >= 80
    assert res["exhaustive_oracle_pairs_checked"] == res["either_accepted_total"]
    assert res["accepted_nonequal_forgery_count"] == 0
    assert res["divergence_count"] == 0
    assert res["python_crash_count"] == 0
    assert res["nodejs_crash_count"] == 0
