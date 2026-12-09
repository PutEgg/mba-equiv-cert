"""Unit tests for revision-3 standalone certificate checker tightenings.

Covers:
  - Raw-text JSON number lexical scanning in Python and Node.js (duplicate keys,
    escaped quotes/backslashes inside strings, -0, scientific/float tokens,
    4096/4097-digit integers with/without '-', and 4097+ digit float tokens).
  - Direct library calls on >4,300-digit Python integers without leaking ValueError.
  - Byte-identical batch output when `id` contains a lone UTF-16 surrogate escape (`\\ud800`).
"""
from __future__ import annotations

import json
from pathlib import Path
import shutil
import subprocess
import sys
from typing import Tuple

import pytest

ROOT = Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from tools.verify_cert_standalone import (
    StandaloneParseError,
    VerifierLimitError,
    parse_standalone,
    verify_certificate,
)

PY_CHECKER = ROOT / "tools" / "verify_cert_standalone.py"
JS_CHECKER = ROOT / "tools" / "verify_cert_standalone.mjs"


def _run_batch_bytes(raw_jsonl: bytes) -> Tuple[Tuple[int, bytes], Tuple[int, bytes]]:
    node_exe = shutil.which("node")
    assert node_exe is not None, "node executable required"
    p_py = subprocess.run(
        [sys.executable, str(PY_CHECKER), "--batch-jsonl", "-"],
        input=raw_jsonl,
        capture_output=True,
        timeout=15.0,
        check=False,
    )
    p_js = subprocess.run(
        [node_exe, str(JS_CHECKER), "--batch-jsonl", "-"],
        input=raw_jsonl,
        capture_output=True,
        timeout=15.0,
        check=False,
    )
    return (p_py.returncode, p_py.stdout), (p_js.returncode, p_js.stdout)


def _run_single_raw_cert(raw_cert: str, tmp_path: Path, case_idx: int) -> Tuple[dict, dict, int, int]:
    node_exe = shutil.which("node")
    assert node_exe is not None, "node executable required"
    cfile = tmp_path / f"c_{case_idx}.json"
    cfile.write_text(raw_cert, encoding="utf-8")
    args = ["--obf", "x", "--out", "x", "--width", "4", "--cert", str(cfile)]
    p_py = subprocess.run(
        [sys.executable, str(PY_CHECKER), *args],
        capture_output=True,
        text=True,
        timeout=15.0,
        check=False,
    )
    p_js = subprocess.run(
        [node_exe, str(JS_CHECKER), *args],
        capture_output=True,
        text=True,
        timeout=15.0,
        check=False,
    )
    return json.loads(p_py.stdout), json.loads(p_js.stdout), p_py.returncode, p_js.returncode


def test_raw_json_scanner_strings_and_escapes(tmp_path: Path) -> None:
    """Strings containing float/huge-int text and tricky backslash escapes must not trigger false rejection."""
    huge_str = "9" * 5000
    valid_raw_certs = [
        # Float-like and scientific text inside extra string fields
        '{"cert_type":"RULE2_FALLING_FACTORIAL","version":1,"width":4,"var_names":["x"],"monomial_poly":[],"ff_terms":[],"note_formula":"1.5e3","note2":"a\\"1.5"}',
        # String ending in escaped backslash followed immediately by valid integer `:1`
        '{"cert_type":"RULE2_FALLING_FACTORIAL","version":1,"width":4,"var_names":["x"],"monomial_poly":[],"ff_terms":[],"trail\\\\":1}',
        # String containing `\\\"` followed by valid integer and huge digits inside string
        '{"cert_type":"RULE2_FALLING_FACTORIAL","version":1,"width":4,"var_names":["x"],"monomial_poly":[],"ff_terms":[],"esc":"x\\\\\\"1.5e9","bigs":"' + huge_str + '"}',
        # Negative zero `-0` integer token is permitted and denotes 0
        '{"cert_type":"RULE2_FALLING_FACTORIAL","version":1,"width":4,"var_names":["x"],"monomial_poly":[],"ff_terms":[],"neg_zero":-0}',
    ]
    for idx, rc in enumerate(valid_raw_certs):
        j_py, j_js, rc_py, rc_js = _run_single_raw_cert(rc, tmp_path, idx)
        assert rc_py == 0 and j_py["ok"] is True, f"Python rejected valid raw JSON #{idx}: {j_py}"
        assert rc_js == 0 and j_js["ok"] is True, f"Node.js rejected valid raw JSON #{idx}: {j_js}"

    # String ending in `\\` immediately followed by float `1.5` outside the string MUST be rejected with [JSON_FLOAT]
    bad_after_backslash = (
        '{"cert_type":"RULE2_FALLING_FACTORIAL","version":1,"width":4,"var_names":["x"],'
        '"monomial_poly":[],"ff_terms":[],"trail\\\\":1.5,"trail\\\\":1}'
    )
    j_py, j_js, rc_py, rc_js = _run_single_raw_cert(bad_after_backslash, tmp_path, 99)
    assert rc_py == 1 and not j_py["ok"] and "[JSON_FLOAT]" in j_py["error"]
    assert rc_js == 1 and not j_js["ok"] and "[JSON_FLOAT]" in j_js["error"]


def test_raw_json_scanner_shadowed_keys_floats_and_digit_bounds(tmp_path: Path) -> None:
    """Shadowed/surviving float tokens and 4096 vs 4097 digit integers must match Python token-for-token."""
    d4096 = "9" * 4096
    d4097 = "9" * 4097

    # 1. 4096-digit ints (positive & negative, shadowed & surviving) -> ACCEPTED by both
    accept_cases = [
        f'{{"cert_type":"RULE2_FALLING_FACTORIAL","version":1,"width":4,"var_names":["x"],"monomial_poly":[],"ff_terms":[],"k":{d4096},"k":1}}',
        f'{{"cert_type":"RULE2_FALLING_FACTORIAL","version":1,"width":4,"var_names":["x"],"monomial_poly":[],"ff_terms":[],"k":-{d4096},"k":1}}',
        f'{{"cert_type":"RULE2_FALLING_FACTORIAL","version":1,"width":4,"var_names":["x"],"monomial_poly":[],"ff_terms":[],"k":1,"k":{d4096}}}',
        f'{{"cert_type":"RULE2_FALLING_FACTORIAL","version":1,"width":4,"var_names":["x"],"monomial_poly":[],"ff_terms":[],"k":1,"k":-{d4096}}}',
    ]
    for i, raw in enumerate(accept_cases):
        j_py, j_js, rc_py, rc_js = _run_single_raw_cert(raw, tmp_path, 200 + i)
        assert rc_py == 0 and j_py["ok"] is True, j_py
        assert rc_js == 0 and j_js["ok"] is True, j_js

    # 2. Reject cases with exact tag parity ([JSON_FLOAT] vs [INT_DIGITS])
    reject_cases = [
        # Scientific & float variants in shadowed positions, nested objects, and arrays of objects
        ('{"cert_type":"RULE2_FALLING_FACTORIAL","version":1,"width":1E2,"width":4,"var_names":["x"],"monomial_poly":[],"ff_terms":[]}', "[JSON_FLOAT]"),
        ('{"cert_type":"RULE2_FALLING_FACTORIAL","version":1,"width":1e+2,"width":4,"var_names":["x"],"monomial_poly":[],"ff_terms":[]}', "[JSON_FLOAT]"),
        ('{"cert_type":"RULE2_FALLING_FACTORIAL","version":1,"width":-1.0,"width":4,"var_names":["x"],"monomial_poly":[],"ff_terms":[]}', "[JSON_FLOAT]"),
        ('{"cert_type":"RULE2_FALLING_FACTORIAL","version":1,"width":4,"var_names":["x"],"monomial_poly":[],"ff_terms":[],"arr":[{"a":2.5,"a":1}]}', "[JSON_FLOAT]"),
        ('{"cert_type":"RULE2_FALLING_FACTORIAL","version":1,"width":4,"var_names":["x"],"monomial_poly":[],"ff_terms":[],"nest":{"inner":{"z":0.0,"z":0}}}', "[JSON_FLOAT]"),
        # 4097-digit integers (positive & negative, shadowed & surviving) -> [INT_DIGITS]
        (f'{{"cert_type":"RULE2_FALLING_FACTORIAL","version":1,"width":4,"var_names":["x"],"monomial_poly":[],"ff_terms":[],"k":{d4097},"k":1}}', "[INT_DIGITS]"),
        (f'{{"cert_type":"RULE2_FALLING_FACTORIAL","version":1,"width":4,"var_names":["x"],"monomial_poly":[],"ff_terms":[],"k":-{d4097},"k":1}}', "[INT_DIGITS]"),
        (f'{{"cert_type":"RULE2_FALLING_FACTORIAL","version":1,"width":4,"var_names":["x"],"monomial_poly":[],"ff_terms":[],"k":1,"k":{d4097}}}', "[INT_DIGITS]"),
        (f'{{"cert_type":"RULE2_FALLING_FACTORIAL","version":1,"width":4,"var_names":["x"],"monomial_poly":[],"ff_terms":[],"k":1,"k":-{d4097}}}', "[INT_DIGITS]"),
        # 4097+ digits AND decimal point -> MUST report [JSON_FLOAT] (checked before digit count)
        (f'{{"cert_type":"RULE2_FALLING_FACTORIAL","version":1,"width":4,"var_names":["x"],"monomial_poly":[],"ff_terms":[],"k":{d4097}.0,"k":1}}', "[JSON_FLOAT]"),
    ]
    for i, (raw, exp_tag) in enumerate(reject_cases):
        j_py, j_js, rc_py, rc_js = _run_single_raw_cert(raw, tmp_path, 300 + i)
        assert rc_py == 1 and not j_py["ok"] and exp_tag in j_py["error"], f"py #{i}: {j_py}"
        assert rc_js == 1 and not j_js["ok"] and exp_tag in j_js["error"], f"js #{i}: {j_js}"

    # 3. Batch outer record and batch cert_json shadowed duplicate keys
    batch_lines = (
        '{"id":"b_outer","width":4.0,"width":4,"obf":"x","out":"x","cert":{"cert_type":"RULE2_FALLING_FACTORIAL","version":1,"width":4,"var_names":["x"],"monomial_poly":[],"ff_terms":[]}}\n'
        '{"id":"b_cj","width":4,"obf":"x","out":"x","cert_json":"{\\"cert_type\\":\\"RULE2_FALLING_FACTORIAL\\",\\"version\\":1,\\"width\\":4,\\"var_names\\":[\\"x\\"],\\"monomial_poly\\":[],\\"ff_terms\\":[],\\"x\\":' + d4097 + ',\\"x\\":1}"}\n'
    ).encode("utf-8")
    (rc_py, out_py), (rc_js, out_js) = _run_batch_bytes(batch_lines)
    assert rc_py == 0 and rc_js == 0
    rows_py = [json.loads(ln) for ln in out_py.decode("utf-8").splitlines()]
    rows_js = [json.loads(ln) for ln in out_js.decode("utf-8").splitlines()]
    assert not rows_py[0]["ok"] and "[JSON_FLOAT]" in rows_py[0]["error"]
    assert not rows_js[0]["ok"] and "[JSON_FLOAT]" in rows_js[0]["error"]
    assert not rows_py[1]["ok"] and "[INT_DIGITS]" in rows_py[1]["error"]
    assert not rows_js[1]["ok"] and "[INT_DIGITS]" in rows_js[1]["error"]


def test_python_direct_library_calls_huge_integers_no_value_error() -> None:
    """Direct Python API calls with >4,300-digit integers must never leak int_max_str_digits ValueError."""
    with pytest.raises(StandaloneParseError) as exc_pow:
        parse_standalone("2 ** (0x" + "f" * 4096 + ")", 4)
    assert "[PARSE_ERROR]" in str(exc_pow.value)

    with pytest.raises(VerifierLimitError) as exc_w:
        parse_standalone("x", 10**5000)
    assert str(exc_w.value).startswith("[WIDTH_LIMIT]")

    res = verify_certificate(
        "x",
        "x",
        10**5000,
        {
            "cert_type": "RULE2_FALLING_FACTORIAL",
            "version": 1,
            "width": 10**5000,
            "var_names": ["x"],
            "monomial_poly": [],
            "ff_terms": [],
        },
    )
    assert res.ok is False
    assert res.error is not None and "[WIDTH_LIMIT]" in res.error


def test_batch_id_lone_surrogate_escape_byte_identical() -> None:
    """Batch JSONL record with lone surrogate escape `\\ud800` in `id` produces byte-identical output."""
    raw = (
        b'{"id":"surr_\\ud800_end","width":4,"obf":"x","out":"x",'
        b'"cert":{"cert_type":"RULE2_FALLING_FACTORIAL","version":1,"width":4,'
        b'"var_names":["x"],"monomial_poly":[],"ff_terms":[]}}\n'
    )
    (rc_py, out_py), (rc_js, out_js) = _run_batch_bytes(raw)
    assert rc_py == 0 and rc_js == 0
    assert out_py == out_js == b'{"id":"surr_\\ud800_end","ok":true,"error":null}\n'
