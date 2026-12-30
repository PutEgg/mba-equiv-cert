"""Check the queried translation, controls, source binding and reference interfaces."""
from copy import deepcopy
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess

import pytest

from experiments.programs.cfg import parse
from experiments.programs.defined_cfg import lower
from experiments.programs.extract import fingerprint
from experiments.programs.ir import functions
from experiments.programs.roundtrip import emit, isolate, tasks
from experiments.programs.suite_spec import reference

SOURCE = """define i8 @example(i8 %x, i8 %c) {
start:
  %m = icmp ult i8 %c, 8
  br i1 %m, label %yes, label %no
yes:
  %u = lshr exact i8 %x, %c
  br label %out
no:
  br label %out
out:
  %r = phi i8 [ %u, %yes ], [ %x, %no ]
  ret i8 %r
}
"""


def query():
    body = functions(SOURCE)["example"]
    flow = parse(body)
    return json.loads(json.dumps(lower(flow)))


def test_emit_control_modes():
    body = functions(SOURCE)["example"]
    flow = parse(body)
    isolated = isolate(body, flow)
    assert "i8 noundef %x, i8 noundef %c" in isolated
    assert parse(functions(isolated)["roundtrip"]).key() == flow.key()
    q = query()
    flag = q["ops"][-1][2][1]
    original = emit(q)
    assert "lshr exact" in isolated and "lshr exact" not in original
    assert "lshr i1 0," not in original and "unreachable" in original
    assert f"br i1 {flag}, label %bad, label %good" in original
    assert f"br i1 {flag}, label %good, label %bad" in emit(q, "guard")
    assert "unreachable" not in emit(q, "erase")
    assert "%fault = xor i8" in emit(q, "output") and "ret i8 %fault" in emit(q, "output")


def test_reject_wrong_marker_and_type():
    t = query()
    for mutate in (lambda x: x["ops"].pop(),
                   lambda x: x["ops"][-1][2].__setitem__(0, "1"),
                   lambda x: x["ops"][0][3].append("nsw"),
                   lambda x: x["ret"].__setitem__(0, 16)):
        q = deepcopy(t)
        mutate(q)
        with pytest.raises(ValueError):
            emit(q)
    with pytest.raises(ValueError):
        emit(t, "bogus")


def test_inputs_bound_to_saved_digests(tmp_path):
    q = query()
    src = SOURCE.encode()
    graph = parse(functions(SOURCE)["example"]).key()
    digest = sha256(src).hexdigest()
    info = dict(id="0"*64, wave="H", module="a"*64, track="direct", function="example",
                src=digest, tgt=digest, graph=fingerprint(graph,graph),
                left=q, right=q, pair=fingerprint(q,q))
    folder = tmp_path/"modules"
    folder.mkdir()
    for kind in ("src","direct"):
        (folder/(info["module"]+"-"+kind+".ll")).write_bytes(src)

    def build(rec):
        return tasks(tmp_path, rec, tmp_path, Path("/unused"), tmp_path, None)

    assert len(build(info)) == 10
    for k in ("src", "tgt", "pair", "graph", "module", "track"):
        with pytest.raises(ValueError):
            build(dict(info, **{k: "../miss" if k in ("module", "track") else "f"*64}))


def test_suite_specs_and_assembler():
    assert "unreachable" not in reference("shr")
    assert "llvm.fshl.i32" in reference("rotl")
    assert "-9223372036854775808" in reference("gsm_L_asr")
    assert "-9223372036854775808" not in reference("gsm_L_asr", True)
    with pytest.raises(ValueError):
        reference("shr", True)
    with pytest.raises(ValueError):
        reference("other")
    if assembler := shutil.which("llvm-as-18"):
        texts = [reference("shr")]
        texts.extend(reference(s, b) for s in ("rotl", "gsm_L_asr") for b in (False,True))
        texts.extend(emit(query(), k) for k in ("plain","guard","erase","output"))
        for code in texts:
            subprocess.run([assembler, "-o", os.devnull, "-"], input=code.encode(), check=True)
