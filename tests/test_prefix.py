"""Factoring is positive-only. Nonemptiness must be genuine."""
from copy import deepcopy
import json
from pathlib import Path
import shutil
import sys
import subprocess

from tools.verify_prefix import verify

ROOT = Path(__file__).resolve().parents[1]


def check(rows):
    requests = []
    for a, b, proof, ok in rows:
        assert verify(a, b, proof) is ok
        requests.append(json.dumps(dict(left=a, right=b, proof=proof)))
    # No binder for the second graph, an extra field and invalid syntax.
    requests.extend([json.dumps(dict(proof=rows[0][2])), requests[0][:-1]+',"junk":2}', '{'])
    expected = ["VERIFIED" if r[-1] else "REJECTED" for r in rows]+["REJECTED"]*3
    for cmd in ([sys.executable, "-O", "-B", str(ROOT/"tools/verify_prefix.py")],
                ["node", str(ROOT/"tools/verify_prefix.mjs")]):
        if not shutil.which(cmd[0]):
            continue
        p = subprocess.run(cmd, input="\n".join(requests)+"\n", text=True, capture_output=True,
                           timeout=45, check=True)
        assert p.stdout.splitlines() == expected


def test_shared_words_and_live_input():
    program = dict(widths=[4, 4], ops=[["mul", 4, ["%a0", "5"], [], 0],
                    ["lshr", 4, ["%t0", "%a1"], [], 0]], ret=[4, "%t1"])
    proof = dict(prefix=1, point=["2", "1"], split=2,
                 order=[[i, j] for i in range(3) for j in range(4)])
    # The two suffixes may differ syntactically.
    other = deepcopy(program)
    other["ops"].append(["and", 4, ["%t1", "15"], [], 0])
    other["ret"][1] = "%t2"
    divergent = deepcopy(other)
    divergent["ops"][1][0] = "ashr"
    different = deepcopy(other)
    different["ops"][0][2][1] = "7"
    flagged = deepcopy(program)
    flagged["ops"][0][3] = ["nuw"]
    empty = deepcopy(program)
    empty["ops"][0] = ["or", 4, ["%a0", "4"], [], 0]
    empty["ops"][1][2] = ["%a1", "%t0"]
    # The free shared word may be zero, though the real word is always >=4.
    check([(program, other, proof, True),
           (program, divergent, proof, False),
           (program, different, proof, False),
           (empty, empty, proof, False),
           (flagged, flagged, proof, False),
           *[(program, other, bad, False) for bad in (
               dict(proof, point=["0", "4"]), dict(proof, point=["2", "01"]),
               dict(proof, prefix=0), dict(proof, prefix=True), dict(proof, prefix=3),
               dict(proof, unused=0), dict(proof, order=proof["order"][:-1]))]])


def test_shared_result_and_different_widths():
    a = dict(widths=[6], ops=[["trunc", 6, ["%a0"], [], 3]], ret=[3, "%t0"])
    b = dict(widths=[6], ops=[*a["ops"], ["xor", 3, ["%t0", "0"], [], 0]], ret=[3, "%t1"])
    proof = dict(prefix=1, point=["27"], split=0,
                 order=[[i, j] for i, n in enumerate((6, 3)) for j in range(n)])
    check([(a, b, proof, True), (b, a, proof, True)])
