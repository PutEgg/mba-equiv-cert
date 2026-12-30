"""Affine congruence and cut claims must bind the two original word programs."""
from copy import deepcopy
import json
from pathlib import Path
import shutil
import subprocess
import sys

from tools.verify_congruence import verify


def exercise(cases):
    records, results = [], []
    for a, b, p, accept in cases:
        assert verify(a, b, p) is accept
        results.append("VERIFIED" if accept else "REJECTED")
        records.append(json.dumps(dict(left=a, right=b, proof=p)))
    folder = Path(__file__).resolve().parents[1]/"tools"
    for cmd in [[sys.executable, "-O", "-B", str(folder/"verify_congruence.py")],
                ["node", str(folder/"verify_congruence.mjs")]]:
        if shutil.which(cmd[0]):
            p = subprocess.run(cmd, text=True, input="\n".join(records)+"\n", capture_output=True,
                               check=True, timeout=40)
            assert p.stdout.splitlines() == results


def test_shift_mask_and_word_normalization():
    cases = []
    for n in [1, 2, 5, 12, 32, 63, 64]:
        mask = dict(widths=[n], ret=[n, "%t1"], ops=[["ashr", n, ["%a0", str(n-1)], [], 0],
                                                    ["and", n, ["%a0", "%t0"], [], 0]])
        choice = dict(widths=[n], ret=[n, "%t0"], ops=[["smin", n, ["%a0", "0"], [], 0]])
        wrong = deepcopy(choice)
        wrong["ops"][0][0] = "smax"
        p = dict(point=["0"])
        cases.extend([(mask, choice, p, True), (choice, mask, p, True), (mask, wrong, p, False)])
        if n > 1:
            off = deepcopy(mask)
            off["ops"][0][2][1] = str(n-2)
            cases.append((off, choice, p, False))
        base = dict(widths=[n], ret=[n, "%t1"], ops=[["sub", n, ["1", "%a0"], [], 0],
                                                    ["shl", n, ["%t0", str(n-1)], [], 0]])
        k = str(1 << (n-1))
        dist = dict(widths=[n], ret=[n, "%t1"], ops=[["mul", n, ["%a0", k], [], 0],
                                                    ["add", n, ["%t0", k], [], 0]])
        # Minus and plus coincide for the element of order two.
        cases.extend([(base, dist, p, True), (base, mask, p, False)])
    exercise(cases)


def test_can_neither_hide_a_count_obligation_nor_fake_a_shared_word():
    p = dict(widths=[4, 4], ops=[["mul", 4, ["%a0", "3"], [], 0],
                                  ["lshr", 4, ["%t0", "%a1"], [], 0]], ret=[4, "%t1"])
    q = deepcopy(p)
    q["ops"][0][2].reverse()
    q["ops"].append(["xor", 4, ["%t1", "0"], [], 0])
    q["ret"] = [4, "%t2"]
    proof = dict(point=["3", "1"], cuts=[[0, 0]], split=0,
                 order=[[i, j] for i in range(3) for j in range(4)])
    faulty = deepcopy(q)
    faulty["ops"][0][2][0] = "5"
    flagged = deepcopy(q)
    flagged["ops"][0][3] = ["nuw"]
    changed = deepcopy(q)
    changed["ops"][1][0] = "ashr"
    # The extra dead variable shift must still constrain the target domain.
    late = deepcopy(p)
    late["ops"].append(["shl", 4, ["0", "%a0"], [], 0])
    normal = dict(point=proof["point"])
    exercise([(p, q, proof, True), (p, faulty, proof, False), (p, changed, proof, False),
              (p, flagged, proof, False), (p, late, normal, False), (late, p, normal, True),
              (p, late, proof, False),
              *[(p, q, bad, False) for bad in (
                  dict(proof, point=["0", "4"]), dict(proof, cuts=[]), dict(proof, cuts=[[1, 1]]),
                  dict(proof, cuts=[[0, 0], [0, 0]]), dict(proof, cuts=[[-1, 0]]),
                  dict(proof, cuts=[[False, 0]]), dict(proof, extra=1))]])
