"""Check a solver-free extension, all supported widths and small finite domains."""
from copy import deepcopy
from itertools import product
import json
from pathlib import Path
import shutil
import subprocess
import sys

from experiments.check_sets import separators
from experiments.shift_example import example, report
from tools.verify_diagram_set import at, generators
from tools.verify_increment import verify, high_bound, extend


def replay(cases):
    for t, verdict in cases:
        assert verify(**t) == verdict
    messages = "".join(json.dumps(t)+"\n" for t, _ in cases)
    tool = Path(__file__).resolve().parents[1]/"tools"/"verify_increment"
    expected = ["VERIFIED" if v else "REJECTED" for _, v in cases]
    for cmd in [[sys.executable, "-B", "-O", str(tool)+".py"], ["node",str(tool)+".mjs"]]:
        if shutil.which(cmd[0]):
            answer = subprocess.run(cmd, input=messages, capture_output=True, text=True,
                                    timeout=90, check=True)
            assert answer.stdout.splitlines() == expected


def test_complete_shift_example():
    batch = []
    for w in range(2,65):
        case, _, _ = example(w)
        info = report(w)
        assert info["source_log2"] == 4*w and info["extended_log2"] == 5*w-1
        assert info["rank_mod_2"] == 4 and info["extra_logical"] == 1
        assert info["extra_arithmetic"] == (1 << w)-1 and info["old_agreed"]
        batch.append((case, True))
        for key, value in [("extra", []), ("extra", [["1",str(w)]]), ("separators", [])]:
            bad = deepcopy(case)
            bad["certificate"][key] = value
            batch.append((bad, False))
        batch.append((dict(case, site=True), False))
        bad = deepcopy(case)
        bad["program"]["ops"][0][0] = "ashr"
        batch.append((bad, False))
        bad = deepcopy(case)
        bad["certificate"]["base"]["points"][1] = ["0","0"]
        batch.append((bad, False))
    replay(batch)


def test_bound_against_all_small_data_and_counts():
    for n in range(2, 5):
        for op in ("and","xor","or","lshr","shl"):
            for mask in range(n if op in ("lshr","shl") else 1 << n):
                for pos in (0,1):
                    args = ["%a0","%a1"]
                    literal = ["%a"+str(pos), str(mask)]
                    args[pos] = "%t0"
                    p = dict(widths=[n,n], ret=[n,"%t1"],
                             ops=[[op,n,literal,[],0], ["lshr",n,args,[],0]])
                    ext = extend(p,1)
                    combined = []
                    for x,y in product(range(1<<n), repeat=2):
                        try:
                            combined.append(at(ext,[str(x),str(y)]))
                        except ValueError:
                            pass
                    if combined:
                        _, old = generators([v[:-1] for v in combined], n)
                        _, actual = generators(combined, n)
                        assert old <= actual <= old+high_bound(p,1)


def test_negative_literal_and_equal_sign_fibers():
    cases = []
    for w in (3,5,8):
        for x in (1, 1 << (w-1), (1<<w)-1):
            p = dict(widths=[w], ops=[["lshr", w, [str(x),"%a0"], [], 0]], ret=[w,"%t0"])
            q = extend(p,0)
            pts = [[str(q0)] for q0 in range(w)]
            a = [at(p,v) for v in pts]
            b = [at(q,v) for v in pts]
            selected, size = generators(a,w)
            assert high_bound(p,0) == 0 and generators(b,w)[1] == size
            base = dict(points=[pts[i] for i in selected],
                        separators=[[str(c) for c in row] for row in separators([a[i] for i in selected],w)],
                        order=[[0,i] for i in range(w)], split=0, site=-1)
            c = dict(base=base,extra=[],separators=[
                [str(x) for x in row] for row in separators([b[i] for i in selected],w)])
            cases.append((dict(program=p,site=0,certificate=c),True))
    replay(cases)
