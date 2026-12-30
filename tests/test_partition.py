"""An adversarial partition must not omit even one legal count."""
from copy import deepcopy
import json
import subprocess
import sys

import pytest

from experiments.shift_example import bundle
from tools.verify_trace import verify


def message(w,part):
    item = bundle(w)
    d = item["certificate"]
    for k in ("order","split","trim"):
        d.pop(k)
    d["partition"] = part
    return item


@pytest.mark.parametrize("w,k",[(2,1),(3,2),(4,2),(5,3),(8,3)])
def test_partition_exact(w,k):
    # The counts 0,...,w-1 lie below 2^k. A wider enumeration includes
    # empty cells. Lowering k by one loses a genuine part of the domain.
    rows = [(message(w,[1,k]),True),(message(w,[1,k+1]),True)]
    for part in ([1,k-1],[0,k],[1,True],[True,k],[1,min(6,w)+1],[1,-1],
                 [-1,k],[2,k],[1,k,k],[],None):
        if part==[0,k] and k==w:
            continue
        rows.append((message(w,part),False))
    valid = rows[0][0]
    wrong = deepcopy(valid)
    wrong["certificate"]["split"] = 0
    rows.append((wrong,False))
    mixed = deepcopy(valid)
    mixed["certificate"]["cuts"] = []
    rows.append((mixed,False))
    hidden = deepcopy(valid)
    hidden["program"]["ops"].insert(0,["and",w,["%a1",str((1<<k)-1)],[],0])
    hidden["program"]["ops"][1][2][1] = "%t0"
    hidden["program"]["ret"][1] = "%t1"
    hidden["site"] = 1
    rows.append((hidden,False))
    # Replace the extra equation by one that is correct only for c=0.
    forged = deepcopy(valid)
    forged["certificate"]["extension"][0] = [[3,str((1<<w)-1)],[4,"1"]]
    rows.append((forged,False))
    assert all((verify(**r) is not None)==truth for r,truth in rows)
    for cmd in ([sys.executable,"-O","-B","tools/verify_trace.py"],["node","tools/verify_trace.mjs"]):
        wire = "".join(json.dumps(row)+"\n" for row,_ in rows)
        p = subprocess.run(cmd,input=wire,capture_output=True,text=True,timeout=30,check=True)
        for line,(_,truth) in zip(p.stdout.splitlines(),rows,strict=True):
            if truth:
                result=json.loads(line)
                assert (result["k"],result["word"],result["flag"])==(4,5,5)
            else:
                assert line=="REJECTED"
