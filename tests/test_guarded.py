"""Checks for guarding return comparisons without weakening the domain."""
from copy import deepcopy
import json
import subprocess

import pytest

from experiments.programs.guarded import rotation
from experiments.programs.path_order import orders
from tools.verify_barrel import verify


def test_masked_rotation_and_shape_errors():
    task = rotation(8)
    a, b = task["left"], task["right"]
    p = dict(order=next(orders(a)), split=0, guarded=True)
    rows = []
    def case(x,y,z,expected):
        assert verify(x,y,z) == expected
        rows.append((json.dumps(dict(left=x,right=y,proof=z)),expected))
    case(a,b,p,True)
    case(a,b,dict(p,split=3),True)
    case(b,a,p,False)
    case(a,b,dict(p,guarded=1),False)
    case(a,b,dict(p,guarded=False),False)
    case(a,b,dict(p,unexpected=0),False)
    case(a,dict(b,ret=[8,"0"]),p,False)
    case(a,dict(b,ret=[1,"0"]),p,False)
    poisoned = deepcopy(a)
    poisoned["ops"][-1][2][1] = "1"
    case(poisoned,b,p,False)
    case(a,poisoned,p,False)
    proc = subprocess.run(["node","tools/verify_barrel.mjs"], text=True, check=True, capture_output=True,
                          input="".join(x+"\n" for x,_ in rows))
    assert proc.stdout.splitlines() == ["VERIFIED" if ok else "REJECTED" for _,ok in rows]


def test_interpreter_width_limit_is_separate():
    pytest.importorskip("z3")
    from experiments.programs.defined import validate_point
    from tools.verify_diagram_set import widths
    row = ["add",8,["%a0","1"],[],0]
    from experiments.programs.trace_proof import at
    p = dict(widths=[8],ops=[row]*256,ret=[8,"%t255"])
    assert at(p,["255"]) == [1,255]+[0]*256
    assert validate_point(p,["255"]) == ((0,)*8,True)
    with pytest.raises(ValueError):
        widths(p)
    with pytest.raises(ValueError):
        validate_point(dict(p,ops=[row]*257),["0"])
