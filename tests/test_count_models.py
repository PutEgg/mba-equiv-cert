"""The two exact counters must agree even on regions with an empty domain."""
import pytest
from experiments.programs.audit_models import audit
from experiments.programs.count_models import exact
from experiments.programs.rotation_grid import audit as grid_audit, crossing
from experiments.programs.path_order import orders
from tools.verify_barrel import verify


def test_truth_tables():
    assert audit() == (125,25*sum(1 << (3*n) for n in range(1,6)))


def test_periods_and_cut_counts():
    assert grid_audit(2) == (6,1024,20,2)
    assert grid_audit(3) == (12,131072,924,3)
    for t in (2,3):
        row = crossing(t)
        a,b,n = row["left"],row["right"],row["width"]
        order = next(orders(a))
        assert verify(a,b,dict(order=order,split=0,guarded=True))
        total,_ = exact(a,b,order,2)
        assert total["live"] == n*(1<<n) == total["target"]-total["gain"]
        assert total["lost"] == total["different"] == 0
        with pytest.raises(ValueError):
            exact(a,b,order,7)
        with pytest.raises(ValueError):
            exact(a,b,order[:-1])
