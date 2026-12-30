"""Check that source-only unranking produces each actual minimum once."""
from collections import Counter
from itertools import combinations

import pytest

pytest.importorskip("resource")
from experiments.programs.basis_count import count, diagram_histogram
from experiments.programs.path_order import orders
from experiments.programs.sample_basis import Sampler
from experiments.programs.step_family import census, ideal
from experiments.programs.trace_proof import at
from experiments.shift_example import bundle
from tools.verify_diagram_set import generators
from tools.verify_trace import substitute


@pytest.mark.parametrize("w,index", [(2,0),(2,1),(3,1)])
def test_unrank_all(w,index):
    msg = bundle(w)
    p = msg["program"]
    tests = [(str(x),str(c)) for c in range(w) for x in range(1<<w)]
    rows = [at(p,list(t)) for t in tests]
    expected = set()
    hist = Counter()
    for group in combinations(range(len(tests)),4):
        if generators([rows[i] for i in group],w)[1]!=4*w:
            continue
        expected.add(tuple(sorted(tests[i] for i in group)))
        hist[sum(int(tests[i][0])>=1<<(w-1) and int(tests[i][1])>0 for i in group)]+=1
    order = next(orders(p))
    pts = msg["certificate"]["points"]
    t = dict(left=p,site=0,right=substitute(p,0))
    h,_,_ = diagram_histogram(t,pts,order,index)
    poly,_,_,_ = count(h,4)
    assert poly==[hist[n] for n in range(5)]
    s = Sampler(p,pts,order,index)
    try:
        assert s.total==len(expected)==sum(poly)
        assert {tuple(map(tuple,s.sample(i))) for i in range(s.total)}==expected
        for i in [-1,True,s.total]:
            with pytest.raises(ValueError):
                s.sample(i)
    finally:
        s.close()


def test_unrank_rechecks_initial_points():
    msg = bundle(4)
    p = msg["program"]
    pts = msg["certificate"]["points"]
    for old in (pts[:-1],pts+[pts[0]]):
        with pytest.raises(ValueError):
            Sampler(p,old,next(orders(p)),1)


def test_full_census():
    for m in range(4,8):
        rows = ideal(m)
        sizes = Counter()
        for group in combinations(range(2*m),5):
            if generators([rows[i] for i in group],2*m)[1]==9*m-1:
                sizes[sum(i>m for i in group)] += 1
                assert {m,2*m-1}<=set(group)
        got = census(rows,m)
        assert sizes=={2:got["two"],3:got["three"]}
    assert census(ideal(32),32)["total"]==14880
