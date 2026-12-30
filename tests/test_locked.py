"""Preflight tests use only generated terms and fixed digests."""
import signal
import pytest

pytest.importorskip("resource")
pytest.importorskip("z3")

from experiments.programs import locked, blind, trace_search
from experiments.shift_example import bundle
from tools.verify_trace import substitute, verify


def test_refinement_records_last_size(monkeypatch):
    # Force several counterexample steps. Accumulating the sizes of
    # intermediate modules would reject the final, full-size proposal.
    msg = bundle(4)
    p = msg["program"]
    q = substitute(p,0)
    t = dict(left=p,right=q,site=0,pair=blind.fingerprint(p,q))
    monkeypatch.setattr(trace_search,"points",lambda ns: [["0","0"]])
    monkeypatch.setattr(trace_search,"neighbours",lambda pt,ns: [])
    old = signal.signal(signal.SIGALRM,blind.alarm)
    result = {}
    try:
        proof = blind.propose(t,"difference",result)
    finally:
        signal.setitimer(signal.ITIMER_REAL,0)
        signal.signal(signal.SIGALRM,old)
    assert result["k"]==4 and result["log_card"]==16
    assert result["word"]==result["flag"]==5
    assert (result["low"],result["high"])==(0,4)
    proof["certificate"].update(order=msg["certificate"]["order"],split=0)
    checked = verify(**proof)
    assert all(checked[k]==result[k] for k in blind.METRICS)


def test_priorities_and_typed_exclusions():
    old,legacy = locked.exclusions()
    assert (len(old),len(legacy))==(73,1347)
    sample = dict(left=[],right=[],wave="J",blocks=1,stage="early",site=0,
                  eligible_trace=True,pair=blind.fingerprint([],[]))
    data = [dict(sample,id=str(k)) for k in range(6)]
    data[1]["blocks"] = 2
    data[2].update(stage="optimized",blocks=3)
    data[3]["wave"] = "K"
    data[4]["eligible_trace"] = False
    data[5]["pair"] = min(old)
    assert [r["decision"] for r in locked.select(list(reversed(data)))]==[
        "duplicate","keep","duplicate","duplicate","size","prior"]


def test_legacy_exclusion(monkeypatch):
    monkeypatch.setattr(locked,"exclusions",lambda: (set(),{blind.fingerprint(12,[],[])}))
    t = dict(left=[],right=[],wave="J",blocks=1,stage="early",site=0,
             eligible_trace=True,pair=blind.fingerprint([],[]),id="1")
    assert locked.select([t])[0]["decision"]=="prior"
