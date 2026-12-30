"""Paired controls. Every false equality has one and only one bad 64-bit word."""
from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.replay_paper import check_batch
from scripts.run_08b_exam import run_cli_batch_pass, compute_obf_hash


def pairs(n=64, w=64):
    rows = []
    top = 1 << (w-1)

    def delta(a):
        return f"((~((x-{a})|({a}-x)))&{top})"

    def point(i):
        return int.from_bytes(sha256(f"one-word-{i}".encode()).digest(), "big") % (1 << w)

    for i in range(n):
        a = point(2*i)
        b = point(2*i+1)
        if a == b:
            raise ValueError("Degenerate control")
        for valid in [True, False]:
            left = f"{delta(a)}&{delta(b if valid else a)}"
            rows.append(dict(qid=str(len(rows)), width=w, obf=left, out="0",
                             obf_hash=compute_obf_hash(left), valid=valid, a=a))
    return rows


def run():
    summary = {}
    rows = pairs()
    for off in (False, True):
        with TemporaryDirectory(prefix="mba-one-word-") as td:
            p = Path(td)
            proofs = p / "certs.gz"
            out, _ = run_cli_batch_pass(rows, p / "verdicts.jsonl", proofs, 4, 10.,
                                         allow_uncertified=False, disable_entry_probes=off)
            n = check_batch(rows, out, proofs)
            tally = Counter()
            for row in rows:
                r = out[row["qid"]]
                label = "equal" if row["valid"] else "one_error"
                v = r["verdict"]
                if v == "REFUTED":
                    if row["valid"] or r["counterexample"] != {"x": row["a"]}:
                        raise ValueError("Invalid separating assignment")
                elif v == "PROVED_EQUAL":
                    if not row["valid"] or not r.get("certified") or r["total_wall_ms"] > 10000:
                        raise ValueError("Invalid or late positive")
                elif v != "UNKNOWN":
                    raise ValueError("Invalid verdict")
                tally[f"{label}/{v}/{r['stage']}"] += 1
            summary["off" if off else "on"] = dict(checked=n, outcomes=dict(tally))
    return summary


if __name__ == "__main__":
    args = ArgumentParser(description=__doc__)
    args.add_argument("--output", type=Path)
    opt = args.parse_args()
    data = json.dumps(run(), sort_keys=True, indent=2)
    print(data)
    if opt.output:
        with opt.output.open("x", encoding="ascii", newline="\n") as f:
            f.write(data + "\n")
