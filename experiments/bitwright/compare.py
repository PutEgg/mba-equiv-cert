"""Compare the unmodified Bitwright NativeProver on supplied pairs.

For each pair, parse and encode the two DAGs without calling the simplifier.
Check the adapter on 16 assignments per pair with a different parser and
scalar evaluator. The value checks are only translation checks.
"""
import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
import hashlib
import json
import os
import random
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT))
for k in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[k] = "1"

from src.eval_ref import eval_dag_scalar
from src.parser import parse_pair
from tools.verify_cert_standalone import parse_standalone, eval_const_graph_z

MASK = (1 << 64) - 1


def encode(g, names):
    indices = {}
    tokens = []
    for u in g.reachable():
        nd = g.nodes[u]
        indices[u] = len(indices)
        if nd.op == "VAR":
            tokens.extend(("VAR", names.index(nd.var_name)))
        elif nd.op == "CONST":
            tokens.extend(("CONST", nd.val & MASK))
        elif nd.op in ("NOT", "NEG"):
            tokens.extend((nd.op, indices[nd.lhs]))
        elif nd.op in ("SHL", "LSHR"):
            n = eval_const_graph_z(g, nd.rhs, 64)
            if n is None or not 0 <= n < 64:
                raise ValueError("Expected a fixed shift below the width")
            tokens.extend((nd.op, n, indices[nd.lhs]))
        elif nd.op in ("ADD", "SUB", "MUL", "AND", "OR", "XOR"):
            tokens.extend((nd.op, indices[nd.lhs], indices[nd.rhs]))
        else:
            raise ValueError(nd.op)
    if indices[g.root] != len(indices) - 1:
        raise ValueError("Root order")
    return [len(indices), *tokens]


def payload(row):
    if row["width"] != 64:
        raise ValueError("This comparison is 64-bit only")
    a, b = (parse_standalone(row[key], 64) for key in ("obf", "out"))
    names = sorted(a.var_set | b.var_set)
    x, y, reference_names = parse_pair(row["obf"], row["out"])
    if set(names) != set(reference_names):
        raise ValueError("Variable sets disagree")
    tokens = [len(names), *encode(a, names), *encode(b, names), 16]
    seed = hashlib.sha256((row["obf"] + "\0" + row["out"]).encode()).digest()
    rng = random.Random(int.from_bytes(seed[:8], "big"))
    for i in range(16):
        vector = [[0, MASK, 1, 1 << 63][i] if i < 4 else rng.getrandbits(64) for _ in names]
        env = [vector[names.index(name)] for name in reference_names]
        tokens.extend(vector)
        tokens.extend((eval_dag_scalar(x, env, w=64), eval_dag_scalar(y, env, w=64)))
    return " ".join(map(str, tokens))


def run_pair(job):
    binary, row = job
    msg = payload(row)
    result = []
    for exponent in (20, 30):
        try:
            p = subprocess.run([binary], input=f"{1 << exponent} {msg}\n", text=True,
                               timeout=10.15, capture_output=True, check=True)
        except subprocess.TimeoutExpired:
            result.extend((2, 0, 0))
            continue
        verdict, micros, carry, over = map(int, p.stdout.split())
        if verdict not in (-1, 0, 1) or carry not in (0, 1) or over not in (0, 1):
            raise ValueError("Unexpected NativeProver result")
        result.extend((3 if micros > 10_000_000 else verdict, carry, over))
    return result


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--binary", type=Path, default=HERE / "target/release/compare-mba")
    ap.add_argument("--input", type=Path, nargs="+",
                    default=[ROOT / "data/third_party/mba_obfuscator/e2_64.jsonl"])
    ap.add_argument("--workers", type=int, choices=range(1, 9), default=8)
    ap.add_argument("--output", type=Path)
    args = ap.parse_args()
    if args.output and args.output.exists():
        ap.error("Choose a new path")
    pairs = [json.loads(s) for path in args.input for s in path.read_bytes().splitlines() if s.strip()]
    binary = str(args.binary.resolve(strict=True))
    if not pairs:
        ap.error("Empty input")
    with ProcessPoolExecutor(args.workers) as pool:
        results = []
        for i, record in enumerate(pool.map(run_pair, ((binary, r) for r in pairs), chunksize=4), 1):
            results.append(record)
            if i % 200 == 0:
                print(f"{i}/{len(pairs)}", file=sys.stderr, flush=True)
    for i, exponent in [(0, 20), (3, 30)]:
        print(f"2^{exponent} steps", Counter(r[i] for r in results),
              "carries", sum(r[i+1] for r in results), "over_budget", sum(r[i+2] for r in results))
    if args.output:
        with args.output.open("x", encoding="ascii") as out:
            json.dump(results, out, separators=(",", ":"))
            out.write("\n")


if __name__ == "__main__":
    main()
