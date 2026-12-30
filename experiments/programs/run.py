"""Run fixed comparisons. Cases are determined entirely by the input ledger."""
import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from contextlib import ExitStack
import gzip
import hashlib
import json
import os
from pathlib import Path
import random
import resource
import subprocess
import sys
from tempfile import TemporaryDirectory
import time

ROOT = Path(__file__).resolve().parents[2]
NEW = ("shift", "cover", "plain")
SOLVERS = ("bitwuzla", "z3", "cvc5")
METHODS = (*NEW, "frozen", "native", *SOLVERS)
LIMIT = 10
STATUS = {"PROVED_EQUAL": 1, "PROVED": 1, "REFUTED": -1, "UNKNOWN": 0}
# 2 is timeout, 3 is an execution/translation failure, 4 a replay failure.
for var in ("RAYON_NUM_THREADS", "OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS",
            "MKL_NUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ[var] = "1"


def dumps(x):
    return json.dumps(x, ensure_ascii=True, separators=(",", ":"), sort_keys=True)


def tasks(path):
    for line in path.open(encoding="utf-8"):
        r = json.loads(line)
        yield r["id"], 0, "value", r["width"], r["left"], r["right"]
        for i, (kind, term) in enumerate(r["guards"], 1):
            yield r["id"], i, kind, r["width"], term, "0"
        if r["mutant_side"] in ("left", "right"):
            yield r["id"], -1, "mutant", r["width"], r[r["mutant_side"]], r["mutant"]


def encode_native(a, b, width):
    from src.parser import parse_pair
    from src.eval_ref import eval_dag_scalar
    from tools.verify_cert_standalone import parse_standalone, eval_const_graph_z
    x, y, names = parse_pair(a, b)
    mask = (1 << width)-1

    def code(g):
        nodes = {}
        enc = []
        for u in g.reachable():
            nd = g.nodes[u]
            nodes[u] = len(nodes)
            enc.append(nd.op)
            if nd.op == "VAR":
                enc.append(names.index(nd.var_name))
            elif nd.op == "CONST":
                enc.append(nd.val & mask)
            elif nd.op in ("SHL", "LSHR"):
                n = eval_const_graph_z(g, nd.rhs, width)
                if n is None or not 0 <= n < width:
                    raise ValueError("invalid shift in native adapter")
                enc.extend((n, nodes[nd.lhs]))
            elif nd.op in ("NEG", "NOT"):
                enc.append(nodes[nd.lhs])
            elif nd.op in ("ADD", "SUB", "MUL", "AND", "OR", "XOR"):
                enc.extend((nodes[nd.lhs], nodes[nd.rhs]))
            else:
                raise ValueError(nd.op)
        if nodes[g.root] != len(nodes)-1:
            raise ValueError("incorrect root")
        return [len(nodes), *enc]

    blocks = [1 << 30, len(names), *code(parse_standalone(a, width)),
              *code(parse_standalone(b, width)), 16]
    rng = random.Random(7811)
    for trial in range(16):
        point = [(0, 1, mask, 1 << (width-1))[trial] if trial < 4 else rng.getrandbits(width)
                 for _ in names]
        blocks.extend(point)
        blocks.extend(eval_dag_scalar(t, point, w=width) for t in (x, y))
    return " ".join(map(str, blocks)).encode()


def response(verdict, reason):
    if verdict not in STATUS or str(reason).startswith("error:"):
        return 3
    if verdict == "UNKNOWN" and any(x in str(reason).lower() for x in ("timeout", "hard_kill")):
        return 2
    return STATUS[verdict]


def single(method, w, left, right):
    cap = 4 << 30
    resource.setrlimit(resource.RLIMIT_AS, (cap, cap))
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    if method in NEW:
        from shiftcert.prove import prove
        start = time.perf_counter_ns()
        p = prove(left, right, w, only=None if method == "shift" else method)
        return dict(status=STATUS[p["status"]], us=(time.perf_counter_ns()-start)//1000,
                    proof=p.get("certificate"), point=p.get("assignment"), limits=p.get("limits"))
    from src import smt
    from src.parser import parse_pair
    a, b, _ = parse_pair(left, right)
    run = getattr(smt, "prove_"+method)
    r = run(a, b, w=w, timeout_ms=1000*LIMIT)
    return dict(status=response(r.verdict, r.reason), us=int(r.elapsed_ms*1000),
                point=r.counterexample, note=r.reason)


def one_subprocess(method, w, a, b, binary):
    try:
        if method == "native":
            p = subprocess.run([binary, str(w)], input=encode_native(a, b, w),
                               capture_output=True, timeout=LIMIT+.15, check=True)
            code, elapsed, carries, over = map(int, p.stdout.split())
            return dict(status=code, us=elapsed, carries=carries, over=over)
        p = subprocess.run([sys.executable, "-B", "-m", "experiments.programs.run", "--child", method],
                           cwd=ROOT, input=dumps([w, a, b]).encode(), capture_output=True,
                           timeout=LIMIT+(2 if method in SOLVERS else .15), check=True)
        return json.loads(p.stdout)
    except subprocess.TimeoutExpired:
        return dict(status=2, us=0, note="wall limit")
    except subprocess.CalledProcessError as e:
        return dict(status=3, us=0, note=e.stderr.decode(errors="replace")[-300:])
    except (ArithmeticError, ValueError, TypeError, LookupError, RecursionError, OSError) as e:
        return dict(status=3, us=0, note=repr(e)[:200])


def check_evidence(method, qid, n, w, a, b, result, directory):
    proof = result.pop("proof", None)
    point = result.pop("point", None)
    if method not in NEW or not (proof or point is not None):
        return
    extra = dict(left=a, right=b, width=w)
    if proof:
        blob = dumps(proof).encode("ascii")
        result.update(rule=proof["rule"], cut=int(proof["cut"]), size=len(blob),
                      digest=hashlib.sha256(blob).hexdigest(), nodes=len(proof.get("nodes", [])),
                      directions=len(proof.get("basis", [])), groups=len(proof.get("groups", [])))
        extra["certificate"] = proof
    else:
        extra["assignment"] = point
    name = qid+"_"+str(n)+"_"+method+".json.gz"
    (directory/name).write_bytes(gzip.compress(dumps(extra).encode(), mtime=0, compresslevel=4))


def chunk(job):
    method, batch, binary, directory = job
    output = []
    with ExitStack() as stack:
        if method == "frozen":
            from scripts.mba_equiv_cli import _CliWorkerSlot
            ipc = stack.enter_context(TemporaryDirectory())
            slot = _CliWorkerSlot(0, Path(ipc))
            stack.callback(slot.close)
        for qid, n, kind, w, a, b in batch:
            if method == "frozen":
                try:
                    response_data, cert = slot.run_task(dict(qid=qid+"_"+str(n), obf=a, out=b,
                                                            width=w, timeout_s=LIMIT, verify_cert=True))
                    status = response(response_data["verdict"], response_data.get("reason"))
                    if status == 1 and (not cert or response_data.get("cert_verified") is not True):
                        status = 4
                    if response_data.get("stage") in ("WORKER_DIED", "WORKER_ERROR"):
                        status = 3
                    r = dict(status=status, us=int(1000*response_data.get("total_wall_ms", 0)),
                             note=response_data.get("reason"), stage=response_data.get("stage"))
                except Exception as exc:
                    r = dict(status=3, us=0, note=repr(exc)[:200])
            else:
                r = one_subprocess(method, w, a, b, binary)
                check_evidence(method, qid, n, w, a, b, r, directory)
            output.append(dict(id=qid, n=n, kind=kind, method=method, **r))
    return output

def replay(data, answers, directory):
    """Read inputs again, including the directions of the two sides."""
    from tools.verify_shift import verify, counterexample
    sources = {(k, n): (w, x, y) for k, n, _, w, x, y in data}
    items = [r for r in answers if r["method"] in NEW and r["status"] in (-1, 1)]
    for start in range(0, len(items), 150):
        group = items[start:start+150]
        lines = []
        for r in group:
            w, x, y = sources[r["id"], r["n"]]
            fn = r["id"]+"_"+str(r["n"])+"_"+r["method"]+".json.gz"
            value = json.loads(gzip.decompress((directory/fn).read_bytes()))
            if (value["left"], value["right"], value["width"]) != (x, y, w):
                raise ValueError("input mismatch")
            if r["status"] == 1:
                proof = value["certificate"]
                blob = dumps(proof).encode()
                py = verify(x, y, w, proof) and hashlib.sha256(blob).hexdigest() == r["digest"]
            else:
                py = counterexample(x, y, w, value["assignment"])
            r["python"] = int(py)
            lines.append(dumps(value))
        p = subprocess.run(["node", str(ROOT/"tools/verify_shift.mjs"), "--jsonl"], check=True,
                           input="\n".join(lines)+"\n", capture_output=True, text=True, timeout=180)
        for r, s in zip(group, p.stdout.splitlines(), strict=True):
            r["js"] = int(s == "VERIFIED")
            if not (r["js"] and r["python"]):
                r["status"] = 4


def execute(opts):
    data = list(tasks(opts.inputs))
    if not data or len({(r[0], r[1]) for r in data}) != len(data):
        raise ValueError("empty or duplicate tasks")
    out = opts.output
    out.mkdir(parents=True, exist_ok=True)
    if "native" in opts.methods and (not opts.native or not opts.native.exists()):
        raise ValueError("supply --native PATH")
    evidence = out/"evidence"
    evidence.mkdir(exist_ok=True)
    for method in opts.methods:
        path = out/(method+".jsonl")
        if path.exists():
            raise FileExistsError(path)
        results = []
        block = 16 if method == "frozen" else 4
        batches = [(method, data[i:i+block], opts.native, evidence) for i in range(0, len(data), block)]
        t0 = time.monotonic()
        with ProcessPoolExecutor(opts.jobs) as pool, (out/(method+".partial")).open("w") as f:
            for i, batch in enumerate(pool.map(chunk, batches)):
                for r in batch:
                    print(dumps(r), file=f)
                results.extend(batch)
                f.flush()
                if i % 40 == 39:
                    print(method, len(results), "of", len(data), flush=True)
        if method in NEW:
            replay(data, results, evidence)
        with path.open("x") as f:
            for r in results:
                print(dumps(r), file=f)
        print(method, round(time.monotonic()-t0, 2),
              Counter(("mutant" if r["n"] < 0 else "value" if not r["n"] else "flag", r["status"])
                      for r in results), flush=True)


def main():
    if len(sys.argv) == 3 and sys.argv[1] == "--child" and sys.argv[2] in (*NEW, *SOLVERS):
        print(dumps(single(sys.argv[2], *json.load(sys.stdin))))
        return
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("inputs", type=Path)
    ap.add_argument("output", type=Path)
    ap.add_argument("--native", type=Path)
    ap.add_argument("--jobs", type=int, default=6)
    ap.add_argument("--methods", choices=METHODS, nargs="+", default=METHODS)
    execute(ap.parse_args())


if __name__ == "__main__":
    main()
