#!/usr/bin/env python3
"""Source-only search for an affine expression with at most two features.

Use 330 recursive generator sources. Never pass a reference expression to
the search. Verify one solution per successful source on the original DAGs.
"""
from argparse import ArgumentParser
from concurrent.futures import ProcessPoolExecutor
from hashlib import sha256
from itertools import combinations, product
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from experiments.characteristic import candidates, select, evaluate
from experiments.check_sets import check, separators
from experiments.sparse import decide, centered, dot
from experiments.suffix import E2, SHA
from tools.verify_cert_standalone import verify_a6_certificate, verify_atoms_and_derivations

SIGNS = {"AND": "&", "XOR": "^", "OR": "|", "ADD": "+", "SUB": "-", "MUL": "*", "SHL": "<<"}


def compile_pair(left, right, w):
    from src.joint.a6_cert import prove_a6_certified
    from src.parser import parse_pair
    a, b, _ = parse_pair(left, right)
    result = prove_a6_certified(a, b, w=w)
    if result.verdict != "PROVED_EQUAL":
        raise ValueError(f"Compilation or final check failed: {result.verdict} {result.reason}")
    cert = result.cert_obj
    if not verify_a6_certificate(left, right, w, cert).ok:
        raise ValueError("Rejected carry certificate")
    return cert


def dictionary(left, w):
    """All variable and binary bitwise proper subterms in first DAG order.

    Use a self-pair for a checked source compilation, never the supplied
    target. Keep the first expression for each distinct compiled atom ID.
    """
    cert = compile_pair(left, left, w)
    names = cert["var_names"]
    pool, _, err = verify_atoms_and_derivations(cert["atoms"], cert["derivations"], len(names), w)
    if err:
        raise ValueError(err)
    dag, notes = cert["dag1"], cert["node_proofs_1"]
    root = dag["root"]
    strings, features = {}, {}
    for node in dag["nodes"]:
        j, op, u, v = (node[k] for k in ("id", "op", "lhs", "rhs"))
        if op == "VAR":
            strings[j] = names[u]
        elif op == "CONST":
            strings[j] = str(node["val"])
        elif op in ("NEG", "NOT"):
            strings[j] = "(" + ("-" if op == "NEG" else "~") + strings[u] + ")"
        else:
            strings[j] = "("+strings[u]+SIGNS[op]+strings[v]+")"
        if j != root and op in ("VAR", "AND", "OR", "XOR"):
            features.setdefault(notes[str(j)]["bit_atom"], strings[j])
    form = notes[str(root)]["weighted"]
    coeff = dict(form["terms"])
    if not set(coeff) <= set(features):
        raise ValueError("Top-level expression not covered by dictionary")
    target = [form["K"]] + [coeff.get(j, 0) for j in features]
    return [pool[j] for j in features], list(features.values()), target, len(dag["nodes"]), names


def render(text, idx, coeffs, offset, w):
    def signed(x):
        return x-(1 << w) if x >= (1 << (w-1)) else x
    terms = [str(signed(offset))] if offset else []
    for j, c in zip(idx, coeffs, strict=True):
        c = signed(c)
        if c:
            terms.append(text[j] if c == 1 else f"({c}*{text[j]})")
    return "+".join(terms) or "0"


def separate(left, right, assignment, width):
    """Check an actual disagreement by reparsing both expressions."""
    from src.eval_ref import eval_dag_scalar
    from src.parser import parse_pair
    x, y, order = parse_pair(left, right)
    env = [assignment[v] for v in order]
    if eval_dag_scalar(x, env, w=width) == eval_dag_scalar(y, env, w=width):
        raise ValueError("Subterm-only false positive did not replay")


def search(job, details=False):
    index, left, w = job
    mask = (1 << w)-1
    atoms, text, target, original, names = dictionary(left, w)
    samples, _ = candidates(atoms, w)
    raw = list(samples)
    b = [raw[i] for i, _ in select(raw, w)]
    points = [samples[row] for row in b]
    if check(points, atoms, w)[0] != len(b):
        raise ValueError("Incomplete tests")
    separators(b, w)
    streams = sorted({s for a in atoms for s in a.streams})
    corners = [evaluate(atoms, w, p) for p in product((0, mask), repeat=len(streams))]

    def system(rows):
        values = [dot(row, target, mask) for row in rows]
        return centered([row[1:] for row in rows], values, w)

    cols, goal = system(b)
    ref, ref_goal = system(corners)
    total = feasible = corner_yes = 0
    first = None
    minimum = corner_min = -1
    failures = []
    corner_first_wrong = 0
    for size in (0, 1, 2):
        for subset in combinations(range(len(atoms)), size):
            total += 1
            ok, witness = decide([cols[j] for j in subset], goal, w)
            co, candidate = decide([ref[j] for j in subset], ref_goal, w)
            feasible += int(ok)
            corner_yes += int(co)
            if co and (not ok or corner_min < 0):
                offset = (dot(corners[0], target, mask) -
                          dot([corners[0][j+1] for j in subset], candidate, mask)) & mask
                failed = next((point for point, row in zip(points, b, strict=True)
                               if (offset + dot([row[j+1] for j in subset], candidate, mask))
                               & mask != dot(row, target, mask)), None)
                if failed is not None:
                    wrong = render(text, subset, candidate, offset, w)
                    assignment = {names[s]: x for s, x in zip(streams, failed, strict=True)}
                    separate(left, wrong, assignment, w)
                    if not ok:
                        failures.append((wrong, assignment))
                elif not ok:
                    raise ValueError("Missing concrete failure on infeasible support")
                if corner_min < 0:
                    corner_min = size
                    corner_first_wrong = int(failed is not None)
            if ok and not co:
                raise ValueError("A valid expression failed on a concrete corner")
            if ok and first is None:
                minimum = size
                offset = (dot(b[0], target, mask) -
                          dot([b[0][j+1] for j in subset], witness, mask)) & mask
                first = render(text, subset, witness, offset, w)
    nodes = 0
    if first is not None:
        cert = compile_pair(left, first, w)
        nodes = len(cert["dag2"]["nodes"])
        if len(cert["dag1"]["nodes"]) != original:
            raise ValueError("Source DAG size changed")
    if len(failures) != corner_yes-feasible:
        raise ValueError("Mismatch in number of concrete witnesses")
    data = [index, len(atoms), len(b), total, feasible, corner_yes, minimum, corner_min,
            original, nodes, len(streams), corner_first_wrong]
    return (data, first, failures) if details else (data, first)


def inspect(job):
    return search(job, details=True)


FIELDS = "row,features,tests,supports,feasible,corners,minimum,corner_min,source_nodes,result_nodes,inputs,corner_first_wrong"


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--workers", type=int, choices=range(1, 9), default=4)
    ap.add_argument("--output", type=Path, help="New CSV with numerical results")
    ap.add_argument("--pairs", type=Path, help="Write proposed pairs to a new JSONL for external replay")
    ap.add_argument("--errors", type=Path, help="New JSONL with witnessed failures on infeasible supports")
    args = ap.parse_args()
    paths = [p.resolve() for p in (args.output, args.pairs, args.errors) if p]
    if any(p.exists() for p in paths) or len(set(paths)) != len(paths):
        ap.error("Use distinct new files")
    if sha256(E2.read_bytes()).hexdigest() != SHA:
        raise ValueError("Unexpected generator inputs")
    jobs = [(i, r["obf"], r["width"]) for i, line in enumerate(E2.read_bytes().splitlines())
            if (r := json.loads(line))["qid"].startswith("E2:rec:")]
    if len(jobs) != 330:
        raise ValueError("Expected 330 recursive sources")
    reports, pairs, errors = [], [], []
    with ProcessPoolExecutor(args.workers) as pool:
        for (idx, left, w), (data, expr, failures) in zip(jobs, pool.map(inspect, jobs), strict=True):
            if data[0] != idx:
                raise ValueError("Wrong input order")
            reports.append(data)
            errors.extend({"obf": left, "out": out, "width": w, "witness": env, "row": idx}
                          for out, env in failures)
            if expr is not None:
                pairs.append({"obf": left, "out": expr, "width": w})
            if len(reports) % 30 == 0:
                print(f"{len(reports)}/{len(jobs)}", file=sys.stderr, flush=True)
    print(len(pairs), "sources with a solution,", sum(r[3] for r in reports), "supports,",
          sum(r[4] for r in reports), "feasible,", sum(r[5] for r in reports), "pass uniform inputs")
    if args.output:
        with args.output.open("x", encoding="ascii", newline="\n") as f:
            f.write(FIELDS+"\n")
            for row in reports:
                f.write(",".join(map(str, row))+"\n")
    for path, results in ((args.pairs, pairs), (args.errors, errors)):
        if not path:
            continue
        with path.open("x", encoding="ascii", newline="\n") as f:
            for pair in results:
                f.write(json.dumps(pair, separators=(",", ":"))+"\n")


if __name__ == "__main__":
    main()
