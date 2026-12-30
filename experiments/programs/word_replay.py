"""Post-F kernel replays. Prove exactly the original theorem on the original points."""
from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
import csv
from pathlib import Path
import json
import os
import subprocess

from .kernel import audit, digest, finite
from .post_e import index
from .run import ROOT
from .trace_proof import render
from .typed import check, statement
from .whole_lean import full_statement

ENUM = ("0270f681", "4116cca3", "b8f654ca")


def verify(t):
    folder, seconds, group, uid, original, code, flags, cases, points = t
    header = original[original.index("theorem "):original.index("  bv_decide (config")]
    name = header.split()[1]
    check(code.count(header) == 1 and code.endswith("#print axioms "+name+"\n"), "changed statement")
    check(not any(s in code for s in ("bv_decide", "sorry", "admit", "native_decide", "axiom ")), "tactic")
    f = folder/(name+".lean")
    f.write_bytes(code.encode("utf-8"))
    try:
        p = subprocess.run(["lean", "-j1", "-s", "8192" if cases else "65536", f.name], cwd=folder,
                           capture_output=True, text=True, timeout=seconds)
        log = p.stdout+p.stderr
        axioms = audit(name, log) if p.returncode == 0 else None
    except subprocess.TimeoutExpired:
        log, axioms = "timeout", None
    f.with_suffix(".log").write_text(log, encoding="utf8")
    print(group, uid[:8], axioms, flush=True)
    return dict(group=group, id=uid, flags=flags, kernel=int(axioms is not None), cases=cases,
                payload=points, original=digest(original), statement=digest(header), proof=digest(code),
                axioms=" ".join(axioms) if axioms is not None else "")


def patched(original, tactic):
    return ("import Word\nimport Columns\n"+original.split("  bv_decide (config", 1)[0]+
            tactic.rstrip()+"\n"+original[original.index("#print axioms "):])


def jobs(opt, out):
    if opt.part == "finite":
        hints = {key: None for key in ENUM}
    else:
        from .word_hints import WHOLE, TRACE
        hints = WHOLE
    count = 0
    for group, folder, gen in [("literal", "typed", statement), ("runtime", "typed-runtime", full_statement)]:
        for uid, t in index(opt.wave/folder/"terms.jsonl").items():
            if uid[:8] not in hints:
                continue
            original = gen(t)
            check(original == (opt.wave/folder/("Check"+uid+".lean")).read_bytes().decode(), "different source")
            size = 1 << t["lhs"]["inputs"][0] if opt.part == "finite" else 0
            code = finite(t) if size else patched(original, hints[uid[:8]])
            yield out, opt.seconds, group, uid, original, code, t["flags"], size, ""
            count += 1
    check(count == len(hints), "wrong whole selection")
    if opt.part == "finite":
        return
    count = 0
    with (opt.wave/"refinement/refine.csv").open(encoding="ascii") as fp:
        rows = {r["id"]: r for r in csv.DictReader(fp)}
    for group in ["sign", "runtime"]:
        for uid, t in index(opt.wave/group/"inputs.jsonl").items():
            if uid[:8] not in TRACE:
                continue
            folder = opt.wave/"refinement"/uid
            payload = (folder/"points.json").read_bytes().decode()
            check(digest(payload) == rows[uid]["payload"], "changed candidate points")
            original, name, equations = render(t["left"], json.loads(payload))
            check(original == (folder/(name+".lean")).read_bytes().decode() and
                  digest(original) == rows[uid]["lean"] and equations == int(rows[uid]["equations"]),
                  "changed span problem")
            code = patched(original, TRACE[uid[:8]])
            yield out, opt.seconds, "trace", uid, original, code, 0, 0, digest(payload)
            count += 1
    check(count == len(TRACE), "wrong trace selection")


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("wave", type=Path)
    ap.add_argument("output", type=Path)
    ap.add_argument("--part", choices=["finite", "word"], required=True)
    ap.add_argument("--jobs", type=int, default=3)
    ap.add_argument("--seconds", type=int, default=5400)
    opt = ap.parse_args()
    out = opt.output.resolve()
    out.mkdir(exist_ok=False, parents=True)
    os.environ["LEAN_PATH"] = str(out)
    for stem in (["Finite"] if opt.part == "finite" else ["Word", "Columns"]):
        (out/(stem+".lean")).write_bytes((ROOT/"formal"/(stem+".lean")).read_bytes())
        subprocess.run(["lean", "-o", stem+".olean", stem+".lean"], cwd=out, check=True)
    with ThreadPoolExecutor(opt.jobs) as pool:
        data = list(pool.map(verify, list(jobs(opt, out))))
    with (out/"proofs.csv").open("x", encoding="ascii", newline="") as fp:
        table = csv.DictWriter(fp, fieldnames=list(data[0]), lineterminator="\n")
        table.writeheader()
        table.writerows(data)
    check(all(x["kernel"] for x in data), "at least one proof failed")


if __name__ == "__main__":
    main()
