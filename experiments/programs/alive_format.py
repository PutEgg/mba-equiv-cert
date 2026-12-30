"""After F, isolate two LLVM metadata and parser compatibility issues.

Keep the original rows. For the stack input only, remove the unsupported
TBAA struct attachment of llvm.memcpy. For a parse error outside the
selected target, isolate the target with LLVM 18 and recheck the entire
typed body. No other transformation or filtering is performed.
"""
from argparse import ArgumentParser
import csv
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess

from .alive import read, validate
from .typed import LLVM, check


def run(opts):
    out = opts.output.resolve()
    out.mkdir(exist_ok=False, parents=True)
    names = {r["id"]: r["function"] for r in read(opts.selection/"literal/inputs.jsonl")}
    goals = {r["id"]: r["rhs"] for r in read(opts.selection/"literal/terms.jsonl")}
    cases = []
    for group in ("clean", "stack"):
        root = getattr(opts, group).resolve()
        files = {sha256(f.read_bytes()).hexdigest(): f for f in (root/"modules").glob("*.ll")}
        with (root/"alive.csv").open(encoding="ascii", newline="") as f:
            failed = [r for r in csv.DictReader(f) if r["status"] == "error"]
        folder = out/group
        folder.mkdir()
        for row in failed:
            uid = row["id"]
            name = names[uid]
            src, tgt = files[row["src"]], files[row["tgt"]]
            log = (root/"logs"/(uid+".txt")).read_text(encoding="utf8")
            removed = 0
            if "icmp constexprs are no longer supported" in log:
                strategy = "extract"
                check(tgt.name in log, "unrecognized module error")
                temporary = folder/(uid+".ll")
                subprocess.run(["llvm-extract-18", "-S", "--func="+name, str(tgt), "-o", str(temporary)],
                               capture_output=True, timeout=60, check=True)
                lib = LLVM()
                with lib.read(temporary.read_bytes()) as m:
                    check(json.loads(json.dumps(lib.function(m, name, runtime=True))) == goals[uid],
                          "changed selected operations")
                tgt = temporary
            elif group == "stack" and "Unsupported metadata: 5" in log:
                strategy = "metadata"
                buf, removed = re.subn(rb"(?m)^([ \t]+(?:tail )?call void @llvm\.memcpy\.[^\n\"]*?), "
                                       rb"!tbaa\.struct ![0-9]+(?=,|$)", rb"\1", src.read_bytes())
                check(removed, "missing metadata")
                src = folder/(uid+".ll")
                src.write_bytes(buf)
            else:
                raise ValueError("unexpected format error")
            item = (uid, name, src, tgt, sha256(src.read_bytes()).hexdigest(), sha256(tgt.read_bytes()).hexdigest())
            result = validate((item, opts.validator.resolve(), folder, opts.library))
            print(group, name, strategy, result["status"], flush=True)
            cases.append(dict(group=group, method=strategy, removed=removed, **result))
    with (out/"format.csv").open("x", encoding="ascii", newline="") as fp:
        writer = csv.DictWriter(fp, fieldnames=["group", "method", "removed", "id", "src", "tgt", "status", "us"],
                                lineterminator="\n")
        writer.writeheader()
        writer.writerows(cases)


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    for key in ("selection", "clean", "stack", "validator", "output"):
        ap.add_argument(key, type=Path)
    ap.add_argument("--library", type=Path)
    run(ap.parse_args())
