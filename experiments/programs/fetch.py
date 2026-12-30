"""Materialize only source files from pinned public GitHub archives. No builds or hooks."""
from pathlib import Path, PurePosixPath
import argparse
import hashlib
import json
import re
import shutil
import subprocess
import tarfile

HERE = Path(__file__).resolve().parent


def load(path):
    jobs = json.loads(Path(path).read_text("utf8"))
    for j in jobs:
        if not (re.fullmatch("[0-9a-f]{40}", j["rev"]) and re.fullmatch(r"[\w.-]+/[\w.-]+", j["repo"])
                and re.fullmatch("[a-z0-9]+", j["id"])):
            raise ValueError("bad revision or repository")
    return jobs


def materialize(entry, root):
    base = root / entry["id"]
    if base.exists():
        raise FileExistsError(base)
    raw = root / (entry["id"]+".tar.gz")
    url = "https://codeload.github.com/"+entry["repo"]+"/tar.gz/"+entry["rev"]
    if not raw.is_file():
        tmp = raw.with_suffix(".part")
        subprocess.run(["curl", "--proto", "=https", "-fsSL", "--retry", "3", "--max-time", "600",
                        "--output", str(tmp), url], check=True)
        tmp.rename(raw)
    with raw.open("rb") as f:
        checksum = hashlib.file_digest(f, "sha256").hexdigest()
    base.mkdir()
    count = 0
    total = 0
    with tarfile.open(raw, "r:gz") as archive:
        for info in archive:
            member = PurePosixPath(info.name)
            if member.is_absolute() or ".." in member.parts or "\\" in info.name:
                raise ValueError("invalid archive path")
            if not member.parts or not member.parts[0].endswith("-"+entry["rev"]):
                raise ValueError("unexpected archive root")
            if not info.isfile() or len(member.parts) < 2 or member.suffix.lower() not in (
                    ".h", ".c", ".inl", ".cc", ".hh", ".hpp", ".cpp", ".inc", ".def", ".prebuilt"):
                continue
            dest = base.joinpath(*member.parts[1:])
            total += info.size
            if info.size > 40_000_000 or total > 800_000_000:
                raise ValueError("archive limit")
            dest.parent.mkdir(parents=True, exist_ok=True)
            with archive.extractfile(info) as src, dest.open("xb") as dst:
                shutil.copyfileobj(src, dst)
            count += 1
    if entry["id"] == "png" and not (base/"pnglibconf.h").is_file():
        # The pinned libpng revision ships this file at the repository root.
        choices = [base/"scripts/pnglibconf.h.prebuilt", base/"pnglibconf.h.prebuilt"]
        (prebuilt,) = [p for p in choices if p.is_file()]
        shutil.copyfile(prebuilt, base/"pnglibconf.h")
    return dict(project=entry["id"], rev=entry["rev"], sha256=checksum, files=count)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("manifest", type=Path)
    ap.add_argument("root", type=Path)
    opts = ap.parse_args()
    opts.root.mkdir(parents=True, exist_ok=True)
    with (opts.root/"archives.jsonl").open("a", encoding="utf8") as dst:
        for row in load(opts.manifest):
            if (opts.root/row["id"]).is_dir():
                continue
            result = materialize(row, opts.root)
            print(json.dumps(result, sort_keys=True), file=dst, flush=True)
            print(row["id"], result["files"], flush=True)


if __name__ == "__main__":
    main()
