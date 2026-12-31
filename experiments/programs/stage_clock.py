"""Small diagnostic for a changed bitcode digest. Never modifies the primary records."""
from argparse import ArgumentParser
from datetime import datetime, timezone
import os
from pathlib import Path
import subprocess

from .extract import opt
from .path_study import NAME
from .publish import read, require, write
from .stages import FLAGS, digest, manifest

FIELDS = "project unit trial epoch bitcode text normalized dates times".split()


def compare(src,rep):
    a,b=(read(folder/"stages/units.jsonl") for folder in (src,rep))
    chosen = {t["id"]:t for t in manifest()}
    rows = []
    for x,y in zip(a,b,strict=True):
        if x==y:
            continue
        require(x["bc"]!=y["bc"] and dict(x,bc=y["bc"])==y and
                not (x["counts"].get("driver_changed") or x["counts"].get("pass_changed")),
                "unexplained change in extraction")
        project = x["project"]
        item = chosen[project]
        name = x["unit"]
        args = ["-c" if t=="-S" else t for t in FLAGS]
        options = ["--sysroot="+os.environ["SYSROOT"]] if os.getenv("SYSROOT") else []
        cmd = ["clang-18",*options,*args,*item["args"],name,"-o","-"]
        records = []
        for folder in (src,rep):
            root = folder/"sourcesL"/project
            data = (root/name).read_bytes()
            require(digest(data)==x["sha256"] and b"__TIME__" in data,"source timestamp")
            for epoch in (1735689600,1735689661):
                env = dict(os.environ,SOURCE_DATE_EPOCH=str(epoch),TZ="UTC")
                bc = subprocess.run(cmd,cwd=root,env=env,capture_output=True,check=True,timeout=180).stdout
                ir = opt(bc,root,NAME)
                clock = datetime.fromtimestamp(epoch,timezone.utc).strftime("%H:%M:%S").encode()
                tick = ir.count(clock)
                require(tick,"no corresponding timestamp")
                records.append(dict(project=project,unit=name,trial=len(records)+1,epoch=epoch,
                                    bitcode=digest(bc),text=digest(ir),
                                    normalized=digest(ir.replace(clock,b"HH:MM:SS")),
                                    dates=data.count(b"__DATE__"),times=tick))
        require(len({r["bitcode"] for r in records})==len({r["text"] for r in records})==2 and
                records[0]["bitcode"]==records[2]["bitcode"] and
                records[1]["bitcode"]==records[3]["bitcode"] and
                len({r["normalized"] for r in records})==1,"clock did not explain controlled difference")
        rows.extend(records)
    return rows


if __name__=="__main__":
    ap=ArgumentParser(description=__doc__)
    for name in ("first","repeat","output"):
        ap.add_argument(name,type=Path)
    optn=ap.parse_args()
    optn.output.mkdir(exist_ok=False,parents=True)
    data=compare(optn.first,optn.repeat)
    write(optn.output,"clock",FIELDS,data)
    print(len(data),"timestamp controls")
