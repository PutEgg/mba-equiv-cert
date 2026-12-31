"""Reconstruct study N from the unused ranks of M and the pinned Git tree metadata."""
from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re

from .fetch import HERE, load
from .sample_l import check, entry
from .sample_m import EXCLUDE, table

STRATA={2,4,5,6,7,8,9,11,12,13,14,15,16,19,20,21,23,24,25,30,31,32,36,37,39,40}
ADDITIONAL=re.compile(
    r"speck|ciphers?|rot13|rc4|codec2-fork|dawg|keygen|galois"
    r"|jwt|payload|magic.*bypass|ransom|phish|crc32|hash|merkle"
    r"|secure|fuzz|pentest|trng|malicious|rsa|cuda|wiringpi"
    r"|soft-float|freebsd|android|windows-kernel|riscv-linux|firmware|riscv-isa-sim|virus"
    r"|network|psx|matrixssl|openssl|asn1|libbig|big[-_]?int|e[cl]liptic"
    r"|^([^/]+)/ecm$|openscep|^([^/]+)/opus$|jopus|gopus|pegasus|mpfr|am40-fnos"
    r"|anlogic|fpga|libxbf|libintarith|cardputer|libxpc|linux-kernel|gaming-firmware"
    r"|circuit|osdev|firng|test[s_-]?|wx-voice|softfp|flac-fork|hacking"
    r"|malloc|arduino|wallet|recover|driver|^(?:[^/]+)/sunxi-fw$|zlib-ng|pwn"
    r"|softfloat", re.I)
PINS={
    "prior-N.csv":"cb55ed4a34be64e85d991623fa4ded9bce15baf005a73fca6a82e2eb050cc890",
    "ranking-M.csv":"5279451a63b924e77ffa732a7da3b2a488ec118b7ee14ad42700333b9e05174d",
    "projects-N.csv":"ac2044a7f7b47e4f5aa399d42d0f56f89ef92cce07a3e5a8aee6827ade399efe",
    "sources-N.json":"bd29de042f678cc989d2d3d6885fd04a88be0cbd66e6ae7a9a04e4aee1e65551",
    "holdout-M/SHA256SUMS":"ca55695ef966c49769ac4d10590a29b36feae97f5f5c938b3851104cb86907b5"
}
INVENTORY="c607bbf0598572437e29e277a8238548680857f801781fdc1c0933ec8a192173"


def projects():
    owners={r["repo"].split("/")[0].casefold() for name in ["pilot",*"ABCDEFGHIJKLM"]
            for r in load(HERE/("sources-"+name+".json"))}
    owners.update(r["repo"].split("/")[0].casefold() for name in ("topics-L","projects-M")
                  for r in table(HERE/(name+".csv")))
    count=Counter()
    for r in table(HERE/"ranking-M.csv"):
        tag=int(r["stratum"])
        name=r["repo"]
        owner=name.split("/")[0].casefold()
        if tag not in STRATA or EXCLUDE.search(name) or owner in owners or count[tag]>=12:
            continue
        if ADDITIONAL.search(name):
            continue
        owners.add(owner)
        count[tag]+=1
        yield r


def manifest(trees=None):
    for name,pin in PINS.items():
        check(sha256((HERE/name).read_bytes()).hexdigest()==pin,"changed input manifest")
    catalog=table(HERE/"projects-N.csv")
    items=load(HERE/"sources-N.json")
    check((len(catalog),len(items))==(286,259),"catalog")
    actual=[]
    for j,(t,r) in enumerate(zip(projects(),catalog,strict=True),1):
        key=f"n{j:03}"
        check(key==r["project"] and all(r[k]==v for k,v in t.items()),"rank")
        if trees is not None:
            direct=trees/(key+".json")
            if direct.is_file():
                store=json.loads(direct.read_bytes())
                check(not store["truncated"],"truncated tree")
                files=[u["path"] for u in store["tree"] if u["type"]=="blob" and u["mode"]!="120000"]
            else:
                file=trees/(sha256(r["repo"].encode()).hexdigest()+".json")
                data=json.loads(file.read_bytes())
                check(data["repo"]==r["repo"] and data["rev"]==r["revision"],"revision")
                files=list(data["paths"])
            sizes,cfg=entry(key,r["repo"],r["revision"],files)
            check(sizes==tuple(int(r[k]) for k in ("units","eligible","selected")),"file counts")
            if cfg:
                actual.append(cfg)
    if trees is not None:
        check(actual==items,"selected paths")
    check([(u["id"],u["repo"],u["rev"],len(u["files"])) for u in items]==
          [(r["project"],r["repo"],r["revision"],int(r["selected"])) for r in catalog
           if int(r["selected"])],"active projects")
    names=[r["id"]+"/"+p+"\n" for r in items for p in r["files"]]
    check(len(names)==7090 and sha256("".join(names).encode()).hexdigest()==INVENTORY,"units")
    return items


if __name__=="__main__":
    ap=ArgumentParser(description=__doc__)
    ap.add_argument("trees",nargs="?",type=Path)
    print(len(manifest(ap.parse_args().trees)),"selected projects with files")
