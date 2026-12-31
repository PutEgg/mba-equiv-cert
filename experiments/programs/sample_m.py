"""Rebuild project selection M from ranked metadata; never reads a source file."""
from argparse import ArgumentParser
from collections import Counter
import csv
from hashlib import sha256
import json
from pathlib import Path
import re

from .fetch import HERE, load
from .sample_l import entry, check

PINS = {
    "prior-M.csv":"34d5e8a154d529e479bcbafaca763f12972e7912fb232071ccb05fcef97fea01",
    "projects-M.csv":"ee18baacbd5d47409693d75fb37885d0c8e7fc993dc09288e35a40d7d7c6f27c",
    "ranking-M.csv":"5279451a63b924e77ffa732a7da3b2a488ec118b7ee14ad42700333b9e05174d",
    "sources-M.json":"fd36f490742f52e2251d8981f51b534302a6b7cbd3813996d3d51013c6890e83"
}
INVENTORY="4b6c96c565a87bf2cc8bd65d993235fbf10c4d576ed814aa80f205028b858dbb"
EXCLUDE = re.compile(
    r'ftp-implement|driver|fastrpc|opengene|softfloat|decnumber|libwebp|webrtc|ffmpeg|qoi-fu|opus.android'
    r'|libpng|sqlite|ubuntu|benchmarks|crypto|cipher|tls|decrypt|encrypt|secp|curve|bignum|bigint'
    r'|multiprecision|bitcoin|miracl|password|attack|malware|vuln|obfusc|exploit|reverse.engineer'
    r'|decompil|hacking|libtom|keygen|security|pentest|secure|payload|ctf|hmac|openssl|libressl|blake'
    r'|sodium|crack|\b(aes|rsa|ecc|sha\d+|dh|des|md[245]|ssl|ssh)\b', re.I)


def table(path):
    with path.open(encoding="ascii",newline="") as f:
        return list(csv.DictReader(f))


def projects():
    owners={r["repo"].split("/")[0].casefold() for name in ["pilot",*"ABCDEFGHIJKL"]
            for r in load(HERE/("sources-"+name+".json"))}
    owners.update(r["repo"].split("/")[0].casefold() for r in table(HERE/"topics-L.csv"))
    counts=Counter()
    indices=Counter()
    for r in table(HERE/"ranking-M.csv"):
        s=int(r["stratum"])
        indices[s]+=1
        check(int(r["rank"])==indices[s]<=40,"rank")
        owner=r["repo"].split("/")[0].casefold()
        if s in (3,26,27,34) or owner in owners or EXCLUDE.search(r["repo"]) or counts[s]>=5:
            continue
        owners.add(owner)
        counts[s]+=1
        yield r


def manifest(trees=None):
    for name,pin in PINS.items():
        check(sha256((HERE/name).read_bytes()).hexdigest()==pin,"manifest changed")
    catalog=table(HERE/"projects-M.csv")
    items=load(HERE/"sources-M.json")
    check((len(catalog),len(items))==(169,141),"catalog size")
    actual=[]
    for j,(t,r) in enumerate(zip(projects(),catalog,strict=True),1):
        key=f"m{j:03}"
        check(r["project"]==key and all(r[k]==v for k,v in t.items()),"catalog mismatch")
        if trees is not None:
            tree=json.loads((trees/(key+".json")).read_bytes())
            check(not tree["truncated"],"incomplete tree")
            files=[f["path"] for f in tree["tree"] if f["type"]=="blob" and f["mode"]!="120000"]
            sizes,cfg=entry(key,r["repo"],r["revision"],files)
            check(sizes==tuple(int(r[k])for k in ("units","eligible","selected")),"counts")
            if cfg:
                actual.append(cfg)
    if trees is not None:
        check(items==actual,"changed file list")
    check([(t["id"],t["repo"],t["rev"],len(t["files"])) for t in items]==
          [(t["project"],t["repo"],t["revision"],int(t["selected"])) for t in catalog
           if int(t["selected"])],"active projects")
    names=[r["id"]+"/"+f+"\n" for r in items for f in r["files"]]
    check(len(names)==4313 and sha256("".join(names).encode()).hexdigest()==INVENTORY,"ordered files")
    return items


if __name__=="__main__":
    ap=ArgumentParser(description=__doc__)
    ap.add_argument("trees",type=Path,nargs="?")
    print(len(manifest(ap.parse_args().trees)),"active repositories")
