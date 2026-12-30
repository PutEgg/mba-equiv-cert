"""Recompute selection lists from the frozen repository ranks and raw Git file names.

The optional directory contains Git tree records named PROJECT.json. Only
non-symlink blob paths matter. No content or compilation is inspected.
"""
from argparse import ArgumentParser
from collections import Counter
import csv
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
from .fetch import HERE,load


def check(ok,reason):
    if not ok:
        raise ValueError(reason)


def matched(entries,earlier):
    owners=set(earlier)
    used=Counter()
    for r in entries:
        owner=r["repo"].split("/")[0].casefold()
        tag=r["topic"]
        if owner not in owners and used[tag]<5:
            used[tag]+=1
            owners.add(owner)
            yield r


exclude=re.compile('^('+'|'.join(['bench','benchmarks?','tests?','testing','unittests?','docs?','examples?','samples?','demos?','fuzz(?:ers?|ing)?','3rd[-_]?party','third[-_]?party','vendor(?:ed)?','ext','external','deps','dependencies','contrib','tools?','build','generated','cmake','crypto(?:graphy)?','ciphers?','security','encrypt(?:ion)?','decrypt(?:ion)?','tls','ssl'])+')$',re.I)
secret=re.compile(r'(^|[-./_])(aes|rsa|des|ecc|ecdh|sha\d*|blake\w*|salsa\w*|chacha\w*|crypto\w*|md[245]|hmac|secp\d+|cipher|decrypt\w*|encrypt\w*)([-./_\d]|$)',re.I)


def clean(name):
 f=PurePosixPath(name)
 return (not f.is_absolute() and '..' not in f.parts and not name.startswith('-') and
         all(re.fullmatch('[a-zA-Z0-9_+.-]+',v)and not v.startswith('.') for v in f.parts)and
         not any(exclude.fullmatch(q) for q in f.parts[:-1]) and
         not secret.search(name) and
         not re.search(r'(^|[-_.])(tests?|bench(?:mark)?|example|fuzz(?:er)?|demo)([-_.]|$)',f.name,re.I))


def entry(ident,repo,sha,q):
    src=[k for k in q if k.endswith(".c")]
    use=[k for k in src if clean(k)]
    keep=sorted(sorted(use,key=lambda t:hashlib.sha256((repo+"/"+t).encode()).hexdigest())[:256])
    counts=len(src),len(use),len(keep)
    if not keep:
        return counts,None
    dirs=Counter(str(PurePosixPath(t).parent)for t in q if t.endswith('.h') and clean(t))
    inc=['.']+[t for t in ['include','src','lib','inc'] if t in dirs]
    inc+=[f for f in sorted(dirs,key=lambda t:(-dirs[t],len(t),t))if f not in inc][:16]
    args=['-I'+f for f in inc]+['-fno-wrapv','-Wno-implicit-function-declaration','-Wno-implicit-int']
    return counts,dict(id=ident,repo=repo,rev=sha,files=keep,args=args)


def rebuild(source):
    data=[]
    with (HERE/"topics-L.csv").open(encoding="ascii") as fp:
        for r in csv.DictReader(fp):
            key=r["project"]
            tree=json.loads((source/(key+".json")).read_bytes())
            check(not tree["truncated"],"incomplete directory")
            files=[f["path"] for f in tree["tree"] if f["type"]=="blob" and f["mode"]!="120000"]
            n,cfg=entry(key,r["repo"],r["revision"],files)
            check(n==tuple(int(r[k])for k in ("units","eligible","selected")),"counts")
            if cfg is not None:
                data.append(cfg)
    check(data==load(HERE/"sources-L.json"),"changed file list")
    print(sum(len(t["files"])for t in data),"files")


if __name__=="__main__":
    ap=ArgumentParser(description=__doc__)
    ap.add_argument("directory",type=Path)
    rebuild(ap.parse_args().directory)
