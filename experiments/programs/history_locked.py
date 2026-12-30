"""Sensitivity checks after scoring. No decision in the main sample changes.

Compare files and tokens to the source trees used in A--I. Also compare
newly selected source and target words, in either role, with both sides
of earlier selected cases. A token alone need not mean common ancestry.
"""
from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from hashlib import sha256
from pathlib import Path

from .extract import fingerprint
from .fetch import load
from .history_i import scan
from .publish import check_sha, digest, index, read, require, write
from .reuse import rows
from .publish_e import skeleton
from .trace_proof import typed

OLDER = "ABCDEFGHI"
SETS = (("paths1","paths"),("pathsG","holdout-G/paths"),("pathsH","holdout-H/paths"),
        ("inlineH","holdout-H/inline"),("pathsI","holdout-I/paths"),("I","holdout-I"),
        *((w+"/"+part,"holdout-"+w+"/"+part) for w in "EFGH"
          for part in (("runtime","sign") if w in "EF" else ("sign",))))


def earlier(root,study):
    graphs = []
    for actual,ledger in SETS:
        parameterized = actual.split("/")[-1] in ("sign","runtime")
        expected = {x["id"]:x["pair"] for x in rows(study/ledger,"cases.csv" if parameterized else "ledger.csv")
                    if x["decision"]=="keep"}
        data = read(root/actual/"inputs.jsonl")
        require(expected=={x["id"]:x["pair"] for x in data},"earlier collection "+actual)
        for t in data:
            arg = [t["parameter"]] if parameterized else []
            require(t["pair"]==fingerprint(*arg,t["left"],t["right"]),"previous input")
            for side in ("left","right"):
                graphs.append(dict(collection=ledger,id=t["id"],side=side,
                                   word=fingerprint(t[side]),form=fingerprint(skeleton(typed(t[side])))))
    return graphs


def main(args):
    graphs = earlier(args.root,args.study)
    history = Counter(x['word'] for x in graphs)
    forms = Counter(x['form'] for x in graphs)
    entries = []
    manifest = None
    for tag,folder in (("compiler","pathsJK"),("control","controlsJK")):
        d = args.new/folder
        units = {(t["wave"],t["project"],t["unit"]):t["sha256"] for t in read(d/"units.jsonl")}
        if manifest is None:
            manifest = units
        require(units == manifest,"different unit lists")
        ledger = {r["id"]:r for r in read(d/"ledger.jsonl") if r["decision"]=="keep"}
        for t in read(d/"inputs.jsonl"):
            row = ledger[t["id"]]
            sha = units[t["wave"],t["project"],t["unit"]]
            entries.append((t,tag,row["function"].encode("ascii"),sha))

    tokens = {name:Counter() for _,_,name,_ in entries}
    sets = []
    counts,totals,known = Counter(),Counter(),{}
    hashes = {w:sha256() for w in OLDER}
    for wave in OLDER:
        base = args.root/("sources"+wave)
        for e in sorted(load(args.study/("sources-"+wave+".json")),key=lambda r:r["id"]):
            folder = base/e["id"]
            require(folder.is_dir(),"missing earlier project")
            for p in sorted(folder.rglob("*"),key=lambda p:p.as_posix()):
                if p.suffix.lower() in (".c",".h",".inl",".inc") and p.is_file():
                    sets.append((wave,base,p.relative_to(base).as_posix(),set(tokens)))
    with ProcessPoolExecutor(args.jobs) as pool:
        for wave,name,checksum,size,hits in pool.map(scan,sets,chunksize=24):
            hashes[wave].update((checksum+"  "+name+"\n").encode())
            known.setdefault(checksum,Counter())[wave] += 1
            counts[wave] += 1
            totals[wave] += size
            for key in hits:
                tokens[key][wave] += 1
    out = args.output
    out.mkdir(parents=True,exist_ok=False)
    write(out,"earlier","collection id side word form".split(),graphs)
    write(out,"files","wave count bytes index".split(),
          [dict(wave=w,count=counts[w],bytes=totals[w],index=hashes[w].hexdigest()) for w in OLDER])
    overlap = []
    for (wave,project,unit),sha in sorted(manifest.items()):
        check_sha(sha)
        hits = known.get(sha,Counter())
        overlap.append(dict(wave=wave,project=project,unit=unit,sha256=sha,
                            copies=sum(hits.values()),**{w:hits[w] for w in OLDER}))
    write(out,"overlap",["wave","project","unit","sha256","copies",*OLDER],overlap)
    print(Counter((x["wave"],any(x[w] for w in OLDER)) for x in overlap))
    print(Counter((x["wave"],w) for x in overlap for w in OLDER if x[w]))
    new = []
    for t,tag,name,sha in entries:
        l,r = (fingerprint(t[k]) for k in ("left","right"))
        lf,rf = (fingerprint(skeleton(typed(t[k]))) for k in ("left","right"))
        check_sha(l,r,sha,t["id"])
        new.append(dict(id=t["id"],wave=t["wave"],group=tag,left=l,right=r,source=history[l],
                        target=history[r],first=lf,second=rf,old_first=forms[lf],old_second=forms[rf],
                        copies=sum(known.get(sha,{}).values()),**{w:tokens[name][w] for w in OLDER}))
    write(out,"matches",["id","wave","group","left","right","source","target","first","second","old_first","old_second","copies",*OLDER],new)
    index(out)
    print(sum(counts.values()),sum(history.values()),len(history))
    print(Counter((x["group"],x["wave"],bool(x["copies"]),bool(x["source"]),
                   any(x[w] for w in OLDER)) for x in new))
    for w in "JK":
        for g in ("compiler","control"):
            sample = [x for x in new if (x["wave"],x["group"])==(w,g)]
            print(w,g,"shapes",len({(x["first"],x["second"])for x in sample}),
                  "either seen",sum(bool(x["old_first"] or x["old_second"]) for x in sample))
    print(digest(out/"SHA256SUMS"))


if __name__=="__main__":
    ap = ArgumentParser(description=__doc__)
    for name in ("root","new","study","output"):
        ap.add_argument(name,type=Path)
    ap.add_argument("--jobs",type=int,default=4)
    main(ap.parse_args())
