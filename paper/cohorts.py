"""Shared accounting for the four additional prospective Clang studies.

This module checks numeric records. Replaying the underlying proofs
requires the private working directory built from public revisions.
"""
from collections import Counter, defaultdict
from hashlib import sha256
import json

from holdout import EXP, check, is_key, rows


def table(header, body):
    n = 1 + header.count("&")
    result = [r"\begin{tabular}{@{}l"+"r"*(n-1)+r"@{}}", r"\toprule",
              header+r" \\", r"\midrule"]
    for line in body:
        if line is None:
            result.append(r"\midrule")
            continue
        check(len(line) == n, "table columns")
        result.append(" & ".join(format(x, ",") if type(x) is int else x for x in line)+r" \\")
    return "\n".join(result+[r"\bottomrule", r"\end{tabular}", ""])


def load(path, name):
    return rows(path/(name+".csv"))


def unique(records, *keys):
    ids = [tuple(r[k] for k in keys) if len(keys)>1 else r[keys[0]] for r in records]
    check(len(set(ids))==len(ids), "duplicate "+str(keys))
    return dict(zip(ids, records, strict=True))


def identifiers(items):
    return {r["id"] for r in items}


def linked(path, name, index, *, subset=False):
    data = load(path, name)
    seen = identifiers(data)
    check(seen <= index.keys() and (subset or seen==index.keys()), "population "+name)
    for r in data:
        other = index[r["id"]]
        for field in ("pair", "query"):
            if field in r:
                check(r[field]==other["pair"], "changed pair "+name)
    return data


def total(items, field):
    return sum(int(t[field]) for t in items)


def count(items, *cols):
    return len({tuple(r[k] for k in cols) for r in items})


def sample(items):
    return dict(n=len(items), repos=count(items, "project"),
                sites=count(items, "project", "file", "line"),
                instances=count(items, "project", "unit", "symbol"),
                shapes=count(items, "first", "second"),
                prior=total(items, "old_side"), prior_form=total(items, "old_form"),
                surviving=total(items, "survives"),
                multiple=sum(max(int(t["blocks"]), int(t["target_blocks"]))>1 for t in items))


def catalog(wave, first):
    manifest = json.loads((EXP/("sources-"+wave+".json")).read_bytes())
    catalog = load(EXP, ("topics-" if wave=="L" else "projects-")+wave)
    owners = {r["repo"].split("/")[0].casefold() for r in catalog}
    check(len(owners)==len(catalog), "unique owners")
    previous = set()
    for tag in ["pilot", *"ABCDEFGHIJKLMN"]:
        if tag==wave:
            break
        prev = json.loads((EXP/("sources-"+tag+".json")).read_bytes())
        previous.update(t["repo"].split("/")[0].casefold() for t in prev)
    if wave in ("M","N","O"):
        previous.update(r["repo"].split("/")[0].casefold() for r in load(EXP,"topics-L"))
    if wave in ("N","O"):
        previous.update(r["repo"].split("/")[0].casefold() for r in load(EXP,"projects-M"))
    if wave=="O":
        previous.update(r["repo"].split("/")[0].casefold() for r in load(EXP,"projects-N"))
    check(not owners & previous, "earlier owner")
    check([(t["project"],t["repo"],t["revision"],int(t["selected"])) for t in catalog
           if int(t["selected"])]==[(r["id"],r["repo"],r["rev"],len(r["files"])) for r in manifest],
          "manifest and repository list")
    archives = unique(load(first,"archives"), "project")
    check(set(archives)=={t["id"] for t in manifest} and all(
        archives[t["id"]]["rev"]==t["rev"] and is_key(archives[t["id"]]["sha256"])
        for t in manifest), "archive and revision")
    units = load(first,"units")
    check([(r["project"],r["unit"]) for r in units]==[
        (t["id"],s) for t in manifest for s in t["files"]], "ordered compilation inventory")
    check(all(is_key(t["sha256"]) or t.get("missing")=="1" for t in units), "file hash")
    stats = dict(catalog=len(catalog), active=len(manifest),
                 empty=sum(int(t["units"])==0 for t in catalog),
                 filtered=sum(int(t["selected"])==0<int(t["units"]) for t in catalog),
                 files=total(catalog,"units"), eligible=total(catalog,"eligible"), n=len(units),
                 old=total(units,"old_file"), missing=total(units,"missing") if "missing" in units[0] else 0)
    stats.update({k:total(units,k) for k in units[0] if k not in
                  ("wave","project","unit","sha256","bc","dump","old_file",
                   "raw","driver","plain","kept","marked","names")})
    for key in ("compiled","raw_compiled","opt_compiled","instrumented"):
        if key in stats:
            stats[key+"_repos"] = count([r for r in units if int(r[key])], "project")
    return stats,units


def history(index, path, waves, *, exclude_symbol=True):
    hist = linked(path,"history",index)
    src = unique(linked(path,"body",index),"id")
    check(len(unique(hist,"id","wave"))==len(index)*len(waves)
          and {r["wave"] for r in hist}==set(waves), "earlier sources")
    files = load(path,"files")
    check([r["wave"] for r in files]==list(waves) and all(is_key(r["index"]) for r in files),
          "source inventory")
    resolved = {u for u,v in src.items() if int(v["tokens"])>0}
    for u,t in src.items():
        check(all(is_key(t[k])==(u in resolved) for k in ("origin","exact","renamed","erased")),
              "body signature")
    columns = "unit body symbol exact renamed erased".split()
    touched = {k:{r["id"] for r in hist if int(r[k])>0} for k in columns}
    check(touched["exact"]<=touched["renamed"]<=touched["erased"],"normalization nesting")
    fresh = {u for u,t in index.items() if t["old_file"]==t["old_side"]==t["old_form"]=="0"}
    keys=[k for k in columns if exclude_symbol or k!="symbol"]
    strict = (fresh & resolved) - set().union(*(touched[k] for k in keys))
    check(all(not int(r[k]) for r in hist if r["id"] in strict for k in keys), "strict")
    info = {k:len(v) for k,v in touched.items()}
    info.update(files=total(files,"count"), bytes=total(files,"bytes"),
                resolved=len(resolved), strict=len(strict))
    return info,strict


def proof(r, ok, field="size"):
    check(is_key(r["proof"])==ok and bool(r["proof"])==ok and (int(r[field])>0)==ok,
          "certificate fields")


def metrics(t):
    a,b,k,l,s,f,r = [int(t[x]) for x in
                     ("source","target","joint","lower","shared","add_target","add_source")]
    check(0<max(a,b)<=l<=s<=min(a+b,k), "spanning bounds")
    check(s<=a+f<=k and s<=b+r<=k, "retained costs")
    x,y,j = [int(t[tag]) for tag in ("left","right","volume")]
    check(a<=x and b<=y and max(x,y)<=j<=x+y, "volumes")
    return a,b,k,l,s,f,r


def trace_summary(data):
    m = [metrics(t) for t in data]
    return dict(n=len(m),
                tight=sum(l==s for a,b,k,l,s,f,r in m),
                excess=sum(k>max(a,b) for a,b,k,l,s,f,r in m),
                noadd=sum(f==0 for a,b,k,l,s,f,r in m),
                reverse=sum(r==0 for a,b,k,l,s,f,r in m),
                above=sum(a+f>s for a,b,k,l,s,f,r in m),
                back=sum(b+r>s for a,b,k,l,s,f,r in m),
                sums=list(map(sum,zip(*m))) if m else [0]*7)


def optimizer(root, index):
    valid = {}
    routes = {}
    branches = ("raw","masked","short")
    records = linked(root,"orders",index)
    check(set(unique(records,"id","mode"))=={(k,m) for k in index for m in branches},
          "diagram arms")
    cones = linked(root,"cones",index)
    check(len(cones)==len(index), "count arm")
    for key in (*branches,"cones","transfer","assisted"):
        possible = routes[key] = {}
        if key in branches:
            group = [r for r in records if r["mode"]==key]
        elif key=="cones":
            group = cones
        else:
            group = linked(root,key,index)
        check(len(group)==len(index), "route coverage "+key)
        for r in group:
            ok = r.get("status",r.get("result"))=="verified"
            proof(r,ok,"bytes" if "bytes" in r else "size")
            if ok:
                if "bytes" in r:
                    metrics(r)
                valid[r["id"],key]=r["proof"]
                possible[r["id"]]=r
    negatives = linked(root,"negative",index,subset=True)
    check(unique(negatives,"id","route").keys()==valid.keys(), "negative selection")
    for t in negatives:
        check(t["proof"]==valid[t["id"],t["route"]] and t["python"]==t["js"]=="1"
              and t["negative1"]==t["negative2"]=="2", "verified and damaged replays")
    return routes


def methods(routes, ids):
    arms = {k:ids & set(v) for k,v in routes.items()}
    data = {k:len(v) for k,v in arms.items()}
    base = arms["raw"] | arms["masked"] | arms["short"]
    data.update(diagrams=len(base), new_mask=len(arms["masked"]-arms["raw"]),
                new_short=len(arms["short"]-arms["masked"]), cone_gain=len(arms["cones"]-base),
                accepted=len(base|arms["cones"]), tests=len(arms["transfer"]|arms["assisted"]),
                schedules=sum(map(len,arms.values())))
    return data


def external(root, index, lean=True):
    support = {}
    for key in ("alive","solver","full",*(["lean"] if lean else [])):
        support[key] = unique(linked(root,key,index),"id")
    for uid,t in index.items():
        check(all(support["alive"][uid][k]==t[k] for k in ("src","tgt")), "Alive2 hash")
    trip = linked(root,"roundtrip",index)
    kinds = "forward reverse output guard erase".split()
    check(set(unique(trip,"id","side","kind"))=={
        (k,v,m) for k in index for v in ("left","right") for m in kinds}, "round-trip inventory")
    check(all(t["module"]==index[t["id"]]["src" if t["side"]=="left" else "tgt"]
              for t in trip), "round-trip binding")
    ans = {k:dict(Counter(t["status"] for t in xs.values())) for k,xs in support.items() if k!="lean"}
    if lean:
        v = support["lean"].values()
        ans.update(lean=total(v,"ok"), native=total(v,"native"))
    ans["roundtrip"] = {k:dict(Counter(t["status"] for t in trip if t["kind"]==k)) for k in kinds}
    return ans


def audit_repeat(a,b):
    diff = {}
    for f in sorted(a.glob("*.csv")):
        other = b/f.name
        if not other.exists():
            check(f.name=="archives.csv", "missing repetition")
            continue
        x,y = rows(f),rows(other)
        check(len(x)==len(y), "repeat population")
        mismatch=Counter()
        for p,q in zip(x,y,strict=True):
            check(p.keys()==q.keys(),"schema")
            mismatch.update(k for k in p if p[k]!=q[k] and k!="us" and not k.endswith("_us"))
        if mismatch:
            diff[f.stem]=dict(mismatch)
    return diff
