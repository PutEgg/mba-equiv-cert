"""Audit denominators, exact masses and suite sizes in the last two cohorts."""
from collections import Counter
from hashlib import sha256
from itertools import combinations_with_replacement
from cohorts import (catalog, history, load, unique, identifiers, total, linked, proof, count,
                     optimizer, external, methods, trace_summary, audit_repeat, table)
from holdout import EXP, check, is_key

MODES = ("guarded","full")
CELLS = "uu up uv pu pp pv vu vp same different".split()
EXTRA = EXP/"monitor-data"


def digest_tree(path):
    known = {}
    for line in (path/"SHA256SUMS").read_text().splitlines():
        key,name = line.split("  ")
        check(name not in known and is_key(key), "digest")
        known[name]=key
    check(known=={p.relative_to(path).as_posix():sha256(p.read_bytes()).hexdigest()
                  for p in path.rglob("*") if p.is_file() and p.name!="SHA256SUMS"}, "release "+path.name)


def distances(root, key, idx):
    data=linked(root,key,idx)
    unique(data,"id","side","index")
    for t in data:
        w,v,hi,n,u=map(int,(t[k] for k in ("width","values","upper","reachable","unknown")))
        check(0<=v<=hi<1<<w and v&hi==v and v.bit_count()==n
              and hi.bit_count()==n+u and is_key(t["witness"]) and is_key(t["lean"]), "distances")
    return dict(sites=len(data),choices=total(data,"width"),attained=total(data,"reachable"),
                smallest=min(int(t["reachable"]) for t in data),native=total(data,"native"),
                varying=sum(int(t["reachable"])>=2 for t in data),
                bounds=total(data,"ok"),unknown=total(data,"unknown"))


def module(first,stack,index,ordinary):
    raw = load(first,"whole")
    modes=["original","no_strict_alias","no_tbaa"]+(["ssa","reverse"] if ordinary else [])
    sources={t["record"]:t["query"] for t in raw}
    check(set(sources.values())==set(index) and all(t["query"]==sources[t["record"]]
          and index[t["query"]]["pair"]==t["pair"] for t in raw),"whole sources")
    arms=unique(raw,"record","mode")
    check(set(arms)=={(k,m) for k in sources for m in modes},"whole arms")
    private=unique(load(stack,"stack"),"record")
    check(private.keys()==sources.keys() and all(sources[k]==t["query"] for k,t in private.items()),
          "stack records")
    runs=unique(load(stack,"validations"),"parent","mode")
    check(runs.keys()=={(k,t) for k,r in private.items() if r["status"]=="checked"
                         for t in ("final","changed")},"private controls")
    result=dict(n=len(sources),private=sum(t["status"]=="checked" for t in private.values()))
    for m in modes+["final","changed"]:
        entries = arms if m in modes else runs
        result[m]=dict(Counter(r["status"] for (k,v),r in entries.items() if v==m))
    return result, arms


def outcomes(path,index,arms,extra=False):
    base=linked(path,"outcomes",index)
    supplement=unique(load(EXTRA,"product-O"),"record") if extra else {}
    pending={t["record"] for t in base if t["status"]!="verified"}
    check(set(supplement)==pending,"product follow-up")
    cases=unique(base,"record")
    check(set(cases)=={u for u,m in arms if m=="ssa"},"module outcome census")
    cells=Counter()
    direction=Counter()
    exceptions=[]
    for key,r in cases.items():
        row=supplement.get(key,r)
        check(all(row[k]==r[k] for k in ("first","second","id","pair")),"cut statement")
        proof(row,True)
        values={k:int(row[k]) for k in CELLS}
        check(min(values.values())>=0 and sum(values.values())==1<<int(r["bits"])
              and int(row["damaged"])==4,"cell mass")
        hits={k for k,x in values.items() if x}
        check(int(r["reachable"])<=len(hits)<=10-int(r["disproved"]) and
              sum(int(r[k]) for k in ("reachable","disproved","unknown"))==10,"solver totals")
        cells.update(hits)
        for m,bad in (("ssa",("pu","vu","vp","different")),("reverse",("up","uv","pv","different"))):
            verdict="different" if hits.intersection(bad) else "proved"
            direction[m]+=int(verdict==arms[key,m]["status"])
        for k in hits-{"same","uu","pp"}:
            exceptions.append([index[r["id"]]["symbol"],k,values[k]])
    return dict(primary=len(base)-len(pending),after=len(supplement),cells=dict(cells),
                agree=dict(direction),asymmetry=sorted(exceptions),unknown=total(base,"unknown"))


def check_ranks(t):
    k=int(t["k"])
    r=[int(t["r"+str(i)]) for i in range(16)]
    support=sum(1<<i for i in range(4) if int(t["n"+str(i)]))
    check(r[0]==0 and r[15]==k and all(bool(r[1<<i])==bool(support>>i&1) for i in range(4))
          and all(r[i]<=r[i|j]<=r[i]+r[j]-r[i&j] for i in range(16) for j in range(16)), "rank")
    h=max((s&support).bit_count()-r[s] for s in range(16))
    check(h==int(t["repair"])<=int(t["lower"])<=int(t["universal"])<=int(t["top"])
          <=int(t["add_three"])<=3, "monitor bounds")
    pairs=set()
    patterns=0
    # Enumerate four-part compositions, independently of the interval method.
    for a,b,c in combinations_with_replacement(range(k+1),3):
        n=(a,b-a,c-b,k-c)
        if all(sum(n[i] for i in range(4) if s>>i&1)<=r[s] for s in range(1,15)):
            pairs.add((n[1]+n[3],n[2]+n[3]))
            patterns+=1
    check((len(pairs),patterns,max(min(v) for v in pairs))==
          tuple(int(t[z]) for z in ("pairs","patterns","balanced")),"joint histogram")


def profiles(base,sites,wave,dev=False):
    refs=unique(linked(base,"checks",sites),"id")
    actual=unique(load(base,"edits"),"parent","kind")
    headers={"signed":"pair","exact":"exact","combined":"both"}
    check(set(actual)=={(u,k)for u in sites for k in headers} and
          all(r["pair"]==refs[u][headers[k]] for (u,k),r in actual.items()),"three edits")
    primary=unique(linked(base,"profile",sites),"id","mode")
    check(primary.keys()=={(u,m) for u in sites for m in MODES},"profile coverage")
    pending={p for p,t in primary.items() if t["status"]!="verified"}
    other={}
    if not dev:
        path=base/"secondary" if wave=="O" else base.parents[1]/"followup"
        other=unique(linked(path,"profile",sites,subset=True),"id","mode")
        check(set(other)==pending,"later profile schedule")
    accepted={p:t for p,t in (primary|other).items() if t["status"]=="verified"}
    markers=unique(load(EXTRA,wave+("-development" if dev else "")),"id","mode")
    check(markers.keys()==accepted.keys(),"marker scope")
    counts={}
    for (u,m),t in accepted.items():
        proof(t,True)
        check(all(t[k]==refs[u][k]==sites[u][k] for k in ("pair","exact","both"))
              and t["damaged"]=="4","edit and profile")
        ns=[int(t[k]) for k in ("n0","n1","n2","n3","lost")]
        check(sum(ns[:4])>0 and 0<=ns[4]<=ns[1]+ns[3] and ns==counts.setdefault(u,ns),"same classes")
        for k,v in zip(("n0","n1","n2","n3","lost","sign_hit","exact_hit","combined_hit"),
                       ns+[ns[1]+ns[3],ns[2]+ns[3],sum(ns[1:4])],strict=True):
            check(refs[u][k] in ("unknown","sat" if v else "unsat"), "class SAT")
        check_ranks(t)
        g=markers[u,m]
        proof(g,True,"bytes")
        check(g["profile"]==t["proof"] and g["pair"]==t["pair"] and g["cost"]==t["universal"]
              and int(g["size"])==int(t["k"])+int(g["cost"]) and g["k"]==t["k"]
              and g["python"]==g["js"]=="1" and g["py_bad"]==g["js_bad"]=="2","gate replay")
    if not dev and wave=="O":
        post=unique(load(EXTRA,"profiles-O"),"id","mode")
        check(post.keys()==primary.keys()-accepted.keys(),"supplement scope")
        for (u,m),t in post.items():
            prior=primary[u,m]
            proof(t,True)
            check(all(prior[k]==t[k] for k in ("views","pair","exact","both")) and
                  t["damaged"]=="4" and t["price"]==t["universal"] and
                  int(t["gated"])==int(t["k"])+int(t["price"]), "supplement link")
            check_ranks(t)
            ns=[int(t[k]) for k in ("n0","n1","n2","n3","lost")]
            check(ns==counts.setdefault(u,ns) and sum(ns[:4])>0,"mass across views")
            for k,v in zip(("n0","n1","n2","n3","lost"),ns,strict=True):
                check(refs[u][k] in ("unknown","sat" if v else "unsat"), "supplement SAT")
            # Recount the product distributions without using a decision diagram.
            if t["transform"]=="product":
                variable=sites[u]["inputs"]=="3"
                width=64 if variable else 32
                mass=[0]*5
                for c in range(width):
                    for valuation in range(width+1):
                        zero=valuation==width
                        size=1 if zero else 1<<(width-1-valuation)
                        multiplicity=(valuation+1+int(zero))*(1<<(width-1)) if variable else 1
                        all_values=size*multiplicity
                        negative=0 if zero else all_values if size==1 else all_values//2
                        pos=2*int(valuation<c)
                        hit=negative if width-c<32 else 0
                        mass[pos]+=all_values-hit
                        mass[pos+1]+=hit
                check(ns==mass,"closed product counts")
        accepted.update(post)
    info=dict(n=len(sites),intersection=sum(t["union"]=="unsat" for t in refs.values()),
              lean=total(refs.values(),"ok"),native=total(refs.values(),"native"),
              lost=sum(t["lost"]=="sat" for t in refs.values()))
    for tag in headers:
        info[tag]=dict(Counter(t["status"] for (u,k),t in actual.items() if k==tag))
    for mode in MODES:
        done=[t for (u,m),t in accepted.items() if m==mode]
        info[mode]=dict(primary=sum(m==mode for u,m in primary.keys()-pending),done=len(done),
                        repair=total(done,"repair"),force=total(done,"universal"),
                        costs=dict(Counter(r["universal"] for r in done)),
                        saved=sum(int(t["universal"])<int(t["add_three"]) for t in done),
                        three=total(done,"add_three"),base=total(done,"k"),
                        maxpatterns=max(int(t["patterns"])for t in done))
    return info


def suites(path,index,strict,refine):
    data=unique(linked(path,"suites",index),"id","mode")
    check(data.keys()=={(u,m) for u in index for m in MODES}, "suite views")
    result={}
    for t in data.values():
        good=t["status"]=="verified"
        proof(t,good)
        if good:
            check(t["damaged"]=="4","suite damage")
    for m in MODES:
        accepted=[t for (u,v),t in data.items() if v==m and t["status"]=="verified"]
        result[m]=trace_summary(accepted)
        result[m]["strict"]=trace_summary([t for t in accepted if t["id"] in strict])
    if refine:
        t,=load(EXTRA,"shared-N")
        prev=data[t["id"],t["mode"]]
        proof(t,True,"bytes")
        check(t["parent"]==prev["proof"] and t["old"]==prev["shared"] and
              t["shared"]==t["lower"]==prev["lower"] and t["damaged"]=="4" and
              all(t[k]==prev[k]for k in ("pair","source","target","joint","add_target","add_source")),
              "shared follow-up")
        result["refinement"]={k:int(t[k])for k in ("old","shared","joint","add_target","add_source")}
    return result


def study(wave,dev=False):
    base=EXP/("holdout-"+wave)
    first=base/("development" if dev else "first")
    path=first/"optim"
    ordinary=wave=="O"
    kept=[r for r in load(first,"ledger") if r["decision"]=="keep"]
    optim=unique([r for r in kept if r["kind"] not in ("initial","final")],"id")
    edits=load(first,"edits") if ordinary else kept
    sites=unique([r for r in edits if r["decision"]=="keep" and r["kind"] in ("initial","final")],"id")
    result={}
    strict=set()
    if not dev:
        result["sample"],_=catalog(wave,first)
        result["repeat"]={d:audit_repeat(first/d,base/"repeat"/d)
                          for d in (".","optim","sites",*(["sites/secondary"] if ordinary else []))}
        index=unique(kept,"id")
        previous="ABCDEFGHIJKLM"+("N" if ordinary else "")
        result["history"],strict=history(index,first,previous,exclude_symbol=False)
        _,hard=history(index,first,previous)
        result.update(strict=len(strict & optim.keys()),noname=len(hard & optim.keys()),
                      strict_sites=len(strict & sites.keys()))
        if ordinary:
            body=load(first,"body")
            result["distinct"]={k:count(body,k)for k in ("origin","exact","renamed","erased")}
            opp=load(first,"opportunities")
            check({r["record"] for r in opp if r["status"]=="formed"}==identifiers(edits)
                  and {r["parent"] for r in opp}<=optim.keys(),"edit parents")
            result.update(opportunities=len(opp),strict_sites=sum(
                t["record"] in sites and t["parent"] in strict for t in opp))
        else:
            symbols=load(first,"symbols")
            result.update(names=len(symbols),driver=total(symbols,"driver"),preserved=total(symbols,"kept"))
            result["edist"]=distances(base/"followup","edit_distances",sites)
    result.update(n=len(optim),repos=count(optim.values(),"project"),
                  locations=count(optim.values(),"project","file","line"),
                  shapes=count(optim.values(),"first","second"),
                  changed=sum(t["same"]=="0" for t in optim.values()),
                  final=sum(t["dynamic"]=="0" for t in optim.values()),
                  initial=sum(t["target_dynamic"]=="0" for t in optim.values()))
    routes=optimizer(path,optim)
    result.update(standard=methods(routes,optim.keys()),strict_methods=methods(routes,strict & optim.keys()),
                  external=external(path,optim), suites=suites(path,optim,strict,not ordinary and not dev))
    if ordinary and not dev:
        side=unique(linked(path,"views",optim),"id","kind")
        full=set(routes["transfer"])|set(routes["assisted"])
        guarded={k for k in optim if side[k,"guarded"]["status"]=="verified"}
        result["separate"]=dict(full=len(full),guarded=len(guarded))
        asymmetric,=[u for u,t in optim.items() if t["symbol"]=="mulh_small"]
        check(asymmetric in full & guarded and
              routes["transfer"][asymmetric]["shared"]=="10" and
              side[asymmetric,"guarded"]["shared"]=="8","nonidentical domains")
        changes=load(base,"differences")
        check(sum(sum(c.values()) for files in result["repeat"].values()
                  for c in files.values())==len(changes),"repeat difference index")
        result["changes"]=len(changes)
    stack=first if ordinary else base/"followup"
    if ordinary or not dev:
        result["module"],arms=module(first,stack,optim,ordinary)
        result["dist"]=distances(stack,"distances",optim)
        if ordinary:
            result["outcomes"]=outcomes(first,optim,arms,not dev)
            if not dev:
                subset={r["id"]:r for r in load(first,"outcomes") if r["id"] in strict}
                result["strict_counts"]=sum(r["status"]=="verified" for r in subset.values())
                result["strict_reverse"]=sum(arms[r["record"],"reverse"]["status"]=="proved"
                                             for r in subset.values())
    result["controls"]=profiles(first/"sites",sites,wave,dev)
    return result


def compute():
    for tag in "NO":
        digest_tree(EXP/("holdout-"+tag))
    return {tag+("-dev" if dev else ""):study(tag,dev) for tag in "NO" for dev in (False,True)}


def tables(data):
    items=[]
    for name,t in [("N",data["N"]),("O dev.",data["O-dev"]),("O",data["O"])]:
        items.append([name,t["n"],t["standard"]["accepted"],t["external"]["lean"],
                      t["module"]["n"],t["module"]["final"].get("proved",0),
                      t["dist"]["sites"],t["dist"]["attained"],t["dist"]["choices"]])
    rows=[]
    costs=[]
    for name,t in [("N",data["N"]),("O",data["O"])]:
        for mode in MODES:
            r=t["suites"][mode]
            a,b,k,lo,hi,f,g=r["sums"]
            rows.append([name+" "+mode,t["n"],r["n"],r["tight"],a,b,k,lo,hi,a+f,b+g])
            z=t["controls"][mode]
            costs.append([name+" "+mode,t["controls"]["n"],z["primary"],z["done"],z["base"],
                          z["repair"],z["force"],z["three"],z["saved"]])
    return {
        "tables/ordinary.tex":table("Sample & Pairs & Eq. & Lean & Modules & Stack & Sites & Seen & Possible",items),
        "tables/jointcost.tex":table(r"View & Pairs & Done & Tight & $a$ & $b$ & $k$ & LB & UB & Keep $P$ & Keep $Q$",rows),
        "tables/monitors.tex":table(r"View & Sites & First & Done & $k$ & One & Every & Flags & Saved",costs)}
