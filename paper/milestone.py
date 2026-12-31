"""Verify M, keeping the prespecified scores, the pilot and follow-ups distinct."""
from collections import Counter
from fractions import Fraction

from cohorts import (audit_repeat, catalog, count, external, history, linked, load, methods,
                     metrics, optimizer, proof, sample, table, total, trace_summary, unique)
from holdout import EXP, check, is_key
from validation import verify

ROOT = EXP/"holdout-M"
INDEX = "ca55695ef966c49769ac4d10590a29b36feae97f5f5c938b3851104cb86907b5"
POST = ROOT/"followup"
MODES = ("guarded","full")
KINDS = ("driver","last","end","start")


def group(rows, field):
    return dict(Counter(t[field] for t in rows))


def selected(folder):
    ledger=load(folder,"ledger")
    seen=set()
    answer={}
    unique(ledger,"id")
    for r in sorted(ledger,key=lambda t:(KINDS.index(t["kind"]),t["id"])):
        check(all(is_key(r[k]) for k in ("id","pair","graph","lhs","rhs","first","second","src","tgt")),
              "record identity")
        choice=("file" if r["old_file"]=="1" else "duplicate" if r["pair"] in seen
                else "previous" if r["decision"]=="previous" else "keep")
        check(choice==r["decision"],"selection mismatch")
        if choice=="keep":
            answer[r["id"]]=r
            seen.add(r["pair"])
    return ledger,answer


def check_proof(t,n):
    ok=t.get("status","verified")=="verified"
    proof(t,ok)
    if ok:
        check(int(t["damaged"])==n,"damaged controls")
        if "python" in t:
            check(t["python"]==t["js"]=="1","paired replays")
    return ok


def extended(folder,index):
    routes=optimizer(folder,index)
    info=linked(folder,"views",index)
    extra={}
    for name in ("factor","additional","guarded","ungated"):
        rows=unique([t for t in info if t["kind"]==name],"id")
        check(rows.keys()==index.keys(),"view inventory")
        active=extra[name]={}
        for u,t in rows.items():
            if check_proof(t,3 if name in ("guarded","ungated") else 2):
                if name!="factor":
                    metrics(t)
                active[u]=t
            if name=="additional":
                check((t["status"]=="already")==(
                    u in routes["transfer"] or u in routes["assisted"]),"prior suite")
    return routes,extra


def opt_group(routes,extra,index,ids):
    vals=methods(routes,ids)
    tests=routes["assisted"] | routes["transfer"]
    complete=extra["additional"] | tests
    eq=set(extra["factor"])
    for key in ("raw","masked","short","cones"):
        eq.update(routes[key])
    def summary(rows):
        return trace_summary([v for u,v in rows.items() if u in ids])
    return dict(**sample([index[u] for u in ids]),**vals,factors=len(extra["factor"].keys() & ids),
                direct=len(eq & ids),initial=summary(tests),extended=summary(complete),
                guarded=summary(extra["guarded"]),ungated=summary(extra["ungated"]))


def check_exposure(t):
    k,lo,hi,m,b=[int(t[f])for f in ("k","low","high","word","flag")]
    check(0<=lo<=hi<=k<=int(t["volume"]) and k<=m<=k+1 and k<=b<=k+1,
          "marginal costs")
    return k,lo,hi,m,b


def measured(folder,index):
    universe={(k,m) for k in index for m in MODES}
    ans={}
    for name,n in (("exposure",3),("extension",4)):
        rows=unique(linked(folder,name,index,subset=True),"id","mode")
        check(rows.keys()==universe,"exposure selection")
        part=ans[name]={}
        for tag,t in rows.items():
            if check_proof(t,3 if t.get("rule")=="split" else n):
                check_exposure(t)
                part[tag]=t
        universe-=part.keys()
    counts=unique(linked(folder,"models",index),"id")
    ans["counted"]={k:t for k,t in counts.items() if t["status"]=="counted"}
    check(all(min(int(t["python"]),int(t["js"]))>0 for t in ans["counted"].values()),"count replays")
    return ans


def measure_group(index,arms,ids):
    data=sample([index[u] for u in ids])
    data["counted"]=len(arms["counted"].keys()&ids)
    for mode in MODES:
        first,second=[{u:t for (u,m),t in arms[k].items() if u in ids and m==mode}
                      for k in ("exposure","extension")]
        tags=first|second
        data[mode]=dict(core=len(first),extra=group(second.values(),"rule"),total=len(tags),
                        all_miss=sum(t["low"]=="0" for t in tags.values()),
                        some_hit=sum(int(t["high"])>0 for t in tags.values()))
    return data


def incidence(index,book,arm,folder):
    records=unique([t for t in load(POST,"complete/complete") if t["arm"]==arm],"id")
    solver=unique(linked(folder,"solver",index),"id")
    alive=unique(linked(folder,"alive",index),"id")
    check(records.keys()==index.keys(),"control census")
    for u,t in records.items():
        check(t["pair"]==index[u]["pair"] and t["damaged"]=="4" and int(t["independent"])>=1,
              "count binding")
        check(t["lost"]==t["gain"]=="0" and t["live"]==t["target"] and
              0<=int(t["different"])<=int(t["live"])<=1<<int(t["bits"]),"control domain")
        hit=int(t["different"])>0
        check(solver[u]["live"]=="1" and solver[u]["unsafe"]=="0" and
              solver[u]["unequal"]==str(int(hit)) and alive[u]["status"]==("different" if hit else "proved"),
              "independent sign test")
        if u in book["counted"]:
            check(all(t[x]==book["counted"][u][x] for x in ("live","target","different","gain","lost")),
                  "new census changed old results")
    return records


def coupled(index,arms,records):
    signed=arms["exposure"]|arms["extension"]
    for tag in ("rows/colored","axes/exposure"):
        later=unique(linked(POST,tag,index,subset=True),"id","mode")
        check(not signed.keys() & later.keys(),"second use")
        for (u,m),t in later.items():
            check(check_proof(t,6),"new proof")
            if "live" in t:
                check(all(t[c]==records[u][c] for c in ("live","different")),"axes counts")
        signed.update(later)
    aug=unique(linked(POST,"addpoints/augmented",index),"id","mode")
    data=unique(linked(POST,"vertical/vertical",index),"id")
    lean=unique(linked(POST,"vertical/lean",index),"id")
    check(signed.keys()==aug.keys()=={(u,m)for u in index for m in MODES},"combined cases")
    for (u,m),t in aug.items():
        orig=signed[u,m]
        k,l,b,word,bit=check_exposure(orig)
        v=data[u]
        check(check_proof(t,2) and orig["proof"]==t["base"] and
              v["statement"]==lean[u]["statement"]==t["statement"] and
              v["z3"]==lean[u]["ok"]==lean[u]["native"]=="1","vertical reference")
        w,h,r,e=[int(v[x]) for x in ("w","h","t","extra")]
        check(0<=h<=r<=w and e==int(h<w)+int(r<w) and
              all(v[f]==t[f]for f in ("h","t","extra","w")),"price")
        error=int(int(records[u]["different"])>0)
        check(error==int(h<w)==int(b>0) and l==0 and k+error==word==bit,"extremes")
        vol=int(orig["volume"])
        check([int(t[c]) for c in ("k","log","returned","bit","joint","word_log","bit_log","joint_log")]==
              [k,vol,word,bit,k+e,vol+w-h,vol+w*error,vol+(2*w-r if e else 0)],"joint enlargement")
    return signed,aug,data


def prices(signed,aug,records,ids):
    rates=[Fraction(int(t["different"]),int(t["live"])) for k,t in records.items()
           if k in ids and int(t["different"])]
    data=dict(changed=len(rates),min=str(min(rates,default=0)),max=str(max(rates,default=0)))
    for m in MODES:
        subset=[signed[u,m] for u in ids]
        rows=[aug[u,m] for u in ids]
        data[m]=dict(n=len(rows),zero=sum(r["low"]=="0" for r in subset),
                     all_hit=sum(r["high"]==r["k"] for r in subset),
                     single=group(rows,"extra"),sums=[total(rows,k) for k in ("k","returned","bit","joint")])
    return data

def after_optimizer(opt,routes,extra):
    first=ROOT/"first"/"optim"
    original=unique(linked(first,"solver",opt),"id")
    failures=[k for k,t in original.items() if t["unsafe"]=="1"]
    check(len(failures)==1 and all(x["unequal"]=="0" for x in original.values()),"isolated comparison")
    failed,=failures
    counts=load(POST,"use/counts")
    sites=unique(load(POST,"use/sites"),"id")
    tests=unique(load(POST,"use/alive"),"id","kind","direction")
    for t in counts:
        u,kind=t["id"],t["kind"]
        loss=u==failed and kind in ("isolated","pass")
        check(u in sites and t["different"]==t["gain"]=="0" and
              int(t["lost"])==loss*(1<<70) and int(t["live"])==int(t["target"])+int(t["lost"]),
              "use domain")
        if kind=="isolated":
            check(t["pair"]==opt[u]["pair"] and int(t["live"])==1<<76,"use statement")
        for direction in ("forward","reverse"):
            z=tests[u,kind,direction]
            check(z["pair"]==t["pair"] and
                  z["status"]==("different" if loss and direction=="forward" else "proved"),
                  "caller diagnostic")
    check(len(tests)==2*len(counts)==14,"caller checks")
    rows=load(POST,"rows/cofactors")
    axes=linked(POST,"axes/transfer",opt,subset=True)
    traces={}
    for mode in MODES:
        initial=(routes["transfer"]|routes["assisted"]|extra["additional"]
                 if mode=="full" else extra[mode])
        more=unique([r for r in rows if r["kind"]=="last" and r["mode"]==mode],"id")
        sep=unique([dict(r,lower=str(max(int(r["source"]),int(r["target"]))))
                    for r in axes if r["mode"]==mode],"id")
        check(all(opt[u]["pair"]==t["pair"] and check_proof(t,8) for u,t in more.items()),"cofactors")
        check(all(t["different"]=="0" and check_proof(t,6) for t in sep.values()),"separated pair")
        book=initial|more|sep
        check(book.keys()==opt.keys() and len(book)==len(initial)+len(more)+len(sep),
              "suite coverage on intersection")
        traces[mode]=trace_summary(list(book.values()))
    check(failed in routes["transfer"] and failed not in set().union(*[
        routes[k] for k in ("raw","masked","short","cones")],extra["factor"]),"mixed domains")
    return dict(failed=failed,calls=sorted([[int(t[k])for k in ("calls","distinct","boundary","added")]
                                           for t in sites.values()]),traces=traces)


def bridges(index,units):
    raw=unique(units,"project","unit")
    parents={u for u,t in index.items() if t["kind"]=="end" and not int(t["old_side"])}
    bridge=unique(load(POST,"bridge/bridge"),"id")
    check(len(parents)==2 and set(unique(bridge.values(),"parent","kind"))==
          {(u,k)for u in parents for k in ("control","pipeline")},"bridge selection")
    for r in bridge.values():
        u=index[r["parent"]]
        check(r["bitcode"]==raw[u["project"],u["unit"]]["bc"] and
              (r["tgt"]==u["src"] if r["kind"]=="pipeline" else r["pair"]==u["pair"]),
              "same driver")
    tv=linked(POST,"bridge/alive",bridge)
    check(len(unique(tv,"id","kind"))==24 and all(t["status"]=="proved" for t in tv),"terminal checks")
    suites=unique([r for r in load(POST,"rows/cofactors") if r["id"] in bridge],"id","mode")
    stages=unique(load(POST,"match/stages"),"stage","mode")
    data=[]
    for u,t in bridge.items():
        for mode in MODES:
            row=suites[u,mode]
            check(row["pair"]==t["pair"] and check_proof(row,8),"terminal suite")
            data.append([t["project"],t["kind"],mode,*metrics(row)])
    matched=[]
    for (j,mode),t in sorted(stages.items()):
        check(check_proof(t,8),"matched stages")
        matched.append([int(j),mode,*metrics(t)])
    history=load(POST,"domain/domain")
    for r in history:
        check((int(r["live"]),int(r["target"]),int(r["lost"]),int(r["different"]),int(r["gain"]))==
              (2**32-128,2**32,0,0,128),"stack domain")
    edit=load(POST,"domain/edits")
    check(len(history)==2 and len(edit)==4 and
          all(int(t["gain"])==(0 if t["action"]=="complete" and t["site"]=="0" else 128)
              and int(t["different"])==int(t["lost"])==0 for t in edit),"definedness control")
    statuses={name:group(load(POST,name),"status") for name in
              ("stack/checks","domain/proofs","point/point","literal/point")}
    proofs={}
    for name in ("bridge","use","domain"):
        proof_rows=load(POST,name+"/lean")
        check(all(t["native"]==t["ok"]=="1" for t in proof_rows),"generated Lean")
        proofs[name]=len(proof_rows)
    return dict(terminal=data,matched=matched,checks=statuses,native=proofs)


def analyse(folder,items,strict):
    opt={u:t for u,t in items.items()if t["kind"] in ("driver","last")}
    signed={u:t for u,t in items.items()if u not in opt}
    routes,extra=extended(folder/"optim",opt)
    arms=measured(folder/"signed",signed)
    dev=folder.name=="development"
    exact=incidence(signed,arms,"dev" if dev else "M",folder/"signed")
    result=dict(overall=sample(list(items.values())),kinds=group(items.values(),"kind"),
                references=dict(optim=external(folder/"optim",opt),signed=external(folder/"signed",signed,False)),
                complete=group(exact.values(),"method"),optim={},signed={})
    groups={"all":set(items)}
    if not dev:
        result["context"]=after_optimizer(opt,routes,extra)
        seen,checks,vertical=coupled(signed,arms,exact)
        result["charges"]=dict(Counter(f"{r['h']},{r['t']}" for r in vertical.values()))
        groups.update(strict=strict,late={k for k,t in signed.items()if t["kind"]=="end"},
                      initial={k for k,t in signed.items()if t["kind"]=="start"})
        result["strict"]=sample([items[u] for u in strict])
    for name,ids in groups.items():
        if ids&opt.keys():
            result["optim"][name]=opt_group(routes,extra,opt,ids&opt.keys())
        if ids&signed.keys():
            chosen=ids&signed.keys()
            row=measure_group(signed,arms,chosen)
            if not dev:
                row["final"]=prices(seen,checks,exact,chosen)
            result["signed"][name]=row
    return result


def compute():
    verify(ROOT,INDEX)
    first=ROOT/"first"
    census,units=catalog("M",first)
    ledger,index=selected(first)
    decisions={k:group([r for r in ledger if r["kind"]==k],"decision")for k in KINDS}
    check(all(sum(decisions[k].values())==census[k+"_added"] for k in KINDS),"lost occurrence")
    before,strict=history(index,first,"ABCDEFGHIJKL")
    after,expanded=history(index,POST/"macro","ABCDEFGHIJKL")
    check(strict<expanded and len(expanded-strict)==4,"macro recovery")
    diff={d:audit_repeat(first/d,ROOT/"repeat"/d)for d in ("","optim","signed")}
    check(diff=={"":{},"optim":{},"signed":{"exposure":{"trials":1}}},"M repetition")
    change,=load(ROOT,"differences")
    for tag in ("first","repeat"):
        a=unique(load(ROOT/tag,"signed/exposure"),"id","mode")
        check(a[change["id"],change["mode"]]["trials"]==change[tag],"attempt history")
    dev=ROOT/"development"
    raw,pilot=selected(dev)
    old=unique(load(EXP,"prior-M"),"id")
    check(len(raw)==len(old)==101 and all(all(t[k]==v for k,v in old[t["id"]].items()) for t in raw),
          "M development ledger")
    return dict(census=census,raw=len(ledger),decisions=decisions,before=before,after=after,
                repeat=diff,first=analyse(first,index,strict),bridge=bridges(index,units),
                pilot=analyse(dev,pilot,set()))


def tables(report):
    first=report["first"]
    status=[]
    for name,title in (("all","All"),("strict","Strict")):
        a=first["optim"][name]
        c=first["signed"][name]
        status.append([title,a["n"],a["direct"],a["tests"],a["extended"]["n"],
                       c["n"],c["counted"],c["guarded"]["core"],c["guarded"]["total"]])
    trials=[]
    for name,title in (("initial","Initial"),("late","Final"),("all","All"),("strict","Strict")):
        data=first["signed"][name]["final"]
        for mode in MODES:
            r=data[mode]
            trials.append([title+" ("+mode+")",r["n"],data["changed"],r["all_hit"],*r["sums"]])
    return {"tables/milestones.tex":table(
        r"Sample & Pairs & Eq. & Base & Ext. & Sites & Counts & Base & Ext.",status),
            "tables/marginal.tex":table(
        r"Stage and view & $n$ & Hit & All & $k$ & Word & Flag & Both",trials)}
