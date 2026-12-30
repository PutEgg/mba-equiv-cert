"""Audit selection, scores, independent repetition and post-score analyses.

This is an offline recount from numerical records. To reconstruct the
programs and repeat the checks themselves see experiments/programs/README.md.
"""
from collections import Counter
from fractions import Fraction
from hashlib import sha256
import importlib.util
import json
from math import comb

from confirmation import key
from holdout import EXP, check, digest, is_key, join, rows
from validation import verify

ROOT = EXP/"holdout-JK"
FIRST = ROOT/"first"
AGAIN = ROOT/"repeat"
POST = ROOT/"followup"
PIN = "d9ae1694720b7df036ca131caff3739823fa2a22f8b54a81118b3bfa6e2c2774"
MANIFEST = {
    "J":(27,1893,"60a898cdcf6fc335d796d888d3c61cedee624621da16ddb2786c37598f8856e4",
         "181c91cfaae816a9e250410104b776c2febad35b1da3d121020502dc0ae90974"),
    "K":(1,3634,"5692786ba18c195fc4f8c5e3ce9213cc2dc5a780b7884cb13dee02b09e6dcde6",
         "55c87661b55e139663dc5bb23bdd10dafe60097584b3d966d4cb4f4010e59829")}
PRIOR = "87cc8c9bbc14df9528bd437ff175673d7bba55c18e2700a095f8eab85043e982"


def loc(t):
    return t["wave"],t["project"],t["unit"]


def at(t):
    return (*loc(t),t["function"])


def kept(data):
    return {t["id"]:t for t in data if t["decision"]=="keep"}


def count(rows,keys):
    return [sum(int(t[k]) for t in rows) for k in keys.split()]


def inventory():
    verify(ROOT,PIN)
    for file in ("selection.csv","archives.csv","units.csv","ledger.csv","paths/ledger.csv",
                 "paths/units.csv","paths/summary.json","controls/screen.csv"):
        check(digest(FIRST/file)==digest(AGAIN/file),"selection repeated "+file)
    sels=rows(FIRST/"selection.csv")
    check(len(sels)==7 and len({(x["group"],x["kind"]) for x in sels})==7 and
          all(is_key(x["sha256"]) and int(x["size"])>0 for x in sels),"rebuild inputs")
    archives=rows(FIRST/"archives.csv")
    a=rows(FIRST/"units.csv")
    p=rows(FIRST/"paths/units.csv")
    units={loc(t):t["sha256"] for t in p}
    check(len(p)==len(units)==len(a) and units=={loc(t):t["sha256"] for t in a} and
          len(archives)==28 and all(is_key(v) for v in units.values()),"file units")
    hist=rows(POST/"history/overlap.csv")
    check(len(hist)==len(units) and units=={loc(t):t["sha256"] for t in hist},"past files")
    copies={loc(t):int(t["copies"]) for t in hist}
    for t in hist:
        check(int(t["copies"])==sum(int(t[k]) for k in "ABCDEFGHI")==int(t[{"J":"G","K":"H"}[t["wave"]]]),
              "source overlap")
    result={}
    for w,(n,m,sha,filenames) in MANIFEST.items():
        file=EXP/("sources-"+w+".json")
        manifest=json.loads(file.read_bytes())
        ar=[r for r in archives if r["wave"]==w]
        check(digest(file)==sha and n==len(ar)==len(manifest) and
              {t["id"]:t["rev"] for t in manifest}=={t["project"]:t["rev"] for t in ar} and
              all(is_key(t["sha256"]) and int(t["files"])>0 for t in ar),"archive identity")
        data=[t for t in p if t["wave"]==w]
        names="".join(t["project"]+"/"+t["unit"]+"\n" for t in data)
        check(len(data)==m and sha256(names.encode()).hexdigest()==filenames,"ordered file inventory")
        controls=[t for t in a if t["wave"]==w]
        byname={loc(t):t for t in controls}
        for t in data:
            r=byname[loc(t)]
            check(t["compiled"]==r["early_compiled"]==r["optimized_compiled"] and
                  t["failed"]==r["early_failed"]==r["optimized_failed"] and
                  int(t["compiled"])+int(t["failed"])==int(t["units"])==1 and
                  t["candidate"]==r["early_candidate"] and t["eligible"]==r["early_eligible"],
                  "inconsistent early programs")
            for stage in ("early","optimized"):
                check(int(r[stage+"_candidate"])==int(r[stage+"_eligible"])+
                      sum(int(v) for k,v in r.items() if k.startswith(stage+"_excluded_")),"attrition")
            for track in ("direct","passes"):
                check(int(t["eligible"])==sum(int(v) for k,v in t.items() if k.startswith(track+"_")),
                      "optimization accounting")
        c=Counter({k:sum(int(x[k]) for x in data) for k in list(data[0])[4:]})
        c.update({k:sum(int(x[k]) for x in controls) for k in list(controls[0])[4:]})
        c.update(archives=n,copies=sum(copies[loc(t)]>0 for t in data))
        result[w]=dict(c)
    return result,copies


def screen(census):
    check(digest(EXP/"prior-J.csv")==PRIOR,"earlier comparisons")
    records=rows(EXP/"prior-J.csv")
    past,old=({t["pair"] for t in records if t["stratum"]==k} for k in ("paths","legacy"))
    check((len(past),len(old),len(records))==(73,1347,1420),"prior registry")
    data=rows(FIRST/"paths/ledger.csv")
    used=set()
    for t in sorted(data,key=lambda x:(x["track"]=="passes",x["id"])):
        pair=t["pair"]
        why="prior" if pair in past else "duplicate" if pair in used else "keep"
        check(t["decision"]==why and is_key(pair) and t["track"] in ("passes","direct"),"path order")
        used.add(pair)
    controls=rows(FIRST/"ledger.csv")
    docs=rows(FIRST/"controls/screen.csv")+rows(POST/"oversize/screen.csv")
    check(len(docs)==len(controls)*15,"all former serializations")
    for t in controls:
        matches=[x for x in docs if x["id"]==t["id"]]
        check(sorted(int(x["parameter"]) for x in matches)==list(range(-2,13)) and
              all(is_key(x["key"]) and int(x["legacy"])==(x["key"] in old) and
                  int(x["directed"])==(t["pair"] in past) and x["legacy"]==x["directed"]=="0"
                  for x in matches),"registry hit")
    used=set()
    for w in "JK":
        c=census[w]
        cmp=[t for t in data if t["wave"]==w]
        ctrl=[t for t in controls if t["wave"]==w]
        check(sum(t["track"]=="direct" for t in cmp)==c["direct_changed"] and
              sum(t["track"]=="passes" for t in cmp)==c["passes_changed"] and
              sum(t["stage"]=="early" for t in ctrl)==c["early_eligible"] and
              sum(t["stage"]=="optimized" for t in ctrl)==c["optimized_eligible"],"candidate census")
        n=0
        for t in sorted(ctrl,key=lambda x:(x["stage"]!="early",x["blocks"]=="1",
                                             key("body-v2",x["pair"]),x["id"])):
            eligible=int(t["site"])>=0 and int(t["left_ops"])<=48
            why="size" if not eligible else "duplicate" if t["pair"] in used else "cap" if n>=96 else "keep"
            check(t["decision"]==why and int(t["eligible_trace"])==eligible,"control eligibility")
            if why=="keep":
                n+=1
                used.add(t["pair"])
    return kept(data),kept(controls),{t["id"]:t for t in controls if t["decision"]=="size"}


def history(paths,controls,copies):
    hist=POST/"history"
    old=rows(hist/"earlier.csv")
    check(len(old)==904 and len({r["word"] for r in old})==873 and
          sum(int(t["count"]) for t in rows(hist/"files.csv"))==59426,"history size")
    for tag in {x["collection"] for x in old}:
        folder=EXP/tag
        filename="cases.csv" if folder.name in ("sign","runtime") else "ledger.csv"
        prev=kept(rows(folder/filename))
        for side in ("left","right"):
            group=[x for x in old if x["collection"]==tag and x["side"]==side]
            check(len(group)==len(prev) and {x["id"] for x in group}==prev.keys(),"old input list")
    prior=Counter(t["word"] for t in old)
    forms=Counter(t["form"] for t in old)
    data=join(hist/"matches.csv",paths|controls)
    for i,t in data.items():
        case=(paths|controls)[i]
        check(t["wave"]==case["wave"] and t["group"]==("compiler" if i in paths else "control")
              and int(t["copies"])==copies[loc(case)] and
              prior[t["left"]]==int(t["source"])==prior[t["right"]]==int(t["target"])==0 and
              forms[t["first"]]==int(t["old_first"])==forms[t["second"]]==int(t["old_second"])==0,
              "older word or skeleton")
    return data


def proof(ok,d,size):
    check((is_key(d) and int(size)>0) if ok else (not d and not int(size)),"proof reference")


def trials(t,field,ok):
    seq=t[field].split()
    check(0<=len(seq)<=8 and len(seq)==int(t["method"])+1 and
          (seq[-1:]==["verified/verified"])==ok and "verified/verified" not in seq[:-1],
          "two-consumer attempts")


def actual(folder,cases):
    alive=join(folder/"alive.csv",cases)
    for i,t in cases.items():
        r=alive[i]
        check(all(t[k]==r[k] and is_key(r[k]) for k in ("src","tgt")),"Alive2 modules")
    return alive


def pipeline(folder,paths):
    lean=join(folder/"lean.csv",paths)
    smt=join(folder/"solver.csv",paths)
    raw=join(folder/"full.csv",paths)
    alive=actual(folder,paths)
    bridge=join(folder/"bridge.csv",{i for i,t in raw.items() if t["status"]!="1"})
    for i,t in paths.items():
        s=smt[i]
        check(s["status"]==s["live"]=="1" and s["unequal"]==s["unsafe"]=="0" and
              alive[i]["status"]=="proved" and is_key(lean[i]["sha256"]),"optimizer checks")
        check((raw[i]["status"]=="1")==(raw[i]["python"]==raw[i]["js"]=="1") and
              (i not in bridge or ((bridge[i]["method"]=="order")==is_key(bridge[i]["payload"]))),
              "I pipeline")
    return {i:dict(ordinary=int(i not in bridge or bridge[i]["method"]!="unknown"),
                   native=int(lean[i]["native"]),lean=int(lean[i]["ok"])) for i in paths}


def compiler(f,paths):
    result=pipeline(f/"paths",paths)
    bridge=rows(f/"paths/bridge.csv")
    low=join(f/"low.csv",{x["id"] for x in bridge})
    check(all(t["method"]=="unknown" for t in low.values()),"additional projection")
    data=rows(f/"orders.csv")
    check(len(data)==3*len(paths),"optimization schedule")
    for uid,t in paths.items():
        modes={x["mode"]:x for x in data if x["id"]==uid}
        check(set(modes)=={"raw","masked","short"},"three strategies")
        for v in modes.values():
            check(v["pair"]==t["pair"] and v["wave"]==t["wave"] and is_key(v["order"]) and
                  v["status"] in ("verified","unknown"),"order metadata")
            ok=v["status"]=="verified"
            trials(v,"trials",ok)
            proof(ok,v["proof"],v["size"])
        check(all(len({v[k] for v in modes.values()})==1
                  for k in ("order","split","method","trials","status")),"matched strategy outcomes")
        r=modes["short"]
        result[uid].update(initial=int(r["method"]=="0" and r["status"]=="verified"),
                           accepted=int(r["status"]=="verified"),method=int(r["method"]))
    return result


def roundtrip(f,cases):
    allrows=rows(f/"roundtrip.csv")
    index={(t["id"],t["side"],t["kind"]):t for t in allrows}
    check(len(index)==len(allrows)==10*len(cases),"five round-trip tests per side")
    for uid,case in cases.items():
        for side,field in (("left","src"),("right","tgt")):
            a,b,c,d,e=[index[uid,side,k] for k in ("forward","reverse","output","guard","erase")]
            check(a["src"]==b["tgt"]==c["src"]==d["src"]==e["tgt"] and a["tgt"]==b["src"],
                  "emitted LLVM match")
            for t in (a,b,c,d,e):
                check(t["module"]==case[field] and t["query"]==case["pair"] and
                      t["wave"]==case["wave"] and is_key(t["src"]) and is_key(t["tgt"]),"body mismatch")
                allowed={"output":{"value"},"guard":{"domain"},"erase":{"domain","ok"}}
                reason=t["diagnosis"]
                check(reason in allowed.get(t["kind"],{"ok","timeout"}) and
                      t["status"]=={"ok":"proved","timeout":"unknown"}.get(reason,"different"),
                      "wrong comparison class")
    return index


def classifications(folder,cases):
    alive=actual(folder,cases)
    labels=join(folder/"defined.csv",cases)
    counts=join(folder/"models.csv",cases)
    trace=join(folder/"trace.csv",cases)
    for uid,t in cases.items():
        lab,s,r=labels[uid],counts[uid],trace[uid]
        changed=lab["status"]=="difference"
        check(lab["status"]==lab["claim"] in ("equal","difference") and
              alive[uid]["status"]==("different" if changed else "proved") and
              int(lab["native"])==int(not changed),"intervention agreement")
        check(t["pair"]==s["pair"]==r["pair"] and r["wave"]==t["wave"],"control join")
        if s["status"]=="counted":
            check(s["live"]==s["target"] and 0<int(s["live"])<=1<<int(s["bits"]) and
                  s["lost"]==s["gain"]=="0" and (int(s["different"])>0)==changed and
                  int(s["different"])<=int(s["live"]) and min(int(s[x]) for x in ("python","js"))>0,
                  "domain sizes")
        else:
            check(s["status"]=="unknown" and not s["live"] and not s["different"],"unresolved count")
        for mode in ("whole","local"):
            proof(bool(r[mode]),r[mode],r[mode+"_size"])
        trials(r,"global_trials",bool(r["whole"]))
        check(bool(r["local"])==(r["local_replay"]=="verified/verified") and
              (r["result"]=="verified")==bool(r["whole"] or r["local"]) and
              (r["stage"]=="packed")==is_key(r["goal"]),"joint checks")
        r.update(different=int(changed),counted=int(s["status"]=="counted"))
    return trace


def bind_kernel(folder,controls,extra,paths,wide):
    for typ,groups,sig in (
        ("control",[(folder/"controls",controls),(POST/"oversize",extra)],"defined"),
        ("path",[(folder/"paths",paths),(POST/"wide",wide)],"lean")):
        allcases=groups[0][1]|groups[1][1]
        proof=join(POST/(typ+"-kernel.csv"),allcases)
        for f,cases in groups:
            orig=join(f/(sig+".csv"),cases)
            for i,x in cases.items():
                t=proof[i]
                check(t["kernel"]=="1" and is_key(t["proof"]) and is_key(t["statement"]) and
                      set(t["axioms"].split())<={"Classical.choice","propext","Quot.sound"} and
                      t["original"]==orig[i]["lean" if typ=="control" else "sha256"],"kernel evidence")
                if typ=="path":
                    check(x["pair"]==t["payload"] and x["wave"]==t["group"],"compiler term")
                else:
                    check(t["pair"]==x["pair"] and t["claim"]==orig[i]["claim"],"control term")


def translation(paths,controls):
    a,b=[roundtrip(f,paths)|roundtrip(f/"controls",controls) for f in (FIRST,AGAIN)]
    unknown={k:v for k,v in a.items() if v["status"]=="unknown"}
    retry=rows(POST/"retry.csv")
    check(len(retry)==len(unknown)==12 and {t["id"] for t in retry}==
          {i for i,t in (paths|controls).items() if t["function"]=="mak"},"unresolved translations")
    for t in retry:
        before=unknown.pop((t["id"],t["side"],t["kind"]))
        check(t["status"]=="proved" and all(t[k]==v for k,v in before.items()
              if k not in ("us","status","diagnosis")),"new timeout, identical inputs")
    check(not unknown and a.keys()==b.keys(),"missing retry")
    for k,x in a.items():
        y=b[k]
        check(all(v==y[key] for key,v in x.items() if key not in ("status","diagnosis","us")) and
              (x["status"]==y["status"] or (x["status"]=="unknown" and y["status"]=="proved")),
              "different emitted module")
    def tally(d):
        return dict(directions=sum(t["kind"] in ("forward","reverse") for t in d.values()),
                    timeout=sum(t["status"]=="unknown" for t in d.values()),
                    toggle=sum(t["kind"]=="output" for t in d.values()),
                    guard=sum(t["kind"]=="guard" for t in d.values()),
                    erased=sum(t["kind"]=="erase" and t["status"]=="different" for t in d.values()))
    return dict(first=tally(a),repeat=tally(b),retry=len(retry))


def complete(labels):
    out={}
    for uid,r in labels.items():
        k,w,f,lo,h,hi=count([r],"k word flag low hits high")
        check(k>0 and w in (k,k+1) and f in (k,k+1) and 0<=lo<=h<=hi<=k and
              (hi>0)==bool(r["different"]) and int(r["log_card"])>=k,"trace optimum")
        out[uid]=dict(k=k,word=w,flag=f,low=lo,hits=h,high=hi,changed=int(hi>0),
                      missed=int(h==0<hi),avoidable=int(lo==0<hi))
    return out


def supplements(paths,controls,extra,compiler_score,raw):
    wide=kept(rows(POST/"wide/ledger.csv"))
    case,=wide.values()
    check((case["wave"],case["track"],case["function"])==("J","direct","MUL32HR"),
          "ordinary follow-up")
    src,=rows(POST/"wide/units.csv")
    original,=[x for x in rows(FIRST/"paths/units.csv") if loc(x)==loc(src)]
    check(original["direct_flag_width"]==original["passes_flag_width"]=="1" and
          src["sha256"]==original["sha256"],"width follow-up")
    info,=pipeline(POST/"wide",wide).values()
    check(info["ordinary"]==info["lean"]==0,"initial product diagram or Lean")
    bind_kernel(FIRST,controls,extra,paths,wide)
    for record in [*roundtrip(POST/"extra",wide).values(),*roundtrip(POST/"oversize",extra).values()]:
        check(record["status"]!="unknown","follow-up translation")
    cones=join(POST/"cones.csv",paths|wide)
    for i,r in cones.items():
        ok=r["result"]=="verified"
        proof(ok,r["proof"],r["size"])
        check(r["pair"]==(paths|wide)[i]["pair"] and (r["attempts"].endswith("verified/verified"))==ok
              and (ok or (i in paths and compiler_score[i]["accepted"])),"cone acceptance")
    fixes=join(POST/"repair.csv",{i for i,t in raw.items() if t["result"]!="verified"})
    for i,t in fixes.items():
        r=raw[i]
        check(t["initial"]==r["stage"] and t["pair"]==r["pair"] and is_key(t["proof"]) and
              int(t["same_basis"])==(t["basis"]==r["basis"])==(t["wave"]=="J") and
              t["plan"]==("slice" if t["wave"]=="J" else "global"),"repair")
        if int(t["same_basis"]):
            check(all(t[k]==r[k] for k in ("k","log_card","hits","low","high","flag")) and
                  int(t["word"])==int(r["word"])+int(t["revised"]),"same inputs")
    check(sum(int(x["revised"]) for x in fixes.values())==1,"one invalid proposal")
    restored={i:{**r,**fixes.get(i,{})} for i,r in raw.items()}
    selected=complete({i:r for i,r in raw.items() if i not in fixes})
    alltraces=complete(restored)
    products=join(POST/"product.csv",{i for i,r in raw.items() if not r["counted"]})
    for i,t in products.items():
        n,h=int(t["width"]),int(t["rows"])
        scale=t["kind"]=="scale"
        check(t["kind"] in ("scale","high") and t["pair"]==controls[i]["pair"] and
              t["rows"]==t["square"] and t["lost"]==t["gain"]=="0" and
              t["live"]==t["target"] and int(t["live"])==n<<(n if scale else 2*n)
              and int(t["different"])==h*(n-1) and
              h==(1<<(n-1) if scale else 2830217712105931948),"product counts")
    prod_id,=[i for i,t in products.items() if t["kind"]=="high"]
    check(alltraces[prod_id]["k"]==alltraces[prod_id]["high"]==7 and alltraces[prod_id]["hits"]==0,
          "missed high product")
    steps=join(POST/"steps.csv",{i for i,r in fixes.items() if r["flag_log"]=="0"})
    for i,r in steps.items():
        m=int(r["m"])
        a,b=m*m//4*(m-2),(m-2)**2//4*m
        check(r["pair"]==controls[i]["pair"] and m==32 and count([r],
              "k log_card classes first second two three total sets")==
              [5,9*m-1,6,m,2*m-1,a,b,a+b,comb(2*m,5)] and
              count([alltraces[i]],"k word flag low high")==[5,5,5,2,3],"all-ones family")
    extra_id,=extra
    check(len(steps)==2 and extra[extra_id]["left_ops"]=="50" and extra[extra_id]["function"]=="get_some_moves",
          "two step queries and one size exclusion")
    oversized=classifications(POST/"oversize",extra)[extra_id]
    recovered=join(POST/"replay.csv",extra)[extra_id]
    check(oversized["stage"]=="rank" and oversized["counted"]==0 and
          recovered["pair"]==extra[extra_id]["pair"],"size exclusion follow-up")
    one=complete({extra_id:{**oversized,**recovered}})[extra_id]
    check(count([one],"k word flag low hits high")==[34,35,35,0,12,31],"partition optimum")
    data=rows(POST/"parts.csv")
    check(sorted(int(x["part"]) for x in data)==list(range(32)) and
          all(x["live"]==x["target"] and int(x["live"])==1<<128 and x["gain"]==x["lost"]=="0"
              and 0<=int(x["different"])<=1<<128 for x in data),"partitioned counts")
    one["live"],one["different"]=count(data,"live different")
    one["log_card"],one["python"],one["js"]=count([recovered],"log_card python js")
    check(one["different"]==4961474762782787676457742213343283773440,"sum over counts")
    return selected,alltraces,dict(oversize=one,steps=len(steps),repair=len(fixes),
              cones=sum(x["result"]=="verified" for x in cones.values()),products=len(products),
              high={k:int(products[prod_id][k]) for k in ("live","different","rows")})


def negatives(raw):
    expected={}
    for t in rows(FIRST/"orders.csv"):
        if t["proof"]:
            expected[t["id"],t["mode"]]=t["pair"],t["proof"]
    for uid,t in raw.items():
        for k in ("whole","local"):
            if t[k]:
                expected[uid,k]=t["pair"],t[k]
    for name in ("cones","repair","replay"):
        for t in rows(POST/(name+".csv")):
            if t["proof"]:
                expected[t["id"],"partition" if name=="replay" else name]=t["pair"],t["proof"]
    data=rows(POST/"negative.csv")
    check(len(data)==len(expected) and expected=={(t["id"],t["route"]):(t["pair"],t["proof"]) for t in data}
          and all(t["python"]==t["js"]=="1" and t["negative1"]==t["negative2"]=="2"
                  for t in data),"standalone repeat and negatives")
    return dict(plans=len(data),negatives=2*len(data))


def reproducibility(a,b):
    diff=Counter()
    check(a.keys()==b.keys(),"same controls")
    for i,r in a.items():
        q=b[i]
        for k,v in r.items():
            if k.endswith("_us"):
                continue
            if k in ("whole","local","basis","goal"):
                check(bool(v)==bool(q[k]),"same evidence type")
            if v!=q[k]:
                diff[k]+=1
                check(k in ("goal","whole","local","whole_size","local_size","basis","local_trials","hits"),
                      "changed trace score "+k)
                if k=="hits":
                    check(i.startswith("ee42f1d4") and (v,q[k],q["low"],q["high"])==("6","4","1","6"),
                          "sensitivity to points")
    for name in ("paths/lean","paths/solver","paths/full","paths/alive","paths/bridge","low","orders",
                 "controls/alive","controls/models","controls/defined"):
        def normalized(folder):
            return sorted(tuple((k,v) for k,v in row.items() if k!="us" and not k.endswith("_us")
                                and k!="lean") for row in rows(folder/(name+".csv")))
        check(normalized(FIRST)==normalized(AGAIN),"repeat "+name)
    initial={t["id"]:t["lean"] for t in rows(FIRST/"controls/defined.csv")}
    diff["live_proof"]=sum(initial[x["id"]]!=x["lean"] for x in rows(AGAIN/"controls/defined.csv"))
    check((diff["basis"],diff["goal"],diff["hits"],diff["live_proof"])==(4,9,1,8),"replay differences")
    return dict(diff)


def spectrum():
    """Recompute the complete polynomial from the released numerical histogram."""
    folder=POST/"field"
    t,=rows(folder/"summary.csv")
    i=t["id"]
    earlier=EXP/"holdout-I"
    job,=[x for x in rows(earlier/"ledger.csv") if x["id"]==i]
    src,=[x for x in rows(earlier/"trace.csv") if x["id"]==i]
    check(job["function"]=="doMask256" and job["pair"]==t["pair"] and
          src["payload"]==t["basis"] and src["k"]==t["k"]=="12","field input")
    spec=importlib.util.spec_from_file_location("basis_polynomial",EXP/"basis_polynomial.py")
    module=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    data=rows(folder/"weights.csv")
    h=Counter({(int(r["zero"]),int(r["label"]),int(r["failed"])):int(r["weight"]) for r in data})
    check(len(h)==len(data)==73 and len({v for _,v,_ in h})==43 and
          not any(g and b for g,v,b in h),"classes")
    n,m,k=int(t["live"]),int(t["changed"]),int(t["k"])
    active=sum(x for (g,_,_),x in h.items() if not g)
    check(n==sum(h.values())==((1<<32)+1024)<<32 and active==1024<<32 and
          sum(x for (_,_,b),x in h.items() if b)==m==248<<32,"histogram cardinalities")
    values,parts,dims,bounds=module.count(h,k)
    stats,=rows(folder/"sampling.csv")
    check(dims+bounds==count([t],"active inactive left right")==[8,6,44602,212] and
          count([stats],"nodes states joins indexed")==[33742,157708,5808,21] and
          is_key(stats["sha256"]) and int(stats["tickets"])==sum(values),"unranking counts")
    d=rows(folder/"distribution.csv")
    check(set(parts)=={6,7,8} and len(d)==13 and all(count([v],"hits total with6 with7 with8")==
          [j,values[j],*[parts[g][j] for g in (6,7,8)]] for j,v in enumerate(d)),"all coefficients")
    check([j for j,v in enumerate(values) if v]==list(range(8)),"interval support")
    q=(1<<31)-16
    giant={v for (g,v,b),n in h.items() if n==(q<<31)}
    check(len(giant)==4 and all(g==1 and not b and n==(q<<31) for (g,v,b),n in h.items() if v in giant)
          and len(module.span(giant))==3 and len(module.span(v for g,v,b in h if v not in giant))==10,
          "rank of large and small positions")
    sub=rows(folder/"dilution.csv")
    p2,p3=[[int(t[k]) for t in sub] for k in ("two","three")]
    check([int(t["hits"]) for t in sub]==list(range(k+1)) and
          all(x>=0 for x in p2+p3) and min(sum(p2),sum(p3))>0,"coefficient dimensions")
    reduced=Counter({(g,v,b):(n//q if v in giant else n) for (g,v,b),n in h.items()})
    check([x+y for x,y in zip(p2,p3,strict=True)]==module.count(reduced,k)[0] and
          [x*q**2+y*q**3 for x,y in zip(p2,p3,strict=True)]==values,"two power coefficients")
    conditional=[1-Fraction(v[0],sum(v)) for v in (p2,p3)]
    check(Fraction(939726,10**6)<min(conditional)<max(conditional)<Fraction(939742,10**6),
          "uniform family interval")
    size=sum(values)
    hit=1-Fraction(values[0],size)
    mean=Fraction(sum(j*v for j,v in enumerate(values)),size)
    baseline=lambda j:1-Fraction(comb(active-m,j),comb(active,j))
    matched=sum(baseline(j)*sum(v) for j,v in parts.items())/size
    random=1-Fraction(comb(n-m,k),comb(n,k))
    check(random<matched<hit<baseline(k) and hit==
          Fraction(181385261558699298887855154697,193019210080204861555093798912),"weighted probability")
    return dict(labels=len(h),classes=len({v for g,v,z in h}),n=n,m=m,k=k,bases=size,weights=values,
                nodes=int(stats["states"]),joins=int(stats["joins"]),indexed=int(stats["indexed"]),
                left=bounds[0],right=bounds[1],
                conditional=[str(p) for p in conditional],q=q,
                exact_hit=str(hit),hit=float(hit),random=float(random),matched=float(matched),
                active=float(baseline(k)),complete=float(Fraction(size,comb(n,k))),mean=float(mean),
                strata={j:dict(total=sum(v),mass=float(Fraction(sum(v),size)),random=float(baseline(j)),
                                hit=float(1-Fraction(v[0],sum(v)))) for j,v in parts.items()})


def strata(paths,controls,hist,score,raw,selected,alltraces):
    result={}
    for w in "JK":
        for how in ("all","file","token"):
            def valid(i):
                t=hist[i]
                return t["wave"]==w and (how=="all" or (how=="file" and not int(t["copies"])) or
                                          (how=="token" and not any(int(t[j]) for j in "ABCDEFGHI")))
            a,b=([i for i in d if valid(i)] for d in (paths,controls))
            report={}
            for tag,ids,cases in (("optimizer",a,paths),("control",b,controls)):
                report[tag]=dict(n=len(ids),locations=len({at(cases[i]) for i in ids}),
                                  multi=sum(int(cases[i]["blocks"])>1 for i in ids),
                                  projects=len({cases[i]["project"] for i in ids}),
                                  shapes=len({(hist[i]["first"],hist[i]["second"]) for i in ids}))
            report["optimizer"].update(direct=sum(paths[i]["track"]=="direct" for i in a),
                    **{s:sum(score[i][s] for i in a) for s in ("ordinary","lean","native","initial","accepted")})
            report["control"].update(early=sum(controls[i]["stage"]=="early" for i in b),
                    changed=sum(raw[i]["different"] for i in b),counted=sum(raw[i]["counted"] for i in b),
                    whole=sum(bool(raw[i]["whole"]) for i in b),local=sum(bool(raw[i]["local"]) for i in b),
                    both=sum(bool(raw[i]["local"] and raw[i]["whole"]) for i in b),
                    overlap=len({at(paths[i]) for i in a}&{at(controls[i]) for i in b}),
                    shared_source=len({hist[i]["left"] for i in a}&{hist[i]["left"] for i in b}))
            for label,data in (("verified",selected),("supplemented",alltraces)):
                xs=[data[i] for i in b if i in data]
                r=report[label]=dict(n=len(xs),**{k:sum(t[k] for t in xs) for k in alltraces[b[0]]})
                r.update(extra_word=r["word"]-r["k"],extra_flag=r["flag"]-r["k"])
            result[w+"_"+how]=report
    return result


def laws():
    # Import the standard-library recount without loading the optional
    # compiler, solver and formal verification dependencies.
    import sys
    sys.path.insert(0,str(EXP))
    try:
        from law_report import report
        return report(ROOT)
    finally:
        sys.path.pop(0)


def probability_table(data):
    def probability(q):
        v=Fraction(q)
        if v==1:
            return "$1$"
        if v<Fraction(1,10000):
            mantissa,exponent=f"{float(v):.4e}".split("e")
            return "$"+mantissa+r"\cdot 10^{"+str(int(exponent))+"}$"
        return "$"+f"{float(v):.6f}"+"$"

    def interval(lo,hi):
        # Round the lower endpoint down and the upper endpoint up.
        a,b=Fraction(lo),Fraction(hi)
        if a==b:
            return probability(a)
        m=10**6
        x,y=(a*m).__floor__(),(b*m).__ceil__()
        check(x<=a*m and y>=b*m,"outward rounding")
        return f"$[{x/m:.6f},{y/m:.6f}]$"

    def name(t):
        if t["wave"]=="J":
            return t["symbol"].replace("get_some_potential_moves","Edax").replace("Lizard_","Lizard ")
        if t["unit"]=="bf":
            return "bf / "+t["symbol"]
        return t["unit"]

    table=[r"\begin{tabular}{@{}llrrrrrc@{}}",r"\toprule",
           r"Function or file & IR & $k$ & Range & Hit & Random & Uniform minimum & Change \\",
           r"\midrule"]
    for w,wave in [("J","Application code"),("K","GCC tests")]:
        sub=sorted([x for x in data.values() if x["wave"]==w],key=lambda x:(name(x),x["stage"]))
        if w=="K":
            table.append(r"\midrule")
        table.append(r"\multicolumn{8}{@{}l}{\textit{"+wave+r"}} \\")
        for x in sub:
            table.append(" & ".join([
                r"\texttt{"+name(x)+"}",x["stage"][0].upper(),str(x["k"]),
                f'$[{x["min_hits"]},{x["max_hits"]}]$',str(x["hits"]),probability(x["random"]),
                interval(x["low"],x["high"]),r"$+$" if x["higher"] else r"$-$"])+r" \\")
    return "\n".join(table+[r"\bottomrule",r"\end{tabular}",""])


def compute():
    census,copies=inventory()
    paths,controls,extra=screen(census)
    hist=history(paths,controls,copies)
    score=compiler(FIRST,paths)
    check(score==compiler(AGAIN,paths),"order sensitivity")
    raw=classifications(FIRST/"controls",controls)
    rep=reproducibility(raw,classifications(AGAIN/"controls",controls))
    selected,full,post=supplements(paths,controls,extra,score,raw)
    split=strata(paths,controls,hist,score,raw,selected,full)
    check(count([split[w+"_all"]["optimizer"] for w in "JK"],"n initial accepted ordinary native")==
          [18,11,15,14,16] and count([split[w+"_all"]["control"] for w in "JK"],
          "n whole local both changed counted")==[35,28,27,27,22,30],"primary endpoints")
    return dict(census=census,groups=split,post=post,repeat=rep,translation=translation(paths,controls),
                sensitivity=negatives(raw),spectrum=spectrum(),law=laws())


def tables(data):
    def table(start,rows):
        n=1+start.count("&")
        lines=[r"\begin{tabular}{@{}l"+"r"*(n-1)+r"@{}}",r"\toprule",start+r" \\",r"\midrule"]
        for t in rows:
            if t is None:
                lines.append(r"\midrule")
                continue
            check(len(t)==n,"table width")
            lines.append(" & ".join(format(x,",") if type(x) is int else x for x in t)+r" \\")
        return "\n".join(lines+[r"\bottomrule",r"\end{tabular}",""])

    compiler=[]
    trace=[]
    for tag,name in (("J_all","Applications"),("K_all","GCC"),("K_file","GCC, new file"),
                     ("K_token","GCC, new name")):
        c=data["groups"][tag]
        p,r=c["optimizer"],c["control"]
        if tag=="K_file":
            compiler.append(None)
            trace.append(None)
        compiler.append([name, p["n"],p["direct"],p["multi"],p["shapes"],p["ordinary"],
                         p["initial"],p["accepted"]])
        t=c["verified"]
        trace.append([name,r["n"],r["changed"],r["whole"],r["local"],r["both"],t["n"],
                      t["extra_word"],t["extra_flag"],t["changed"],t["missed"]])

    totals=[]
    for tag,stage in (("J_all","Locked J"),("K_all","Locked K"),
                      ("J_all","Extended J"),("K_all","Extended K")):
        x=data["groups"][tag]["verified" if stage.startswith("Locked") else "supplemented"]
        if stage=="Extended J":
            totals.append(None)
        totals.append([stage,x["n"],x["k"],x["word"],x["flag"],x["changed"],x["avoidable"],
                       x["missed"],x["low"],x["hits"],x["high"]])
    s=data["spectrum"]
    def pc(p):
        return f"{p*100:.3f}"
    strata=[[j,pc(x["mass"]),pc(x["random"]),pc(x["hit"])] for j,x in s["strata"].items()]
    strata.extend([None,["Weighted",pc(1),pc(s["matched"]),pc(s["hit"])]])
    # Draw the zero-hit outcome in a different shade and label short bars.
    plot=[r"\begin{tikzpicture}[x=1.32cm,y=0.077cm,font=\footnotesize]",
          r"\foreach \v in {0,10,20,30}{",
          r"\draw[rulegray!22] (-.53,\v)--(7.53,\v);",
          r"\node[anchor=east,text=rulegray] at (-.55,\v){\v\%};}"]
    for j,x in enumerate(s["weights"][:8]):
        pct=100*x/s["bases"]
        color="rulegray" if j==0 else "accent"
        plot.extend([rf"\fill[{color}] ({j}-.30,0) rectangle ({j}+.30,{pct:.7f});",
                     rf"\node[above,text=ink] at ({j},{pct:.7f})"+"{"+f"{pct:.3f}"+"};",
                     rf"\node[below,text=ink] at ({j},0)"+"{"+str(j)+"};"])
    plot.extend([r"\node[text=ink] at (3.5,-9){Hits per minimum set};",r"\end{tikzpicture}"])
    return {
        "tables/changes.tex":probability_table(data["law"]),
        "tables/hitlaw.tex":"\n".join(plot)+"\n",
        "tables/locked.tex":table("Sample & Pairs & Driver & Multi & Forms & Prior & First & All",compiler),
        "tables/lockedtrace.tex":table(
            r"Sample & $n$ & Bad & G & L & Both & Either & $+w$ & $+f$ & Bad$^*$ & Miss",trace),
        "tables/lockedpoints.tex":table(
            r"Proofs & $n$ & $k$ & Word & Flag & Bad & Can & Did & Lo & Hit & Hi",totals),
        "tables/stratified.tex":table(r"Active $j$ & Weight (\%) & Random (\%) & Minimum (\%)",strata)}
