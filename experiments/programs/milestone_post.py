"""Bind follow-ups to M and whitelist the numerical release schemas.

No cloned source, LLVM IR, test vectors, concrete goal or input DAG is
part of this output. Reconstruct them locally at the recorded revisions.
"""
from argparse import ArgumentParser
from pathlib import Path

from .extract import fingerprint
from .milestone_release import numeric_table, primary
from .paired import table
from .publish import digest, index, lean, read, require
from .whole_lean import full_statement

# A '#' column is a SHA-256 digest, a '$' column is a short identifier.
# All other columns are integers. Counts below check the reported study.
BODY = "#id #pair #origin tokens #exact #renamed #erased"
DIRECTION = "#id #src #tgt $status us #parent $first $second"
METRICS = "w source target joint lower shared add_target add_source volume left right"
STATS = "python_cells python_live python_nodes python_probes js_nodes js_probes js_live js_cells damaged"
CASE = "#id #parent $project $kind $mode #pair #views #order split fiber #proof size us "
SHEAR = "#id #pair $mode #views #offsets pivot count us "
PRODUCT = (" live different python_cells python_contexts python_nodes python_probes "
           "js_contexts js_nodes js_cells js_probes #proof damaged size")
CENSUS = " live gain target lost different python js"

SCHEMAS = [
    ("bridge","bridge",4,"#id #pair #parent $project $origin opportunity hits event call steps initial "
     "$kind width bits left_ops right_ops left_events right_events #lhs #rhs #src #tgt #graph "
     "#augmented #bitcode #report #ast"),
    ("bridge","alive",24,"#id #pair $kind #src #tgt $status us"),
    ("use","sites",2,"#id $project #pair #bitcode #raw #before #after calls distinct #uses boundary "
     "shift_flag extensions offsets maximum added"),
    ("use","counts",7,"#id $kind #pair #src #tgt live target lost gain different python js #order"),
    ("use","alive",14,"#id $kind #pair #src #tgt $direction $status us"),
    ("rows","cofactors",14,CASE+METRICS+" "+STATS),
    ("rows","colored",4,CASE+"w k volume word flag low high python_cells python_nodes python_probes "
     "js_nodes js_probes js_cells damaged"),
    ("axes","exposure",8,SHEAR+"w k volume word flag low high"+PRODUCT),
    ("axes","transfer",8,SHEAR+"source target joint volume left right add_source add_target shared w"+PRODUCT),
    ("complete","complete",56,"$arm #id #pair bits $method $window #table independent damaged "
     "live target lost gain different"),
    ("stack","front",2,"#id #parent $project #raw #bitcode functions definitions calls pointers checks "
     "stack loads stores lifetime tbaa #hash_stack blocks_stack #hash_simple blocks_simple "
     "#hash_llvm blocks_llvm #hash_early #hash_final #hash_flipped"),
    ("stack","checks",24,"#id #src #tgt $status us #parent $project $first $second"),
    ("domain","domain",2,"#id #parent kind blocks ops events #bitcode #source #endpoint #restricted "
     "#pair #slice #projection"+CENSUS),
    ("domain","edits",4,"#id $action site #src #variant #pair"+CENSUS),
    ("domain","proofs",18,DIRECTION),
    ("match","stages",6,"#id stage $mode split fiber #pair #views size us #proof "+METRICS+" "+STATS),
    ("point","point",4,DIRECTION),
    ("literal","point",4,DIRECTION),
    ("vertical","lean",30,"#id #statement ok native us"),
    ("vertical","vertical",30,"#id #pair w h t extra calls us z3 #statement #witness"),
    ("addpoints","augmented",60,"#id $mode #pair #base #proof #statement h t extra size damaged w k log "
     "returned bit joint word_log bit_log joint_log"),
    ("macro","files",12,"$wave count bytes #index"),
    ("macro","body",50,BODY),
    ("macro","history",600,"#id $wave unit body symbol exact renamed erased")
]


def capture(source,dest,name,schema,n):
    fields=[s.lstrip("#$") for s in schema.split()]
    tags=lambda key:" ".join(s[1:]for s in schema.split() if s[0]==key)
    data=numeric_table(source/(name+".csv"),dest,name,fields,hashes=tags("#"),names=tags("$"))
    require(len(data)==n,"population of "+name)
    for r in data:
        for k in tags("#").split():
            require(bool(r[k]) or k in ("table","ast"),"missing "+k)
        for k in tags("$").split():
            require((bool(r[k]) or k=="window") and len(r[k])<=32,"label "+k)
        if "proof" in fields:
            f=source/(r["id"]+"-"+r["mode"]+".jsonl")
            require(f.stat().st_size==int(r["size"]) and digest(f)==r["proof"],"proof")
            obj,=read(f)
            require(fingerprint(obj["left"],obj["right"])==r["pair"],"proof input")
            if "views" in r and name!="colored":
                require(fingerprint(obj["views"])==r["views"],"projection")
    return data


def typed_checks(root,out,n):
    terms=read(root/"terms.jsonl")
    folder=root/"typed"
    lean(out,[folder])
    reports=table(out/"lean.csv")
    require(len(terms)==n==len({r["id"] for r in terms}),"statements")
    for t,r in zip(terms,reports,strict=True):
        path=folder/("Check"+t["id"]+".lean")
        require(t["id"]==r["id"] and path.read_bytes()==full_statement(t).encode()
                and digest(path)==r["sha256"],"theorem")
        log=path.with_suffix(".log").read_text()
        if r["ok"]=="1":
            require(r["id"] in log and "sorry" not in log and
                    int(r["native"])==int("._native." in log),"proof log")


def compare_history(out):
    before,after=out/"first",out/"followup/macro"
    require(digest(before/"files.csv")==digest(after/"files.csv"),"older corpus")
    missed=set()
    for name in ("body","history"):
        for a,b in zip(table(before/(name+".csv")),table(after/(name+".csv")),strict=True):
            require(a["id"]==b["id"],"body order")
            if name=="body" and a["tokens"]=="0":
                require(int(b["tokens"])>0 and a["pair"]==b["pair"],"substitution")
                missed.add(a["id"])
            if a["id"] in missed:
                if name=="history":
                    require(all(a[k]==b[k] for k in ("wave","unit","symbol")),"existing fields")
            else:
                require(a==b,"changed an earlier classification")
    require(len(missed)==4,"expansion coverage")


def release(source,out,first):
    result=out/"followup"
    result.mkdir()
    for folder,name,n,schema in SCHEMAS:
        root=source/folder
        dest=result/folder
        dest.mkdir(exist_ok=True)
        capture(root,dest,name,schema,n)
    from .residual_study import display
    base=first/"milestones/signed"
    signed={r["id"]:r for r in read(base/"inputs.jsonl")}
    for r in table(source/"rows/colored.csv"):
        path=source/"rows"/(r["id"]+"-"+r["mode"]+".jsonl")
        obj,=read(path)
        both=display(base,signed[r["id"]]) if r["mode"]=="guarded" else ["all","all"]
        require(obj["view"]==both[0] and fingerprint(both)==r["views"],"source observations")
    compare_history(out)
    for folder,n in (("bridge",4),("use",5),("domain",14)):
        typed_checks(source/folder,result/folder,n)
    for folder,kind in (("bridge","modules"),("stack","front"),("use","isolated")):
        base=source/folder
        if kind=="modules":
            for r in table(base/"alive.csv"):
                paths={digest(f) for f in (base/"modules").glob(r["id"]+"-*.ll")}
                require({r["src"],r["tgt"]}<=paths,"translation files")
        elif kind=="front":
            for r in table(base/"front.csv"):
                for key,h in r.items():
                    if key.startswith("hash_"):
                        require(digest(base/(r["id"]+"-"+key[5:]+".ll"))==h,"inlined function")
        else:
            for t in table(base/"counts.csv"):
                label=fingerprint("context",t["id"],t["kind"],t["pair"])
                for tag,k in (("first","src"),("second","tgt")):
                    require(digest(base/"logs"/(label+"-"+tag+".ll"))==t[k],"use-site query")
    base=source/"vertical"
    inputs=read(base/"witness.jsonl")
    for r,v in zip(table(base/"vertical.csv"),inputs,strict=True):
        key=r["id"]
        require(r["witness"]==fingerprint(v) and digest(base/("Check"+key+".lean"))==r["statement"]
                and len(v["points"])==int(r["extra"]),"divisibility certificate")
    index(out)
    print("Numerical archive",digest(out/"SHA256SUMS"))


if __name__=="__main__":
    ap=ArgumentParser(description=__doc__)
    for key in ("first","repeat","development","followup","output"):
        ap.add_argument(key,type=Path)
    args=ap.parse_args()
    primary(args.first,args.repeat,args.development,args.output)
    release(args.followup,args.output,args.first)
