#!/usr/bin/env python3
"""Fail on changed inputs, stale generated tables or selected stale prose.

This is a consistency check on numerical observations and on named claims,
not a natural-language proof checker or an endorsement of withheld inputs.
"""
from collections import Counter
import csv
from hashlib import sha256
from fractions import Fraction
from math import comb
import json
from pathlib import Path
import re
import programs
from random import Random
from statistics import median

from generate_tables import HERE, DATA, check_inputs, generate, require, solved

ROOT = HERE.parent


def frozen():
    seen = set()
    for line in (ROOT / "docs/FROZEN_FILES.sha256").read_text(encoding="ascii").splitlines():
        digest, name = line.split("  ")
        f = ROOT / name
        require(f.resolve().is_relative_to(ROOT) and name not in seen, "Invalid frozen file list")
        require(sha256(f.read_bytes()).hexdigest() == digest, "Frozen file changed " + name)
        seen.add(name)
    require(len(seen) == 37 and sum(s.startswith("src/") for s in seen) == 31,
            "Unexpected frozen source inventory")
    require({"scripts/mba_equiv_cli.py", "scripts/joint_cli.py", "docs/CERTIFICATE_FORMAT.md",
             "tools/verify_cert_standalone.py", "tools/verify_cert_standalone.mjs",
             "data/third_party/mba_obfuscator/e2_64.jsonl"} <= seen, "Frozen dependencies")
    with (DATA / "locations.csv").open(encoding="ascii", newline="") as f:
        loc = [tuple(map(int, row)) for row in list(csv.reader(f))[1:]]
    require(len(loc) == len(set(loc)) == 2000 and all(i > 0 for _, _, i in loc), "Locations")
    require(Counter((op, d) for op, d, _ in loc[:1000]) ==
            {(op, d): 8 for op in range(5) for d in range(6, 31)}, "LOKI design")
    require(all((op, d) == (5, 0) for op, d, _ in loc[1000:]), "Training rows")
    return len(seen)


def sources():
    main = (HERE / "main.tex").read_text(encoding="utf8")
    fragments = re.findall(r"\\input\{([^}]+)\}", main)
    require(fragments == ["potential", "systems", "windows", "barrel", "observation", "spectrum",
                          "tracecheck", "paired", "joint", "evidence", "real", "discussion",
                          "evaluation", "regression", "programs", "whole", "field",
                          "paths", "confirmation", "traceexp", "casestudy", "locked", "highlaw", "expansion"],
            "Manuscript structure")
    docs = {s: (HERE / (s+".tex")).read_text(encoding="utf8") for s in fragments}
    docs["main"] = main
    tex = "\n".join(docs.values())
    labels = re.findall(r"\\label\{([^}]+)\}", tex)
    require(len(set(labels)) == len(labels), "Repeated label")
    uses = set(re.findall(r"\\(?:eq)?ref\{([^}]+)\}", tex))
    require(uses <= set(labels), "Unresolved references " + str(uses-set(labels)))
    tables = re.findall(r"\\input\{tables/([^}]+)\}", tex)
    require(sorted(tables) == sorted(p.stem for p in (HERE / "tables").glob("*.tex")),
            "Unlinked table")
    cited = {key for group in re.findall(r"\\cite\{([^}]+)\}", tex) for key in group.split(",")}
    entries = re.findall(r"(?m)^@\w+\{([^,]+),", (HERE / "references.bib").read_text(encoding="utf8"))
    require(len(entries) == len(set(entries)) and cited == set(entries), "Check bibliography and citations")
    title = re.search(r"pdftitle=\{([^}]+)\}", main).group(1)
    require(all(title in (ROOT / name).read_text(encoding="utf8")
                for name in ["README.md", "CITATION.cff"]), "Artifact title disagreement")
    abstract = main.split(r"\begin{abstract}")[1].split(r"\end{abstract}")[0].strip()
    require(abstract.isascii() and len(abstract) <= 1920, "arXiv abstract requirements")
    require(not re.search(r"TODO|FIXME|PLACEHOLDER|CVC5_DETAIL|\\citation\{", tex), "Draft marker")
    print(f"{len(tables)} tables, {len(entries)} references, {len(labels)} unique labels")
    return docs


def counts(docs, h, r, p, batches, manifest):
    checked = 0

    def anchor(section, value, template, fmt=","):
        nonlocal checked
        expected = template.replace("#", format(value, fmt))
        require(expected in docs[section], f"Check {section}: {expected}")
        checked += 1

    def ev(value, template):
        anchor("evaluation", value, template)

    def reg(value, template):
        anchor("regression", value, template)

    def ab(value, template):
        anchor("main", value, template)

    require(Counter(x.family for x in h) == {0: 1000, 1: 330, 2: 330, 3: 110, 4: 1000},
            "Composition")
    selection = batches["generator"]
    totals, failures = selection["cell_totals"], selection["cell_non_ok"]
    ev(selection["step7_unaffected_rows_byte_identical"], "The # unaffected tasks")
    ev(sum(totals.values()), "wrapper ran # tasks")
    excluded = {k for k in totals if 100*failures.get(k, 0) > 15*totals[k]}
    require(excluded == {"rov_n3", "rov_n4"} == set(selection["abandoned_cells_gt_15pct"]),
            "Generator exclusions")
    require(len(totals) == 9 and all(n-failures.get(k, 0) >= 110 for k, n in totals.items()
                                    if k not in excluded), "Generator quotas")
    ev(failures["rov_n3"], "failed for # of")
    ev(totals["rov_n3"], "38 of # and")
    ev(failures["rov_n4"], "and # of 172 substitution")
    ev(totals["rov_n4"], "153 of # substitution")
    pools = []
    for group in ((0,), (1, 2, 3), (4,)):
        pool = [i for i, x in enumerate(h) if x.family in group and not x.bw == x.z3 == 1]
        pools.append(len(pool))
        selected = {i for i, x in enumerate(h) if x.family in group and x.review}
        require(selected == set(Random(20261214+300).sample(pool, min(100, len(pool)))),
                "300-second sampling")
        for i in selected:
            x = h[i]
            require((x.bw != 1) == (x.bw300 >= 0) and (x.z3 != 1) == (x.z3300 >= 0),
                    "Extended solver selection")
    ev(pools[0], "all # from LOKI")
    ev(pools[1], "100 of # generator pairs")
    ev(pools[2], "100 of # NeuReduce pairs")
    for b in batches["holdout"]:
        require(b["run1_batch_wall_s"] > 0 and b["shard_certs_gz_bytes"] > 0, "Production cost")
    original = [x for x in h if not x.union]
    native = [x for x in h if not x.n30]
    active = [x for x in h if x.terms > 0]
    review = [x for x in original if x.review]
    cpu = manifest["reuse"]
    ab(len(h), "all # screened 64-bit pairs")
    ab(solved(h, "n30"), "Bitwright proves #")
    require(sum(x.union for x in h) == 1370, "Z3 and Bitwuzla union")
    ev(len(active), "remaining # lists")
    require(median(x.minimum for x in active) == 4 and max(x.minimum for x in active) == 17,
            "Minimum observations")
    syn = manifest["synthesis"]
    ev(syn["feasible"], "gives # feasible supports")
    ev(syn["supports"], "feasible supports out of #")
    ev(syn["found"], "replacements for # sources")
    ev(syn["no_solution"], "excluded this grammar for #")
    ev(syn["median_before"], "node counts were # before")
    ev(syn["median_after"], "before and # after rewriting")
    ev(syn["false_supports"], "admitted # additional supports")
    ev(syn["affected"], "additional supports across # sources")
    ev(syn["error_refuted"], "refuted all # proposals")
    ev(syn["distinct_negative"], "correspond to # distinct ordered pairs")
    ev(syn["uniform_found"], "three of its # proposed rewrites fail")
    require(syn["false_source"] == 1 and syn["first_wrong"] == 3 and
            syn["distinct_positive"] == syn["found"], "Uniform false source and first choices")
    ev(sum(x.bw == x.z3 == 1 for x in h), "both succeeded on # pairs")
    ev(len(original), "Of the # pairs neither proved")
    ev(sum(x.family in (1, 2, 3) for x in original), "# come from the generator")
    ev(sum(x.family == 4 for x in original), "# from NeuReduce")
    ev(solved(h, "n20"), "Bitwright proves # pairs")
    ev(solved(h, "n30"), "and # when enlarged")
    ev(len(native), "All # remaining misses")
    ev(sum(x.union for x in native), "Z3 proves # of those")
    require(all(x.family == 0 and (x.union or x.bw300 == x.z3300 == 1) for x in native),
            "Recovery of residual LOKI cases")
    ev(solved(h, "cvc5"), "cvc5 run proved # pairs")
    require(all(x.cvc5 != 1 or x.union for x in h), "Extra cvc5 proof")
    ev(sum(x.cvc5 == 2 for x in h), "terminated # calls")
    ev(sum(x.cvc5 == 0 for x in h), "another # remained unresolved")
    ev(sum(x.kill for x in h), "all # affected pairs")
    ev(sum(not x.kill and not x.union for x in h), "leaves # misses")
    ev(sum(not x.kill for x in h), "misses among # pairs")
    ev(sum(x.review for x in h), "selected # pairs")
    ev(sum((x.bw300 >= 0)+(x.z3300 >= 0) for x in h), "requiring # calls")
    ev(len(review), "the # pairs missed")
    ev(sum(x.review and x.union for x in h), "the other #,")
    ev(solved(h, "syntactic"), "the # formal successes")
    ev(solved(h, "atom")-solved(h, "syntactic"), "for # additional pairs")
    ev(sum(not x.atom for x in h), "leaving # that neither")
    ev(sum(x.family == 2 and x.residues > 1 for x in h), "# of 330 direct proofs")
    ev(sum(x.residues > 1 for x in original), "only # have that property")
    ev(sum(x.stage == 1 for x in h), "all # direct proofs")
    ev(sum(x.terms == 0 and x.family == 0 for x in h), "# LOKI differences")
    ev(sum(x.edges for x in active), "# reachable edges")
    ev(sum(x.minimum for x in active), "yield # selected")
    ev(sum(x.nonunits > 0 for x in active), "In # cases a nonunit")
    ev(sum(x.nonunits > 0 and x.family == 2 for x in active), "occurs in # of the 330")
    ev(manifest["holdout"]["local_accepted"], "All # passed. For nonempty lists")
    ev(manifest["holdout"]["local_median"], "median witness occupied # bytes")
    ev(manifest["holdout"]["local_max"], "largest occupied # bytes")
    ev(sum(x.extensions for x in active), "considered # extensions")
    ev(sum(x.extensions < x.edges for x in active), "Only # lists, all recursive")
    require(all(x.family == 2 for x in active if x.extensions < x.edges), "Extension winners")
    ev(max(x.max_dim for x in active), "dimension was #")
    ev(max(x.max_generators for x in active), "retained generators was #")
    ev(manifest["observed"]["supports"], "gave # groups")
    ev(manifest["observed"]["multiple"], "Only # contained multiple")
    require(manifest["observed"]["max_columns"] == 3 and manifest["observed"]["recursive"] == 330,
            "Observed reuse ceiling")
    ev(cpu["1024"]["wins"], "tests win on # lists")
    anchor("evaluation", cpu["4096"]["ratio"], "paired ratio of #", ".2f")
    require(cpu["64"]["wins"] == 0 and cpu["4096"]["wins"] == 330, "Synthetic reuse")
    anchor("evaluation", sum(x["run1_batch_wall_s"] for x in batches["holdout"]), r"#\,s of wall", ".3f")
    ev(sum(x.bytes for x in h), "# bytes uncompressed")
    ev(sum(x["shard_certs_gz_bytes"] for x in batches["holdout"]), "# bytes in shared gzip")
    ev(sum(x.mutants for x in h), "Across # negatives")
    ev(sum(x.mutants-x.off_refuted for x in h if x.family == 3), "the # substitution mutants")
    require(sum(x.mutants-x.off_refuted for x in h if x.family == 2) == 12, "Recursive control")
    reg(len({x.left for x in r}), "# distinct left sides")
    reg(len({x.pair for x in r}), "and # distinct ordered pairs")
    reg(sum(not x.changed for x in r), "including # queries")
    reg(sum(x.suite == 1 for x in r), "keeps # returned")
    reg(len({x.source for x in r if x.source}), "# have at least one")
    reg(solved(r, "old"), "all # previously checked")
    reg(solved(r, "result")-solved(r, "old"), "adds #")
    reg(sum(x.old == 2 and x.result == 1 for x in r), "# were previously called")
    reg(sum(x.old == 0 and x.result == 1 for x in r), "# were previously unresolved")
    reg(sum(x.old != 1 and x.stage == 5 and x.result == 1 for x in r), "# use a top-level")
    require(Counter(x.stage for x in r if not x.result) == {0: 69, 18: 4, 15: 3, 16: 1},
            "Unknown reasons")
    require([(x.suite, x.tool, x.stage) for x in r if x.result < 0] == [(1, 3, 17)], "Refutations")
    real = [x for x in r if x.slice]
    reg(len({x.source for x in real}), "# source problems labelled")
    reg(len(real), "yield # returned candidates")
    reg(solved(real, "result"), "All # current successes")
    reg(solved(real, "z3"), "the # Z3 successes")
    require(all(x.result != 1 or x.z3 == 1 for x in real), "Historical Z3 intersection")
    symbolic = [x for x in real if x.tool == 1]
    require(len(symbolic) == len({x.source for x in symbolic}) == 50, "One symbolic candidate per source")
    reg(solved(symbolic, "result"), "with # current proofs")
    reg(solved(symbolic, "z3"), "and # Z3 successes")
    for key, triple in [(1, (121, 121, 121)), (2, (15, 2, 6))]:
        rows = [x for x in real if x.slice == key]
        require((len(rows), solved(rows, "result"), solved(rows, "z3")) == triple, "Program origin")
    reg(len({x.pair for x in real}), "but only # distinct pairs")
    require(sum(x.lshr for x in real) == 12 and
            all(x.lshr == (x.slice == 2 and x.current == 0) for x in real), "Logical shift")
    require(sum(x.current == 2 for x in real) == 1 and
            all(x.current == 1 or x.n30 == 1 for x in real), "Native complementarity")
    require(solved([x for x in real if x.slice == 2], "n30") == 15, "ObfuscatorX native")
    reg(sum(x.bytes for x in r), "# uncompressed certificate bytes")
    for key, suffix in [("cli_batch_8workers", "in total"), ("ext_py_default", "for Python"),
                        ("ext_py_opt", "for optimized Python"), ("ext_node_mjs", "for Node.js")]:
        anchor("regression", batches["regression"][key+"_wall_s"], r"#\,s "+suffix, ",.1f")
    reg(len(h), "the # held-out")
    reg(solved(r, "result"), "# regression certificates")
    anchor("discussion", sum(x.extensions < x.edges for x in active), "only # of the")
    anchor("discussion", len(active), "of the # nonempty lists")
    anchor("discussion", len(p), "contain # further queries")
    require(len(p) == 14211 and sum(x.result == 1 for x in p) == 14210, "Public comparison")
    require(sum(batches["replay_each"]) == manifest["rechecked_each"] == 96501, "Archive replay")
    return checked


def program_numbers(docs, study):
    n = 0

    def group(section, entries):
        nonlocal n
        for v, sentence in entries:
            phrase = sentence.replace("#", format(v, ","))
            require(phrase in docs[section], "Check "+section+" "+phrase)
            n += 1

    last=study["drivers"]["O"]
    earlier=study["drivers"]["N"]
    group("main", [(last["sample"]["n"],"# C files in 464 repositories"),
                   (last["sample"]["active"],"7,713 C files in # repositories"),
                   (last["n"],"# changed driver comparisons"),
                   (last["dist"]["sites"],"# shift positions"),
                   (last["outcomes"]["asymmetry"][0][2],"exactly # inputs changing"),
                   (sum(last["controls"][m]["primary"] for m in ("guarded","full")),
                    "cover # of 38 intervention views")])
    group("real", [(last["sample"]["catalog"],"selected # owners"),
                   (last["sample"]["raw_compiled"],"compiled # units"),
                   (last["sample"]["driver_compiler"],"leaving # failures"),
                   (last["sample"]["candidates"],"Of # candidates"),
                   (last["sample"]["supported"],"# passed the early checks"),
                   (last["sample"]["formed"],"Only # pairs"),
                   (last["history"]["files"],"against # materialized"),
                   (last["dist"]["attained"],"realize # of 719"),
                   (sum(last["controls"][m]["done"] for m in ("guarded","full")),"coverage for # of 38 views"),
                   (sum(last["controls"][m]["force"] for m in ("guarded","full")),"increase is # tests"),
                   (sum(last["controls"][m]["three"] for m in ("guarded","full")),"compared with # for the three"),
                   (last["dist"]["choices"],"695 of # position"),
                   (last["strict"],"gives # forward"),
                   (last["strict_reverse"],"and # reverse."),
                   (last["standard"]["accepted"],"giving # of 15 overall"),
                   (last["outcomes"]["primary"],"on # O cases"),
                   (earlier["sample"]["n"],"Of # units in 259"),
                   (earlier["sample"]["raw_compiled"],"# compiled in the initial"),
                   (earlier["preserved"],"to # of 240"),
                   (earlier["edist"]["attained"],"witnessed # of 704"),
                   (earlier["edist"]["choices"],"616 of # choices")])
    group("expansion", [(study["L"]["census"]["n"],"supplied # selected"),
                        (study["L"]["census"]["compiled"],"compiled # and instrumented"),
                        (study["M"]["census"]["n"],"contributed # units")])
    data = [study[k] for k in "ABCD"]
    def total(key):
        return sum(v["subsets"][key]["n"] for v in data)
    d = study["D"]["subsets"]["lshr"]
    e, f, g, h = [study[key] for key in "EFGH"]
    t, tv = e["units"], e["alive"]
    a = e["literal"]["subsets"]["all"]
    b = f["traces"]["control"]
    q, r = g["score"], h["score"]
    group("main", [(d["values"]["precision"],"certifies # of 262"),
                   (d["n"],"260 of # value equalities")])
    group("programs", [
        (sum(r["projects"] for r in data),"Of # selected projects"),
        (sum(r["yielding"] for r in data),"# contributed cases"),
        (sum(r["candidates"] for r in data),"The # changed candidate pairs"),
        (total("all"), "yield # retained pairs"), (total("whole"), "# are complete and"),
        (total("slice"),"# are isolated"),(total("lshr"),"# pairs with an IR logical"),
        (total("whole_shift"),"# of them complete"),(total("source"),"Only # have that instruction"),
        (study["kernel"]["n"],"Across all # the printed"), (study["kernel"]["assignments"],"or # assignments")])
    group("whole", [
        (t["units"],"specified # source units"),(t["compiled"],"compiled for # units"),
        (t["definitions"],"# project definition"),(t["admitted_literal"],"admitted # with only"),
        (t["whole_changed"],"were # changed literal"),(e["selection"]["literal"]["keep"],"remaining # came"),
        (a["precision"]["value"],"certifies # of 557"),(a["precision"]["joint"],"and # jointly"),
        (e["literal"]["lean"]["ok"],"Of the # successes"),
        (e["runtime"]["branches"]["value"],"proved # specialized values"),
        (e["runtime"]["branches"]["guard"],"# flag obligations"),
        (f["traces"]["E"]["local"],"sum to #, compared"),(f["traces"]["E"]["total"],"compared with # across"),
        (tv["inputs"],"recompiled # pairs"),(tv["n"],"all # selected functions"),
        (tv["alive"]["proved"],"yielded # proofs"),(tv["uncleaned"]["multiple"],"were # multi-block"),
        (tv["uncleaned"]["stack480"],"and # after retries")])
    group("field", [
        (f["units"]["projects"],"the # new repositories"),(f["units"]["units"],"# designated C files"),
        (f["units"]["early"],"# compiled for both"),(f["units"]["definitions"],"Of # early definitions"),
        (f["selection"]["literal"]["keep"],"The # remaining pairs"),
        (f["selection"]["literal"]["templates"],"had # templates"),
        (f["literal"]["lean"]["initial"],"initially on # bodies"),
        (f["follow"]["inputs"],"all # assignments"),
        (f["alive"]["clean"]["inputs"],"on # module pairs"),
        (f["alive"]["clean"]["unmodified"],"and # after retries"),
        (f["alive"]["multi"],"All # functions with multiple"),
        (f["selection"]["sign"]["candidates"],"Of # candidates from"),
        (f["selection"]["sign"]["duplicate"],"# were duplicates"),
        (b["answers"]["equal"],"verified # equalities"),(b["answers"]["difference"],"and # value differences"),
        (b["verified"],"verified # of 96 control"),(b["native"],"# used native evaluation."),
        (b["equations"],"required # scalar congruences"),(b["standalone"],"covered # cases"),
        (b["both_routes"],"All # shared successes")])
    p = g["development"]
    group("paths", [
        (p["units"]["units"],"the # prescribed C files"), (p["units"]["candidate"],"Of # candidate definitions"),
        (p["n"],"# directed queries"), (p["dynamic"],"with # source dynamic"),
        (p["first"],"closed # pairs"),(g["units"]["projects"],"list of # new repositories"),
        (g["blind"]["units"]["candidate"],"# candidate definitions in"),
        (g["blind"]["units"]["compiled"],"# successfully built"),
        (g["selection"]["candidates"],"Of # candidates in VII"),
        (g["selection"]["duplicate"],"# repeated a key"),(q["verified"],"verified # minima"),
        (q["native"],"# used native evaluation and"),(q["deficient"],"and # had binary rank"),
        (q["rejected_k"],"the #-point set"), (q["repaired"], "optimum of #, with"),
        (q["rejected_size"],"from # for the rejected"), (q["repaired_size"],"span to #"),
        (q["exposed"],"exposed # of 48 failures"),(q["augmented"],"24 of # failures"),
        (g["symbols"]["G_sign"],"and # in VII"), (q["restricted"]["augmented"],"of # failures"),
        (h["units"]["units"],"Of # designated C files"),(h["units"]["ordinary"],"# compiled."),
        (h["main"]["units"]["candidate"],"The # candidate definitions"),
        (h["selection"]["candidates"],"The # signedness candidates"),
        (h["selection"]["prior"],"after # prior-key"), (h["selection"]["duplicate"],"# duplicates and"),
        (h["selection"]["cap"],"# beyond the overall"),(h["largest"][1],"led by # controls"),
        (r["native"],"# used native evaluation."),(h["word"]["added"],"on # controls, increasing"),
        (h["word"]["before"],"from # to 678"),(h["word"]["after"],"643 to #"),
        (h["control_symbols"],"leaves # controls"),(h["word"]["restricted"]["added"],"with # requiring")])
    c, m = study["replay"]["body"], study["replay"]["all"]
    group("paths", [
        (c["comparisons"], "all # comparisons in"), (c["bodies"], "The # sides have"),
        (c["keys"], "have # distinct module"), (c["proved"], "verified all # directed refinements"),
        (c["output"], "produced # value mismatches"), (c["guard"], "produced # domain mismatches"),
        (c["erase"], "On # sides this failed"), (c["spec"], "All # checks passed."),
        (m["n"], "For the # controls"), (m["extra"], "one in # cases"),
        (m["equations"], "produced # equations"), (m["maximum"], "range of 1 to #."),
        (m["full"], "succeeded on # cases."), (m["kernel"], "of the # scalar statements"),
        (m["generic"], "rules covered #"), (m["hint"], "hints covered #."),
        (m["tight"], "sharp on # cases"), (m["no_base"], "On # cases we lacked"),
        (m["base"], "Of the # remaining"), (m["loose"], "# had a loose bound"),
        (m["accepted"], "verified # complete minimum-set"), (m["covered_extra"], "including # that needed")])
    bounds = study["bounds"]
    t = bounds["all"]
    group("paths", [
        (t["verified"],"all # verified failures"),(t["can_miss"],"For # there exists"),
        (t["both"],"In # cases both extremes"),(t["k"],"Of the # chosen"),
        (t["hits"],"inputs, # exposed"),(t["lower"],"range from # to 812"),
        (t["upper"],"8 to #."),(t["terms"],"required # scalar equations"),
        (t["proof"],"across # cases."),(t["native"],"in # cases and a separate"),
        (bounds["repeat"]["before"],"from # to 34"),(bounds["repeat"]["after"],"from 31 to #"),
        (bounds["repeat"]["n"],"All # minimum sizes")])
    i, post = study["I"],study["after"]
    conf, ctrl, comp = i["census"],i["controls"],i["compiler"]
    v, u = i["sets"],i["sets"]["interval"]
    trans = Counter(i["translation"]["compiler"])
    trans.update(i["translation"]["control"])
    group("main", [(m["n"], "leaves # new equations"), (m["equations"], "in place of # on rebuilding")])
    group("evidence", [(total("all"), "include # selected directed"), (total("whole"), "only # of complete"),
                       (t["verified"],"of # known failures"),(t["seen"], "# of 99 known failures"),
                       (conf["projects"],"on # further application repositories")])
    group("confirmation", [
        (conf["projects"],"chose # further repositories"),(conf["files"],"Of # designated C files"),
        (conf["early_compiled"],"# compiled and"),(conf["early_failed"],"and # failed."),
        (conf["early_candidate"],"The # early candidates"),(conf["early_eligible"],"yielded # eligible"),
        (comp["units"]["passes_changed"],"passes yielded # changed"),
        (i["screen"]["files"],"against # earlier C"),(i["wide"]["files"],"scanned # source"),
        (conf["early_eligible"]+conf["optimized_eligible"],"Of # candidates"),
        (conf["duplicate"],"candidates, # repeated"),(ctrl["early"],"retained # early"),
        (ctrl["difference"],"identified # incorrect"),(ctrl["max_ops"],"and # operations stopped"),
        (ctrl["initial"],"the # completed results"),(ctrl["difference"],"give # value differences"),
        (ctrl["n"],"all # interventions"),(trans["verified"],"verified # directed comparisons"),
        (trans["output"],"gave # value"),(trans["guard"],"and # domain mismatches"),
        (trans["erase"],"on # sides."),(v["n"],"on all # cases with"),
        (v["base"],"from # to 123"),(v["word"],"from 111 to #"),(v["flag"],"it to #."),
        (u["terms"],"required # scalar"),(u["k"],"Across the # points"),(u["hits"],"had # hits"),
        (u["lower"],"from # to 68"),(u["upper"],"from 2 to #."),(ctrl["max_blocks"],"The #-block example"),
        (max(t["k"] for t in post["rows"]),"example takes # points"),
        (i["mask"]["rotation_nodes"],"with # allocated Python nodes")])
    group("casestudy", [
        (ctrl["n"], "collected # complete signedness controls"),
        (post["counts"]["n"],"on all # pairs."),(post["counts"]["max_bits"],"with # input bits"),
        (2**post["counts"]["split"],"we used # parts"),(ctrl["difference"],"of the # differing cases"),
        (post["field"]["k"],"One of the # selected points")])
    z = study["traces"]["all"]
    group("traceexp", [
        (z["n"],"Across these # cases"),(z["bad"],"fails in # and"),
        (z["enlarged"],"point in #."),(z["full"],"global method succeeded on # cases"),
        (z["cut"],"local method on #."),(z["both"],"both succeeded on #."),
        (z["extra"],"procedure added # cases"),(z["either"],"union covers # cases"),
        (z["final"],"checked all # cases"),(z["median_bytes"],"was # bytes"),
        (z["max_bytes"],"maximum was #."),(z["cut"]+z["hint"],"the # local certificates"),
        (z["folded"],"discharged # of"),(z["local"],"of # obligations"),
        (z["smaller"],"# used a strict subset")])
    require(z["full_only"]==6 and study["traces"]["I"]["full_only"]==5 and z["partitioned"]==11
            and z["split_cases"]==6,"standalone replay counts")
    # Anchor counts written as words and the widths in the explicit sequences.
    require(t["unavoidable"]==4 and comp["n"]==comp["solver"]==comp["lean"]==comp["alive"]==
            post["rotation"]["kernel"]==10 and comp["native"]==comp["scored"]==9
            and comp["first"]==8 and comp["multi"]==comp["direct"]==1
            and post["rotation"]["rotations"]==6 and ctrl["projects"]==7 and ctrl["multi"]==8
            and ctrl["initial"]==17 and ctrl["fixed"]==2 and post["additional"]["n"]==5
            and v["failures"]==v["visible"]==10 and u["unavoidable"]==1 and post["repeat"]["changed"]==2
            and post["counts"]["unpartitioned"]==18 and post["counts"]["ordinary"]==10
            and i["mask"]["before"]==8 and i["mask"]["after"]==9 and i["mask"]["cumulative"]==10
            and post["field"]["lo"]==0 and post["field"]["hits"]==1 and post["field"]["hi"]==7
            and post["counts"]["field_bad"]*17_000_000 < post["counts"]["field_live"],
            "confirmation counts")
    seq = [i["mask"]["family"][n] for n in (4,8,16,32,64)]
    require(seq==[[170,86],[775,249],[8169,731],[0,2216],[0,7028]] and
            [w for w,(a,b) in post["rotation"]["grid"].items() if not a]==[30,42,56],
            "guarded comparison sequence")
    # Prospective application / test-suite comparison and follow-up.
    study_new = study["JK"]
    j, kk = (study_new["census"][w] for w in "JK")
    ja, ka = (study_new["groups"][w+"_all"] for w in "JK")
    def both(what, key):
        return ja[what][key] + ka[what][key]
    controls = both("control","n")
    opt = both("optimizer","n")
    first = study_new["translation"]["first"]
    post_new = study_new["post"]
    board = post_new["oversize"]
    sensitive = study_new["sensitivity"]
    group("main", [(j["archives"],"in # further application repositories"),
                   (ka["optimizer"]["accepted"],"all # pairs in a separate GCC"),
                   (opt,"Alive2 verifies all #."),
                   (ja["verified"]["n"],"for # of 9 application"),
                   (ja["control"]["n"],"4 of # application"),
                   (ka["verified"]["n"],"and # of 26 compiler-test"),
                   (ka["control"]["n"],"24 of # compiler-test")])
    group("locked", [
        (j["archives"], "We chose # further repositories"), (j["units"], "Of # designated C files"),
        (j["compiled"], "files, # compiled"), (j["failed"], "and # failed."),
        (j["candidate"], "The # early candidates"), (j["source_signature"], "alone removed #."),
        (kk["units"], "selected # files"),(kk["compiled"],"files, # compiled"),
        (kk["failed"],"and # failed."),(kk["candidate"],"The # early candidates"),
        (kk["eligible"],"yielded # eligible definitions"),(kk["passes_changed"],"and # changed local"),
        (ka["optimizer"]["n"],"left # pairs"),(ka["optimizer"]["locations"],"pairs at # source locations"),
        (kk["copies"],"K, # files match"),(both("optimizer","initial"),"proved # on its first"),
        (both("optimizer","accepted"),"and # cumulatively"),(opt,"on all # pairs"),
        (both("optimizer","native"),"# using native evaluation"),
        (controls,"On these # comparisons"), (ka["control"]["changed"],"J and # in K"),
        (controls-both("control","changed"),"The other # preserve"), (ka["control"]["counted"],"all # K controls"),
        (both("control","whole"),"succeeded on # controls"),(both("control","local"),"local procedure on #,"),
        (both("verified","changed"),"Among the # verified differences"),
        (both("verified","avoidable"),"while # differences can be missed"),
        (controls+opt,"both sides of all # comparisons"),
        (first["directions"]-first["timeout"],"proved # of 212"),(first["directions"],"200 of # directions"),
        (first["timeout"],"All # timeouts"), (first["toggle"],"gave # value"),
        (first["guard"],"and # domain mismatches"),(first["erased"],"changed # domains."),
        (post_new["high"]["rows"],"agree at # pairs"),(board["k"],"optimum of #, increasing"),
        (board["word"],"increasing to # under either"), (board["high"],r"range $[0,#]$"),
        (board["python"],"used # Python"), (board["js"],"and # JavaScript"),
        (sensitive["plans"],"replayed # accepted plans"),(sensitive["negatives"],"rejected all # altered")])
    require([ja["optimizer"][k] for k in ("n","accepted","projects","direct","shapes")]==[4,1,2,0,2]
            and ka["optimizer"]["direct"]==8 and both("control","both")==27
            and both("verified","missed")==3 and both("verified","n")==28
            and both("supplemented","n")==35 and board["hits"]==12 and board["flag"]==35
            and post_new["cones"]==10 and post_new["products"]==5 and post_new["repair"]==7
            and study_new["translation"]["repeat"]["timeout"]==1,
            "prospective and supplemental counts")
    spectrum=study_new["spectrum"]
    group("casestudy", [
        (spectrum["classes"],"gives # distinct quotient labels"),
        (spectrum["labels"],"and # nonzero label"),(spectrum["k"],"For # distinct assignments"),
        (spectrum["nodes"],"has # counting nodes"),(spectrum["joins"],"and # complementary joins"),
        (spectrum["indexed"],"exercised # evenly spaced indices"),
        (spectrum["left"],"reaches # and 212"), (spectrum["right"],"44,602 and # distinct")])
    for key in ("hit","matched","active"):
        pct=f'{spectrum[key]*100:.3f}'
        require(pct+r"\%" in docs["casestudy"] and
                (key=="active" or pct+" percent" in docs["main"]), "probability "+key)
        n+=1
    for key in ("random","complete"):
        mantissa, exponent=f'{spectrum[key]:.4e}'.split("e")
        value=mantissa+r"\cdot10^{"+str(int(exponent))+"}"
        require(value in docs["casestudy"] and (key=="complete" or value in docs["main"]),key)
        n+=1
    for p in spectrum["conditional"]:
        require(f"{float(Fraction(p)):.9f}" in docs["casestudy"],"conditional law")
        n+=1
    require(f'{spectrum["mean"]:.3f}' in docs["casestudy"] and
            spectrum["m"]==post["counts"]["field_bad"] and spectrum["n"]==post["counts"]["field_live"]
            and spectrum["k"]==post["field"]["k"],"field law tied to original study")
    half=32
    num_two=half**2//4*(half-2)
    num_three=(half-2)**2//4*half
    group("locked", [(num_two,"with # two-hit"),(num_three,"and # three-hit"),
                     (num_two+num_three,"There are # minimum sets"),(comb(2*half,5),"among # five-subsets")])
    law=study_new["law"]
    total=sum(x["higher"] for x in law.values())
    rare={i[:8]:x for i,x in law.items() if x["rare"]}
    group("main",[(len(law),"For all # substitutions"),(total,"improve detection on #")])
    group("locked", [(len(law),"all} # differing returns"),
                     (sum(x["model"]=="exact" for x in law.values()),"remaining # probabilities"),
                     (sum(x["symbol"]!="MUL32HR" and x["unit"]!="lizard_compress" for x in law.values()),"For the # diagram cases")])
    require(len(rare)==4 and len(law)-total==8 and max(Fraction(r["random"]) for r in rare.values())
            < Fraction(22,10**9) and min(Fraction(r["low"]) for r in rare.values())>Fraction(74,100),
            "infrequent cases")
    ext=rare["bd7c2108"]
    require(int(ext["hits"])==0 and ext["detail"]["rank"]==8 and ext["detail"]["rest"]==21
            and Fraction(ext["detail"]["error"])==Fraction(5248,603979767)
            and all(Fraction(x["detail"]["error"])<Fraction(2,100000) for x in law.values()
                    if x["model"]=="contraction"),"large-group bounds")
    for result in [ext,*[t for t in law.values() if t["model"]=="product"]]:
        section="locked" if result==ext else "highlaw"
        for low,high in [[result["low"],result["high"]]]+([result["quota"]] if result["quota"] else []):
            for x in [int(Fraction(low)*10**6),-((-Fraction(high)*10**6).__floor__())]:
                require(f"{x/10**6:.6f}" in docs[section],"directed interval rounding")
                n+=1
    for row in rare.values():
        if row==ext:
            continue
        m1,m2=map(Fraction,row["quota"])
        require(m1==m2 and abs(Fraction(row["low"])-m1)<Fraction(1,500)
                and f"{float(m1):.6f}" in docs["locked"],"matched quotas")
        n+=1
    return n


def main():
    files = frozen()
    generate(check=True)
    study = programs.generate(verify=True)
    docs = sources()
    data = check_inputs()
    manifest = json.loads((HERE / "counts.json").read_bytes())
    n = counts(docs, *data, manifest)+program_numbers(docs, study)
    print(f"{files} frozen files, {n} numeric prose anchors and supporting checks passed.")


if __name__ == "__main__":
    main()
