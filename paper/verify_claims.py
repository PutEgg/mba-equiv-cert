#!/usr/bin/env python3
"""Fail on changed inputs, stale generated tables or selected stale prose.

This is a consistency check on numerical observations and on named claims,
not a natural-language proof checker or an endorsement of withheld inputs.
"""
from collections import Counter
import csv
from hashlib import sha256
import json
from pathlib import Path
import re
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
    require(fragments == ["potential", "systems", "evaluation", "regression", "discussion"],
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
    ab(len(h), "On # held-out")
    ab(solved(h, "n30"), "step budget proves #")
    ab(sum(x.union for x in h), "Z3 proves #")
    ab(len(active), "Among # nonempty")
    require(median(x.minimum for x in active) == 4 and max(x.minimum for x in active) == 17 and
            "four inputs and the largest has seventeen" in docs["main"], "Minimum in abstract")
    syn = manifest["synthesis"]
    ab(syn["found"], "fixed source dictionary for # sources")
    ab(syn["no_solution"], "for the remaining #")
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


def main():
    files = frozen()
    generate(check=True)
    docs = sources()
    data = check_inputs()
    manifest = json.loads((HERE / "counts.json").read_bytes())
    n = counts(docs, *data, manifest)
    print(f"{files} frozen files, {n} numeric prose anchors and supporting checks passed.")


if __name__ == "__main__":
    main()
