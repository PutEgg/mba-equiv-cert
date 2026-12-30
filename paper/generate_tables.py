#!/usr/bin/env python3
"""Build the paper's tables from the public numerical observations (stdlib)."""
from argparse import ArgumentParser
from collections import Counter
import csv
import gzip
from hashlib import sha256
import json
from pathlib import Path
from statistics import median
from types import SimpleNamespace

HERE = Path(__file__).resolve().parent
DATA = HERE / "data"
TABLES = HERE / "tables"


def require(test, message):
    if not test:
        raise ValueError(message)


def load(name):
    with gzip.open(DATA / (name + ".csv.gz"), "rt", encoding="ascii", newline="") as f:
        return [SimpleNamespace(**{k: int(v) for k, v in row.items()}) for row in csv.DictReader(f)]


def check_inputs():
    files = set()
    for line in (DATA / "SHA256SUMS").read_text(encoding="ascii").splitlines():
        expected, name = line.split("  ")
        require(Path(name).name == name and name not in files, "Invalid data index")
        files.add(name)
        require(sha256((DATA / name).read_bytes()).hexdigest() == expected, "Digest mismatch " + name)
    require(files == {"holdout.csv.gz", "regression.csv.gz", "public.csv.gz", "controls.csv.gz",
                      "locations.csv", "batches.json", "cvc5.csv.gz", "singletons.json",
                      "reuse.csv.gz", "groups.csv.gz", "suffix.csv.gz", "program.csv.gz",
                      "synthesis.csv.gz", "search_replay.csv.gz", "local.csv.gz"}, "Incomplete data index")
    h, r, p = load("holdout"), load("regression"), load("public")
    meta = json.loads((DATA / "batches.json").read_bytes())
    require(len(h) == 2770 and len(r) == 93809 and len(p) == 14211, "Denominators")
    groups = {}
    for x, y, z, g, s in zip(h, load("controls"), load("cvc5"), load("groups"),
                             load("suffix"), strict=True):
        vars(x).update(vars(y), **vars(z), **vars(g), **vars(s))
        require((s.minimum_again, s.nonunits_again) == (x.minimum, x.nonunits),
                "Minimum or nonunit count differs across constructions")
        if x.stage == 1:
            require(x.minimum <= s.max_generators <= s.max_dim and s.max_dim >= x.terms+1
                    and s.extensions >= 64, "Suffix bound")
        else:
            require(s.extensions == s.max_dim == s.max_generators == -1, "Unexpected suffix data")
        require((x.support > 0 and x.column_id > 0) if x.terms > 0 else
                x.support == x.column_id == 0, "Reuse index")
        require(groups.setdefault(x.column_id, x.support) == x.support, "Ambiguous support")
        require(x.stage in (1, 2, 7, 8) and 0 < x.total_us <= 10_000_000 and x.bytes > 0,
                "Invalid holdout receipt")
        require(x.prove_us+x.check_us == x.total_us, "Timing rounding")
        require(x.bw in (0, 1, 2) and x.z3 in (0, 1, 2) and x.cvc5 in (0, 1, 2), "SMT outcome")
        require(x.bw300 in (-1, 0, 1, 2) and x.z3300 in (-1, 0, 1, 2), "Extension")
        require((x.bw != 1 or x.bw300 == -1) and (x.z3 != 1 or x.z3300 == -1), "Solved twice")
        x.union = x.bw == 1 or x.z3 == 1
        x.kill = x.bw == 2 or x.z3 == 2
        x.review = x.bw300 >= 0 or x.z3300 >= 0
        x.extra = x.bw300 == 1 or x.z3300 == 1
        require(0 <= x.syntactic <= x.atom <= 1, "Control outcomes on this set")
        require(0 <= x.off_refuted <= x.refuted == x.mutants, "Mutation check")
        if x.stage == 1:
            require(0 < x.minimum <= min(x.distinct, x.terms+1) and x.distinct <= x.edges,
                    "Dimension or edge bound")
            require(0 <= x.nonunits < x.minimum and 1 <= x.residues <= x.states, "Matrix or potential")
        else:
            require(x.minimum == x.nonunits == x.terms == x.distinct == x.edges == -1, "Ineligible row")
            require(x.states == x.residues == 0, "Not a direct carry certificate")
    for x, z in zip(h, load("local"), strict=True):
        require((x.minimum, x.extensions, x.max_dim, x.max_generators) ==
                (z.minimum, z.extensions, z.max_dim, z.max_generators),
                "Local replay mismatch")
        require(z.witness_bytes > 0 if x.stage == 1 else z.witness_bytes == -1,
                "Unexpected local replay")
        x.witness_bytes = z.witness_bytes
    for group in (h, p):
        require(all(0 <= x.n20 <= x.n30 <= 1 for x in group), "Native outcomes on this set")
        require(all(x.cap30 == 0 for x in group), "Unexpected 2^30 budget event")
    for x in r:
        require(0 <= x.suite <= 3 and -1 <= x.result <= 1 and -1 <= x.old <= 2, "Regression outcome")
        require((x.result == 1) == (x.bytes > 0), "Certificate length for non-proof")
        require(x.result != 1 or x.total_us <= 10_000_000, "Slow proof")
        require(x.old != 1 or x.result == 1, "Historical certificate lost")
        require((x.source > 0) == (x.suite == 1), "Source index")
    for old, new in zip((x for x in r if x.slice), load("program"), strict=True):
        require(all(getattr(new, method) in (0, 1, 2) for method in
                    ("current", "bw_new", "z3_new", "cvc5_new")), "Unexpected program outcome")
        require(0 <= new.n20 <= new.n30 <= 1 and not new.cap30, "Program native results")
        require((new.current == 1) == (old.result == 1), "Program proof coverage changed")
        require((new.z3_new == 1) == (old.z3 == 1), "Program Z3 proof coverage changed")
        require(old.suite == 1 and not old.public and old.slice in (1, 2), "Program origins")
        vars(old).update(vars(new))
    require(Counter((x.suite, x.result) for x in p) ==
            Counter((x.suite, x.result) for x in r if x.public == 1), "Public rerun")
    for s in (0, 1):
        idx = [x.position for x in p if x.suite == s]
        require(idx == list(range(len(idx))), "Public order")
    require(all(b["ext_py_accepted"] == b["ext_py_opt_accepted"] == b["ext_mjs_accepted"] == b["rows"]
                for b in meta["holdout"]), "External acceptance")
    require(sum(b["sum_uncompressed_cert_bytes"] for b in meta["holdout"]) == sum(x.bytes for x in h),
            "Holdout size")
    require(meta["replay_each"] == [len(h), sum(x.result == 1 for x in r)], "Replay count")
    outcomes = {"equal/PROVED_EQUAL/A6": 64, "one_error/REFUTED/A6": 64}
    require(json.loads((DATA / "singletons.json").read_bytes()) ==
            {k: {"checked": 64, "outcomes": outcomes} for k in ("on", "off")}, "One-point errors")
    return h, r, p, meta


def cell(x):
    if isinstance(x, int):
        return f"{x:,}"
    if isinstance(x, float):
        return f"{x:,.1f}" if x % 1 else f"{int(x):,}"
    return x


class Table:
    def __init__(self, align, header):
        self.lines = [r"\begin{tabular*}{\linewidth}{@{\extracolsep{\fill}}" + align + "@{}}",
                      r"\toprule", header + r" \\", r"\midrule"]

    def row(self, label, *values, separate=False):
        if separate:
            self.lines.append(r"\midrule")
        self.lines.append(" & ".join([label] + [cell(v) for v in values]) + r" \\")

    def tex(self):
        return "\n".join(self.lines + [r"\bottomrule", r"\end{tabular*}", ""])


def solved(rows, field):
    return sum(getattr(x, field) == 1 for x in rows)


def kinds(h):
    return [(label, [x for x in h if x.family == i])
            for i, label in enumerate(("LOKI", "Polynomial", "Recursive", "Substitution", "NeuReduce"))]


def holdout(h):
    t = Table("lrrrrrrrr", r"Family & Pairs & Targets & Ours & Bitwuzla & Z3 & Either & cvc5 & Native")
    a = Table("lrrrrrrr", r"Family & Formal & Atom & Carry & Multi & Trees & Native$^-$ & Joint miss")
    m = Table("lrrrrrrr", r"Family & Median ms & Max ms & Median B & Max B & Mutants & Off & Miss")
    for label, xs in kinds(h)+[("All", h)]:
        sep = xs is h
        t.row(label, len(xs), len({x.target for x in xs}), len(xs), solved(xs, "bw"), solved(xs, "z3"),
              sum(x.union for x in xs), solved(xs, "cvc5"), solved(xs, "n30"), separate=sep)
        a.row(label, solved(xs, "syntactic"), solved(xs, "atom"), sum(x.stage == 1 for x in xs),
              sum(x.residues >= 2 for x in xs), sum(x.stage in (7, 8) for x in xs),
              solved(xs, "n20"), sum(not x.union and not x.n30 for x in xs), separate=sep)
        m.row(label, f"{median(x.total_us for x in xs)/1000:.2f}", f"{max(x.total_us for x in xs)/1000:.2f}",
              median(x.bytes for x in xs), max(x.bytes for x in xs), sum(x.mutants for x in xs),
              sum(x.off_refuted for x in xs), sum(x.mutants-x.off_refuted for x in xs), separate=sep)
    return {"coverage": t, "controls": a, "cost": m}


def charsets(h):
    t = Table("lrrrrrrrr", r"Family & Pairs & $m$ & Edges & Rows & Ext. & $k$ & Max $k$ & Nonunit")
    active = [x for x in h if x.terms > 0]
    for label, xs in kinds(active)+[("All active", active)]:
        if xs:
            t.row(label, len(xs), median(x.terms for x in xs), median(x.edges for x in xs),
                  median(x.distinct for x in xs), median(x.extensions for x in xs),
                  median(x.minimum for x in xs), max(x.minimum for x in xs),
                  sum(x.nonunits > 0 for x in xs), separate=xs is active)
    return t


def reuse(h):
    inputs = load("reuse")
    indices = {i for i, x in enumerate(h[1000:1770]) if x.family == 2}
    require(len(indices) == 330 and Counter((x.row, x.rep) for x in inputs) ==
            Counter((i, r) for i in indices for r in range(3)), "Reuse coverage")
    require(all(x.distinct == 4096 for x in inputs), "Non-distinct coefficient columns")
    sizes = (1, 4, 16, 64, 256, 1024, 4096)
    grouped = {i: [x for x in inputs if x.row == i] for i in sorted(indices)}
    for x in inputs:
        for method in ("graph", "tests"):
            times = [getattr(x, f"{method}_{n}_ns") for n in sizes]
            require(getattr(x, method+"_setup_ns") > 0 and times[0] > 0 and
                    all(a < b for a, b in zip(times, times[1:])), "Invalid CPU timing")
    t = Table("rrrrr", r"Columns & Graph (ms) & Tests (ms) & Graph / tests & Tests faster")
    summary = {}
    for count in sizes:
        def totals(method):
            return [median(getattr(x, method+"_setup_ns") + getattr(x, f"{method}_{count}_ns")
                           for x in group) for group in grouped.values()]
        graph, tests = totals("graph"), totals("tests")
        ratio = median(a/b for a, b in zip(graph, tests, strict=True))
        wins = sum(b < a for a, b in zip(graph, tests, strict=True))
        g, s = median(graph)/1e6, median(tests)/1e6
        summary[count] = dict(graph_ms=g, tests_ms=s, ratio=ratio, wins=wins)
        t.row(cell(count), f"{g:,.2f}", f"{s:,.2f}", f"{ratio:.2f}", wins)
    return t, summary


def review(h):
    table = Table("lrrrrrrr", "Source & Miss & Kills & Affected & Clean miss & Retested & New & Kills at 300")
    for label, group in [("LOKI", [0]), ("Generator", [1, 2, 3]), ("NeuReduce", [4])]:
        xs = [x for x in h if x.family in group]
        ys = [x for x in xs if x.review and not x.union]
        table.row(label, sum(not x.union for x in xs), sum((x.bw == 2)+(x.z3 == 2) for x in xs),
                  sum(x.kill for x in xs), sum(not x.kill and not x.union for x in xs),
                  len(ys), sum(x.extra for x in ys), sum((x.bw300 == 2)+(x.z3300 == 2) for x in ys))
    return table


def regression(r, p):
    t = Table("lrrrrrrrr", "Set & Queries & Pairs & Old & From U & From N & Now & Refuted & Open")
    for label, xs in [(s, [x for x in r if x.suite == i])
                      for i, s in enumerate(("A", "B", "C-in", "C-out"))]+[("All", r)]:
        t.row(label, len(xs), len({x.pair for x in xs}), solved(xs, "old"),
              sum(x.old == 2 and x.result == 1 for x in xs), sum(x.old == 0 and x.result == 1 for x in xs),
              solved(xs, "result"), sum(x.result == -1 for x in xs), sum(x.result == 0 for x in xs),
              separate=xs is r)
    u = Table("lrrrrrr", r"Public subset & Queries & Old & Now & Native$^-$ & Native & Neither")
    for i, s in enumerate(("A", "B")):
        xs = [x for x in p if x.suite == i]
        u.row(s, len(xs), sum(x.public == 1 and x.suite == i and x.old == 1 for x in r), solved(xs, "result"),
              solved(xs, "n20"), solved(xs, "n30"), sum(x.result != 1 and not x.n30 for x in xs))
    v = Table("lrrrrrrrr", r"Origin & Sources & Queries & Pairs & Ours & Bitwuzla & Z3 & cvc5 & Native")
    program = [x for x in r if x.slice]
    for label, xs in [("Tigress C", [x for x in program if x.slice == 1]),
                      ("ObfuscatorX", [x for x in program if x.slice == 2]),
                      ("All", program), ("Symbolic only", [x for x in program if x.tool == 1])]:
        v.row(label, len({x.source for x in xs}), len(xs), len({x.pair for x in xs}),
              solved(xs, "current"), solved(xs, "bw_new"), solved(xs, "z3_new"),
              solved(xs, "cvc5_new"), solved(xs, "n30"), separate=xs is program)
    return {"regression": t, "public": u, "program": v}


def synthesis(h):
    rows = load("synthesis")
    accepted = [x for x in rows if x.minimum >= 0]
    index = {i for i, x in enumerate(h[1000:1770]) if x.family == 2}
    require(len(index) == 330 and [x.row for x in rows] == sorted(index), "Synthesis population")
    with (HERE.parent/"data/third_party/mba_obfuscator/e2_64.jsonl").open(encoding="ascii") as f:
        labels = [json.loads(line)["qid"].split(":") for line in f]
    for x in rows:
        prefix, family, variables, _ = labels[x.row]
        x.nominal = int(variables)
        require(prefix == "E2" and family == "rec" and 1 <= x.inputs <= x.nominal, "Source design")
        require(x.supports == 1+x.features+x.features*(x.features-1)//2 and
                1 <= x.tests <= x.features+1, "Support or test count")
        require(0 <= x.feasible <= x.corners <= x.supports, "Synthesis feasible counts")
        require(x.minimum in {-1, 0, 1, 2} and x.corner_min in {-1, 0, 1, 2} and
                (x.minimum >= 0) == (x.feasible > 0) == (x.result_nodes > 0) and
                (x.corner_min >= 0) == (x.corners > 0), "Synthesis classes")
        require(x.corner_first_wrong in (0, 1) and (not x.corner_first_wrong or x.corners),
                "Uniform first solution")
        require((x.minimum < 0 or 0 <= x.corner_min <= x.minimum) and
                (not x.corners or x.feasible or x.corner_first_wrong), "Corner relaxation")
        require(x.source_nodes > x.result_nodes, "Not smaller")
    require(Counter(x.nominal for x in rows) == {2: 110, 3: 110, 4: 110}, "Generator cells")
    t = Table("lrrrrrrrrrr",
              r"Vars & Rows & $m'$ & $k'$ & Supports & Uniform & Exact & 0 & 1 & 2 & None")
    for v, group in [(str(t), [x for x in rows if x.nominal == t]) for t in range(2, 5)]+[("All", rows)]:
        t.row(v, len(group), median(x.features for x in group), median(x.tests for x in group),
              sum(x.supports for x in group), sum(x.corners for x in group),
              sum(x.feasible for x in group), *(sum(x.minimum == k for x in group) for k in (0, 1, 2, -1)),
              separate=group is rows)
    summary = dict(n=len(rows), found=len(accepted), no_solution=len(rows)-len(accepted),
                   supports=sum(x.supports for x in rows), feasible=sum(x.feasible for x in rows),
                   uniform=sum(x.corners for x in rows), false_supports=sum(x.corners-x.feasible for x in rows),
                   affected=sum(x.corners > x.feasible for x in rows),
                   false_source=sum(x.corners > 0 and x.feasible == 0 for x in rows),
                   first_wrong=sum(x.corner_first_wrong for x in rows),
                   median_before=median(x.source_nodes for x in accepted),
                   median_after=median(x.result_nodes for x in accepted))
    replays = load("search_replay")
    targets = [(x.row, 1) for x in accepted] + [(x.row, -1) for x in rows
                                                for _ in range(x.corners-x.feasible)]
    require([(x.row, x.code) for x in replays] == targets, "Search replay alignment")
    seen = {}
    for x in replays:
        require(seen.setdefault(x.pair, x.code) == x.code, "Conflicting search verdicts")
    require(sorted(seen) == list(range(len(seen))), "Distinct pair index")
    summary.update(error_refuted=sum(x.code < 0 for x in replays),
                   distinct_negative=sum(v < 0 for v in seen.values()),
                   distinct_positive=sum(v > 0 for v in seen.values()),
                   uniform_found=sum(bool(x.corners) for x in rows))
    return t, summary


def compute():
    h, r, p, meta = check_inputs()
    cpu_table, cpu_stats = reuse(h)
    syn, synthesis_stats = synthesis(h)
    observed = {}
    for x in h:
        if x.support:
            observed.setdefault(x.support, set()).add(x.column_id)
    tables = {**holdout(h), "sets": charsets(h), "review": review(h), **regression(r, p),
              "reuse": cpu_table, "synthesis": syn}
    payload = {"tables/" + k + ".tex": t.tex() for k, t in tables.items()}
    xs = [x for x in r if x.slice]
    missed = [x for x in h if not x.n30]
    stats = {
        "holdout": dict(pairs=len(h), targets=len({x.target for x in h}), bitwuzla=solved(h, "bw"),
                        z3=solved(h, "z3"), both=sum(x.bw == x.z3 == 1 for x in h),
                        union=sum(x.union for x in h), cvc5=solved(h, "cvc5"),
                        cvc5_kills=sum(x.cvc5 == 2 for x in h),
                        triple_smt_union=sum(x.union or x.cvc5 == 1 for x in h),
                        native_low=solved(h, "n20"), native_high=solved(h, "n30"),
                        native_missed=len(missed), recovered_10=sum(x.union for x in missed),
                        recovered_300_after_10_miss=sum(x.extra and not x.union for x in missed),
                        combined_miss=sum(not x.union and x.cvc5 != 1 for x in missed),
                        carry_credit_low=sum(x.carry20 for x in h), carry_credit_high=sum(x.carry30 for x in h),
                        native_low_budget_event=sum(x.cap20 for x in h),
                        review_pairs=sum(x.review for x in h),
                        review_calls=sum((x.bw300 >= 0)+(x.z3300 >= 0) for x in h),
                        multi_missed_by_smt=sum(not x.union and x.residues >= 2 for x in h),
                        control_both_fail=sum(not x.atom and not x.syntactic for x in h),
                        extra_atom=sum(x.atom and not x.syntactic for x in h),
                        constant=sum(x.terms == 0 for x in h), active=sum(x.terms > 0 for x in h),
                        active_edges=sum(x.edges for x in h if x.terms > 0),
                        local_accepted=sum(x.witness_bytes > 0 for x in h),
                        local_median=median(x.witness_bytes for x in h if x.terms > 0),
                        local_max=max(x.witness_bytes for x in h if x.terms > 0),
                        active_points=sum(x.minimum for x in h if x.terms > 0),
                        extensions=sum(x.extensions for x in h if x.terms > 0),
                        fewer_extensions=sum(x.extensions < x.edges for x in h if x.terms > 0),
                        max_dimension=max(x.max_dim for x in h),
                        max_generators=max(x.max_generators for x in h),
                        multi=sum(x.residues >= 2 for x in h), max_states=max(x.states for x in h),
                        max_residues=max(x.residues for x in h), stage=dict(Counter(x.stage for x in h)),
                        bytes=sum(x.bytes for x in h), median_total_us=median(x.total_us for x in h),
                        max_total_us=max(x.total_us for x in h), mutants=sum(x.mutants for x in h),
                        off_refuted=sum(x.off_refuted for x in h)),
        "regression": dict(left=len({x.left for x in r}), pairs=len({x.pair for x in r}),
                          unchanged=sum(not x.changed for x in r), checked=solved(r, "result"),
                          gated=sum(x.stage == 15 for x in r), killed=sum(x.stage == 16 for x in r),
                          gained_by_stage=dict(Counter(x.stage for x in r if x.old != 1 and x.result == 1)),
                          sources_with_output=len({x.source for x in r if x.source}),
                          source_old=len({x.source for x in r if x.size and x.old == 1}),
                          source_new=len({x.source for x in r if x.size and x.result == 1}),
                          real_candidates=len(xs), real_sources=len({x.source for x in xs}),
                          real_checked=solved(xs, "result"), real_z3=solved(xs, "z3"),
                          real_both=sum(x.z3 == x.result == 1 for x in xs),
                          volume=sum(x.bytes for x in r), maximum=max(x.bytes for x in r)),
        "program_replay": {
            method: dict(proofs=solved(xs, method), terminations=sum(getattr(x, method) == 2 for x in xs))
            for method in ("current", "bw_new", "z3_new", "cvc5_new", "n20", "n30")},
        "rechecked_each": sum(meta["replay_each"]),
        "observed": dict(supports=len(observed), columns=sum(map(len, observed.values())),
                         multiple=sum(len(cs) > 1 for cs in observed.values()),
                         max_columns=max(map(len, observed.values())),
                         recursive=len({x.support for x in h if x.family == 2})),
        "synthesis": synthesis_stats,
        "reuse": cpu_stats
    }
    payload["counts.json"] = json.dumps(stats, sort_keys=True, indent=2) + "\n"
    return payload


def generate(check=False):
    for name, content in compute().items():
        path = HERE / name
        if check:
            require(path.read_bytes() == content.encode(), f"Generated output differs: {name}")
        else:
            path.parent.mkdir(exist_ok=True)
            path.write_bytes(content.encode())


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    generate(parser.parse_args().check)
