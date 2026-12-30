"""Search for a proof. Positive answers require independent, caller-bound replay."""
from . import cover, diagram, factor
from .terms import inputs, parse, probes, evaluate, shared, Limit


def search(left, right, width, *, only=None, no_probes=False):
    pair = parse(left, width), parse(right, width)
    if len(inputs(pair)) > 64:
        raise ValueError("too many inputs")

    def different(point):
        return evaluate(pair[0], point, width) != evaluate(pair[1], point, width)

    def refute(point):
        if not different(point):
            raise ValueError("bad counterexample")
        return {"status": "REFUTED", "assignment": {k: str(v) for k, v in point.items()}}

    if not no_probes:
        for point in probes(pair, width):
            if different(point):
                return refute(point)
    common = shared(pair)
    errors = []
    shifted = "<<" in left or "<<" in right
    for rule, cut in (("cover", False), ("scaled", False), ("cover", True),
                      ("maximal", False), ("repeated", False), ("products", False),
                      ("diagram", True), ("diagram", False)):
        is_cover = rule in ("cover", "scaled")
        if (cut and not common) or (rule == "scaled" and not shifted):
            continue
        if only is not None and (only == "cover") != is_cover:
            continue
        if only == "plain" and (rule != "diagram" or cut):
            continue
        try:
            if is_cover:
                trees = factor.scale(pair, width) if rule == "scaled" else pair
                proof = cover.prove(trees, width, cut)
                if proof:
                    proof["rule"] = rule
            elif rule == "diagram":
                proof = diagram.prove(pair, width, cut)
            else:
                groups, subst = factor.propose(pair, width, rule)
                if not groups:
                    continue
                proof = diagram.prove(factor.replace(pair, subst), width)
                if not proof or "point" in proof:
                    continue
                proof.update(rule="factor", groups=groups)
            if proof is None:
                continue
            if "point" in proof:
                return refute(proof["point"])
            return {"status": "CANDIDATE", "certificate": {
                "format": "word-shift-1", "left": left, "right": right,
                "width": width, **proof}}
        except (Limit, RecursionError) as e:
            errors.append(str(e))
    return {"status": "UNKNOWN", "limits": sorted(set(errors))}


def prove(left, right, width, **kwargs):
    from tools.verify_shift import verify, counterexample
    data = search(left, right, width, **kwargs)
    if data["status"] == "CANDIDATE":
        if not verify(left, right, width, data["certificate"]):
            raise ValueError("inline checker rejected a proof candidate")
        data["status"] = "PROVED"
    if data["status"] == "REFUTED" and not counterexample(left, right, width, data["assignment"]):
        raise ValueError("inline checker rejected a counterexample")
    return data
