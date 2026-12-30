"""Wave E. Count coordinates for complete integer-returning functions."""
from dataclasses import replace

from .ir import Body, Skip, need, lit
from .runtime import wire, symbol, parameter
from .runtime_check import specialize
from .extract import fingerprint

EXTRA = ("track", "mode", "bound", "domain", "site")


def count_plan(a):
    """Select the count parameter by the dependencies of *all* variable shifts."""
    deps = {name: {i} for i, (name, _) in enumerate(a.params)}
    dependencies, sites = set(), []
    for i, (s, z) in enumerate(a.ops):
        if symbol(z):
            dependencies.update(deps[z.args[-1]])
            if z.op == "lshr":
                sites.append(i)
        deps[s] = set().union(*(deps.get(v, set()) for v in z.args))
    if not sites:
        need(not any(symbol(z) for _, z in a.ops), "other_runtime")
        return dict(parameter=-1, mode="literal", bound=1, counts=1, domain=1,
                    site=next((i for i, (_, z) in enumerate(a.ops) if z.op == "lshr"), -1))
    general = dict(parameter=-2, mode="general", bound=0, counts=0, domain=0, site=sites[0])
    if len(dependencies) != 1:
        return general
    j = dependencies.pop()
    limit = min(1 << a.params[j][1], a.ops[sites[0]][1].w)
    bits = 0
    for k in range(limit):
        try:
            specialize(a, j, k)
        except Skip as e:
            if str(e) != "overshift":
                raise
        else:
            bits |= 1 << k
    if not bits:
        return general
    mode = "derived"
    try:
        if j == parameter(a):
            mode = "direct"
    except Skip:
        pass
    return dict(parameter=j, mode=mode, bound=limit, counts=bits.bit_count(),
                domain=bits, site=sites[0])


def signed_variant(a, site):
    ops = list(a.ops)
    name, z = ops[site]
    need(z.op == "lshr" and site >= 0, "missing_site")
    ops[site] = name, replace(z, op="ashr")
    return Body(a.params, ops, a.ret)


def increment_variant(a, site, j, k):
    name, z = a.ops[site]
    src = specialize(a, j, k) if j >= 0 else a
    count = lit(src.ops[site][1].args[1], z.w)
    ops = list(a.ops)
    ops[site] = name, replace(z, args=(z.args[0], str((count+1) % z.w)))
    return Body(a.params, ops, a.ret)


def packaged(tag, a, b, plan):
    """Include flags, count position and typed operands in the pair key."""
    j = plan["parameter"]
    x, y = wire(a), wire(b)
    items = {z.op for body in (a, b) for _, z in body.ops}
    return dict(**tag, **plan, left=x, right=y, inputs=len(a.params),
                left_ops=len(a.ops), right_ops=len(b.ops),
                pair=fingerprint(j, x, y), id=fingerprint(tag, j, x, y),
                commute=int(a.canonical(True) == b.canonical(True)),
                mixed=int(bool(items & {"add", "mul", "sub"})),
                flags=sum(len(z.flags) for body in (a, b) for _, z in body.ops),
                source_dynamic=sum(z.op == "lshr" and symbol(z) for _, z in a.ops),
                target_dynamic=sum(z.op == "lshr" and symbol(z) for _, z in b.ops))
