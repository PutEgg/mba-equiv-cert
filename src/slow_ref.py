"""Completely independent naive slow reference implementation (shares ZERO construction code with src/automata.py).

Design intentionally avoids every optimization of src/automata.py:
  - No BitMachine class, no bitmask packing, no Myhill-Nerode minimization
  - No signed-representative carries, no K-bit splitting, no 2^s shift-register factoring
  - No stateless fast-path, no per-node stream-subset projection
  - Uses plain textbook unminimized per-layer dict transition graphs over full {0,1}^t
    and plain unsigned carry C_0 = K mod 2^w, C' = ((C + sum c_j b_j) // 2) mod 2^(w-i-1).
"""

from __future__ import annotations

from typing import Dict, List, Optional, Tuple

from src.eval_ref import eval_dag_scalar
from src.ir import ExprDAG, align_var_names


class _RefStateCap(Exception):
    pass


class _NaiveMealy:
    """Unminimized layered Mealy machine over full alphabet {0..2^t - 1}."""

    def __init__(self, w: int, t: int, layers: List[List[Tuple[List[int], List[int]]]]) -> None:
        # layers[i][q] = (out_bits[0..S-1], next_states[0..S-1])
        self.w = w
        self.t = t
        self.layers = layers


def _naive_const(val: int, w: int, t: int) -> _NaiveMealy:
    S = 1 << t
    layers = []
    for i in range(w):
        bit = (val >> i) & 1
        layers.append([([bit] * S, [0] * S)])
    return _NaiveMealy(w, t, layers)


def _naive_var(var_idx: int, w: int, t: int) -> _NaiveMealy:
    S = 1 << t
    outs = [(sig >> var_idx) & 1 for sig in range(S)]
    nxts = [0] * S
    layers = [[(outs, nxts)] for _ in range(w)]
    return _NaiveMealy(w, t, layers)


def _naive_not(m: _NaiveMealy) -> _NaiveMealy:
    layers = []
    for i in range(m.w):
        layer = [([1 - b for b in outs], list(nxts)) for outs, nxts in m.layers[i]]
        layers.append(layer)
    return _NaiveMealy(m.w, m.t, layers)


def _naive_bitwise(op: str, m1: _NaiveMealy, m2: _NaiveMealy, state_cap: int) -> _NaiveMealy:
    w, t = m1.w, m1.t
    S = 1 << t
    cur_pairs: List[Tuple[int, int]] = [(0, 0)]
    layers: List[List[Tuple[List[int], List[int]]]] = []
    for i in range(w):
        if len(cur_pairs) > state_cap:
            raise _RefStateCap()
        next_map: Dict[Tuple[int, int], int] = {}
        next_pairs: List[Tuple[int, int]] = []
        layer: List[Tuple[List[int], List[int]]] = []
        for q1, q2 in cur_pairs:
            o1, n1 = m1.layers[i][q1]
            o2, n2 = m2.layers[i][q2]
            outs = [0] * S
            nxts = [0] * S
            for sig in range(S):
                if op == "AND":
                    outs[sig] = o1[sig] & o2[sig]
                elif op == "OR":
                    outs[sig] = o1[sig] | o2[sig]
                elif op == "XOR":
                    outs[sig] = o1[sig] ^ o2[sig]
                else:
                    raise ValueError(op)
                if i < w - 1:
                    pair = (n1[sig], n2[sig])
                    nid = next_map.get(pair)
                    if nid is None:
                        nid = len(next_pairs)
                        if nid >= state_cap:
                            raise _RefStateCap()
                        next_map[pair] = nid
                        next_pairs.append(pair)
                    nxts[sig] = nid
            layer.append((outs, nxts))
        layers.append(layer)
        cur_pairs = next_pairs
    return _NaiveMealy(w, t, layers)


def _naive_weighted_to_bit(
    w: int, t: int, K: int, terms: List[Tuple[int, _NaiveMealy]], state_cap: int
) -> _NaiveMealy:
    """Plain textbook carry determinization: C_0 = K mod 2^w, total = C + sum c_j b_j mod 2^(w-i)."""
    S = 1 << t
    mod_w = 1 << w
    K0 = K % mod_w
    if not terms:
        return _naive_const(K0, w, t)

    cur_states: List[Tuple[Tuple[int, ...], int]] = [((0,) * len(terms), K0)]
    layers: List[List[Tuple[List[int], List[int]]]] = []

    for i in range(w):
        if len(cur_states) > state_cap:
            raise _RefStateCap()
        mod_i = 1 << (w - i)
        mod_next = 1 << (w - i - 1) if i < w - 1 else 1
        next_map: Dict[Tuple[Tuple[int, ...], int], int] = {}
        next_states: List[Tuple[Tuple[int, ...], int]] = []
        layer: List[Tuple[List[int], List[int]]] = []
        for q_tup, carry in cur_states:
            outs = [0] * S
            nxts = [0] * S
            for sig in range(S):
                tot = carry
                nq = []
                for j, (cj, mj) in enumerate(terms):
                    oj, nj = mj.layers[i][q_tup[j]]
                    tot += cj * oj[sig]
                    nq.append(nj[sig])
                tot_mod = tot % mod_i
                outs[sig] = tot_mod & 1
                if i < w - 1:
                    c_next = (tot_mod // 2) % mod_next
                    st = (tuple(nq), c_next)
                    nid = next_map.get(st)
                    if nid is None:
                        nid = len(next_states)
                        if nid >= state_cap:
                            raise _RefStateCap()
                        next_map[st] = nid
                        next_states.append(st)
                    nxts[sig] = nid
            layer.append((outs, nxts))
        layers.append(layer)
        cur_states = next_states

    return _NaiveMealy(w, t, layers)


def _naive_eval_dag(
    dag: ExprDAG, w: int, t: int, state_cap: int
) -> Tuple[int, List[Tuple[int, _NaiveMealy]]]:
    """Compile an in-class DAG directly to textbook (K, [(c_j, _NaiveMealy)]) without minimization."""
    mod_w = 1 << w
    res: Dict[int, Tuple[int, List[Tuple[int, _NaiveMealy]]]] = {}

    def add_w(a: Tuple[int, List[Tuple[int, _NaiveMealy]]], b: Tuple[int, List[Tuple[int, _NaiveMealy]]]):
        return ((a[0] + b[0]) % mod_w, a[1] + b[1])

    def scale_w(a: Tuple[int, List[Tuple[int, _NaiveMealy]]], factor: int):
        f = factor % mod_w
        if f == 0:
            return (0, [])
        return ((a[0] * f) % mod_w, [((c * f) % mod_w, m) for c, m in a[1] if (c * f) % mod_w != 0])

    for u in dag.reachable_nodes():
        nd = dag.nodes[u]
        op = nd.op
        if op == "VAR":
            res[u] = (0, [(1, _naive_var(nd.lhs, w, t))])
        elif op == "CONST":
            res[u] = (nd.val % mod_w, [])
        elif op == "NEG":
            res[u] = scale_w(res[nd.lhs], -1)
        elif op == "NOT":
            # ~x = -x - 1
            neg_l = scale_w(res[nd.lhs], -1)
            res[u] = ((neg_l[0] - 1) % mod_w, neg_l[1])
        elif op == "ADD":
            res[u] = add_w(res[nd.lhs], res[nd.rhs])
        elif op == "SUB":
            res[u] = add_w(res[nd.lhs], scale_w(res[nd.rhs], -1))
        elif op == "MUL":
            kl, tl = res[nd.lhs]
            kr, tr = res[nd.rhs]
            if not tl:
                res[u] = scale_w((kr, tr), kl)
            elif not tr:
                res[u] = scale_w((kl, tl), kr)
            else:
                raise ValueError("Non-constant MUL not in-class for slow_ref")
        elif op == "SHL":
            kr, tr = res[nd.rhs]
            if tr:
                raise ValueError("Non-constant SHL not in-class for slow_ref")
            sh = kr
            res[u] = (0, []) if sh >= w else scale_w(res[nd.lhs], 1 << sh)
        elif op in ("AND", "OR", "XOR"):
            kl, tl = res[nd.lhs]
            kr, tr = res[nd.rhs]
            ml = _naive_weighted_to_bit(w, t, kl, tl, state_cap)
            mr = _naive_weighted_to_bit(w, t, kr, tr, state_cap)
            res[u] = (0, [(1, _naive_bitwise(op, ml, mr, state_cap))])
        else:
            raise ValueError(f"Out-of-class op {op} in slow_ref")
    return res[dag.root]


def prove_equiv_slow_ref(
    d1: ExprDAG, d2: ExprDAG, w: int, state_cap: int = 4096
) -> Tuple[str, Optional[Dict[str, int]]]:
    """Independent textbook carry-automaton + potential-DP verifier for in-class expressions."""
    d1, d2, names = align_var_names(d1, d2)
    t = len(names)
    S = 1 << t
    mod_w = 1 << w

    try:
        k1, t1 = _naive_eval_dag(d1, w, t, state_cap)
        k2, t2 = _naive_eval_dag(d2, w, t, state_cap)
    except _RefStateCap:
        return "UNKNOWN", None

    K = (k1 - k2) % mod_w
    terms = [(c % mod_w, m) for c, m in t1 if c % mod_w != 0] + [
        ((-c) % mod_w, m) for c, m in t2 if (-c) % mod_w != 0
    ]

    if not terms:
        if K == 0:
            return "PROVED_EQUAL", None
        return "REFUTED", {nm: 0 for nm in names}

    # Forward reachable product states
    layers: List[List[Tuple[int, ...]]] = [[(0,) * len(terms)]]
    parents: List[List[Tuple[int, int]]] = [[(-1, -1)]]
    trans: List[List[List[int]]] = []
    for i in range(w - 1):
        next_map: Dict[Tuple[int, ...], int] = {}
        next_states: List[Tuple[int, ...]] = []
        next_parents: List[Tuple[int, int]] = []
        layer_t: List[List[int]] = []
        for q_idx, q_tup in enumerate(layers[i]):
            nt = [0] * S
            for sig in range(S):
                nq = tuple(terms[j][1].layers[i][q_tup[j]][1][sig] for j in range(len(terms)))
                nid = next_map.get(nq)
                if nid is None:
                    nid = len(next_states)
                    if nid >= state_cap:
                        return "UNKNOWN", None
                    next_map[nq] = nid
                    next_states.append(nq)
                    next_parents.append((q_idx, sig))
                nt[sig] = nid
            layer_t.append(nt)
        layers.append(next_states)
        parents.append(next_parents)
        trans.append(layer_t)

    # Backward textbook potential DP: U_w = {0: 0}
    U_next = [0]
    for i in range(w - 1, -1, -1):
        mod_i = 1 << (w - i)
        U_cur = [0] * len(layers[i])
        for q_idx, q_tup in enumerate(layers[i]):
            vals = []
            for sig in range(S):
                g_val = sum(c * m.layers[i][q_tup[j]][0][sig] for j, (c, m) in enumerate(terms))
                u_s = 0 if i == w - 1 else U_next[trans[i][q_idx][sig]]
                vals.append((g_val + 2 * u_s) % mod_i)
            v0 = vals[0]
            for sig in range(1, S):
                if vals[sig] != v0:
                    # Reconstruct witness
                    prefix = [0] * i
                    ci, cq = i, q_idx
                    while ci > 0:
                        pq, psig = parents[ci][cq]
                        prefix[ci - 1] = psig
                        cq, ci = pq, ci - 1
                    for chosen_sig in (0, sig):
                        env = [0] * t
                        for r, psig in enumerate(prefix):
                            for k in range(t):
                                if (psig >> k) & 1:
                                    env[k] |= 1 << r
                        for k in range(t):
                            if (chosen_sig >> k) & 1:
                                env[k] |= 1 << i
                        if eval_dag_scalar(d1, env, w) != eval_dag_scalar(d2, env, w):
                            return "REFUTED", {nm: env[k] for k, nm in enumerate(names)}
                    raise AssertionError("Slow ref conflict had no valid counterexample")
            U_cur[q_idx] = v0
        U_next = U_cur

    if (K + U_next[0]) % mod_w == 0:
        return "PROVED_EQUAL", None
    env0 = [0] * t
    assert eval_dag_scalar(d1, env0, w) != eval_dag_scalar(d2, env0, w)
    return "REFUTED", {nm: 0 for nm in names}
