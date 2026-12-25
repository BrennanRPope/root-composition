"""3.3.3.4.8: a reading here, recorded at two far places E and C. Whole numbers only. A table is {(s, e, c): arrow}; a place holds (s, None) or a cell (s, k)."""
from math import prod
def places(x): return [(s, None) for s in range(len(x))] + [(s, k) for s, a in enumerate(x) for k in range(a * a)]
def whole(x): return {(s, (s, None), (s, None)): a for s, a in enumerate(x)}
def split(x): return {(s, (s, k), (s, k)): 1 for s, a in enumerate(x) for k in range(a * a)}
def split_turn(x):
    """L·1 − Σ k v vᵀ on E and C together, v = whole − split, k·x² = L."""
    P = places(x); L = prod(a * a for a in x); V = [{(e, c): a for (s, e, c), a in whole(x).items() if s == r} | {(e, c): -1 for (s, e, c) in split(x) if s == r} for r in range(len(x))]
    F = {(p, p): L for p in ((e, c) for e in P for c in P)}
    for a, v in zip(x, V):
        for p, m in v.items():
            for q, n in v.items(): F[p, q] = F.get((p, q), 0) - L // (a * a) * m * n
    return L, {pq: a for pq, a in F.items() if a}
def is_turn(F, q):
    rows = {}
    for (p, r), a in F.items(): rows.setdefault(p, {})[r] = a
    return all(sum(a * rows[p2].get(r, 0) for r, a in rows[p1].items()) == (q if p1 == p2 else 0) for p1 in rows for p2 in rows)
def turn_far(T, F):
    out = {}
    for (s, e, c), a in T.items():
        for (p, r), m in F.items():
            if r == (e, c): out[(s, *p)] = out.get((s, *p), 0) + m * a
    return {k: a for k, a in out.items() if a}
def trade(p, i, j): return j if p == i else i if p == j else p
def at_E(T, i, j): return {(s, trade(e, i, j), c): a for (s, e, c), a in T.items()}
def at_here_and_C(T, i, j): return {(*trade((s, c), (i[0], i), (j[0], j)), e): a for (s, e, c), a in T.items()}
def undo(T, i, j): return {(s, e, c): a for (s, c, e), a in at_here_and_C(T, i, j).items()}
def share(T, weight, runs):
    """The runs dealt out over the live entries, by a weight."""
    t = sum(weight(a) for a in T.values()); assert all(weight(a) * runs % t == 0 for a in T.values()); return {k: weight(a) * runs // t for k, a in T.items()}
def end(counts, *which):
    out = {}
    for k, n in counts.items(): j = tuple(k[i] for i in which); out[j] = out.get(j, 0) + n
    return {k: n for k, n in out.items() if n}
