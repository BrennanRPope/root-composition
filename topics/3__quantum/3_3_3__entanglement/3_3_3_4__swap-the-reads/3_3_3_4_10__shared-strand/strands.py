"""3.3.3.4.10: two-valued strands with whole-number arrows, and meetings that turn two strands together. Exact. A net is a list of (strand, strand, rule), earliest first."""
from itertools import product
PAIRS = list(product((0, 1), repeat=2))
def tie_rule(a, b, c, d): return [[a, -b, -c, -d], [b, a, -d, c], [c, d, a, -b], [d, -c, b, a]]
def times(M, N): return [[sum(x * y for x, y in zip(r, c)) for c in zip(*N)] for r in M]
def keeps_squares(M): G = times([list(c) for c in zip(*M)], M); return G[0][0] > 0 and all(G[i][j] == (G[0][0] if i == j else 0) for i in range(4) for j in range(4))
def start(n, factors):
    """factors: (strands, arrows for each way their values can stand)."""
    v = {}
    for x in product((0, 1), repeat=n):
        a = 1
        for strands, arrows in factors: a *= arrows[tuple(x[s] for s in strands)]
        v[x] = a
    return v
def meet(v, i, j, M):
    out = {}
    for x in v:
        r = M[2 * x[i] + x[j]]; a = 0
        for k, (p, q) in enumerate(PAIRS):
            if r[k]: y = list(x); y[i] = p; y[j] = q; a += r[k] * v[tuple(y)]
        out[x] = a
    return out
def run(v, net):
    for i, j, M in net: v = meet(v, i, j, M)
    return v
def past(net, e):
    P = {e}
    for i, j, *_ in reversed(net):
        if i in P or j in P: P |= {i, j}
    return P
def table(v, e, f, only=lambda x: True):
    T = [[0, 0], [0, 0]]
    for x, a in v.items():
        if only(x): T[x[e]][x[f]] += a * a
    return T
def is_product(T): return T[0][0] * T[1][1] == T[0][1] * T[1][0]
