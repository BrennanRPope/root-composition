"""3.3.3.4.11: a near end read by whole-number mirrors, and what arrives there. Exact. A list holds (far answer, arrow)."""
from fractions import Fraction as F
from math import lcm
def dot(u, v): return sum(a * b for a, b in zip(u, v))
def act(M, v): return [dot(r, v) for r in M]
def times(M, N): return [[dot(r, c) for c in zip(*N)] for r in M]
def answered(h, R, s, v): return [h * a + s * b for a, b in zip(v, act(R, v))]
def once(h, R, L): return tuple(sum(dot(w, w) for _, v in L for w in [answered(h, R, s, v)]) for s in (1, -1))
def in_a_row(h, R, S, L): return {(s, r): sum(dot(w, w) for _, v in L for w in [answered(h, S, r, answered(h, R, s, v))]) for s in (1, -1) for r in (1, -1)}
def shares(counts): t = sum(counts.values()); return {k: F(n, t) for k, n in counts.items()}
def balance(h, R, L): return F(sum(y * s * dot(w, w) for y, v in L for s in (1, -1) for w in [answered(h, R, s, v)]), sum(once(h, R, L)))
def alike(h, R, S, L): return sum(s * r * n for (s, r), n in shares(in_a_row(h, R, S, L)).items())
def half(h, R, S, L, e): return balance(h, R, L) + e * balance(h, S, L)
def random_mirror(rng, d):
    """O·D·Oᵀ with O a product of two block mirrors and D a list of signs. Fractions."""
    O = [[F(i == j) for j in range(d)] for i in range(d)]
    for _ in range(2):
        w = [0] * d
        while not any(w): w = [rng.randint(-2, 2) for _ in range(d)]
        O = times(O, [[F(i == j) - F(2 * w[i] * w[j], dot(w, w)) for j in range(d)] for i in range(d)])
    D = [[F(i == j) * rng.choice((1, -1)) for j in range(d)] for i in range(d)]
    return times(times(O, D), [list(c) for c in zip(*O)])
def whole(*Ms):
    h = lcm(*(x.denominator for M in Ms for r in M for x in r)); return h, [[[int(x * h) for x in r] for r in M] for M in Ms]
def leaning(rng, h, R, S, e, d):
    """A few arrows, each with the far answer that helps the score, some pushed towards the best direction."""
    L = []
    for _ in range(rng.randint(1, 3)):
        v = [rng.randint(-3, 3) for _ in range(d)]; X = [p + e * q for p, q in zip(act(R, v), act(S, v))]
        if rng.random() < .5: v = [h * a + x for a, x in zip(v, X)]
        if any(v): X = [p + e * q for p, q in zip(act(R, v), act(S, v))]; L.append((1 if dot(v, X) >= 0 else -1, v))
    return L
def from_a_tie(k, B, t):
    """What a quantum far end leaves here when it asks B of the tie t (rows here, columns there): one arrow for each far leftover."""
    return [(y, list(col)) for y in (1, -1) for col in zip(*[answered(k, B, y, row) for row in t])]
