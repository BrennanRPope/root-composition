"""Helpers for page 4.4.33: strands on the golden grid, in whole numbers. An event a + b*phi is the pair (a, b)."""
PHI = (1 + 5 ** 0.5) / 2
PSI = 1 - PHI


def mul(p, q):
    (a, b), (c, d) = p, q
    return a * c + b * d, a * d + b * c + b * d


def unit(n):
    """phi^(2n): the step that the n-th golden boost makes out of one tick at rest."""
    r, s = (1, 0), ((1, 1) if n >= 0 else (2, -1))
    for _ in range(abs(n)):
        r = mul(r, s)
    return r


def add(p, q, s=1):
    return p[0] + s * q[0], p[1] + s * q[1]


def light(p):
    """Light coordinates (u, v)."""
    return p[0] + p[1] * PHI, p[0] + p[1] * PSI


def split(p, left, right):
    """p = i*left + j*right, as (i*D, j*D, D) in whole numbers, D > 0 the events per copy."""
    (a, b), (c, d), (e, f) = p, left, right
    D = c * f - d * e
    s = 1 if D > 0 else -1
    return s * (a * f - b * e), s * (c * b - d * a), s * D


def on_circuit(p, k):
    """Is p a whole combination of the steps phi^(-2k) and phi^(2k)?"""
    i, j, D = split(p, unit(-k), unit(k))
    return i % D == 0 and j % D == 0


# The nested history: every event rides the plain circuit (k = 1) except a thin set that rides k = 3, and out of that a far
# thinner one that rides k = 9, and so on by threes. The shifts keep the three sets apart.
LEVELS = ((9, (0, 1)), (3, (0, 1)), (1, None))


def level(p):
    for k, shift in LEVELS:
        if shift is None or on_circuit(add(p, shift, -1), k):
            return k


def next_event(p, k, side, way=1):
    """The event that p's strand on the given side (-1 left, +1 right) leads to; way = -1 goes back. A strand of the
    plain circuit runs straight through events that ride a faster one."""
    step = unit(side * k)
    q = add(p, step, way)
    while level(q) != k:
        q = add(q, step, way)
    return q


def sector(p):
    """For an event in the future of the beginning: the n, i, j >= 0 with p = i*phi^(2n) + j*phi^(2n+2)."""
    for n in range(-40, 41):
        i, j, D = split(p, unit(n), unit(n + 1))
        if i > 0 and j >= 0:
            return n, i, j


def age_count(p):
    """How many events after the beginning lie in p's past, by light order: a whole number read from order alone."""
    U, V = light(p)
    n = 0
    for b in range(int(-V / 5 ** 0.5) - 1, int(U / 5 ** 0.5) + 2):
        lo, hi = max(-b * PHI, -b * (1 - PHI)), min(U - b * PHI, V - b * (1 - PHI))
        n += sum(1 for a in range(int(lo) - 2, int(hi) + 3) if lo + 1e-9 < a < hi - 1e-9)
    return n
