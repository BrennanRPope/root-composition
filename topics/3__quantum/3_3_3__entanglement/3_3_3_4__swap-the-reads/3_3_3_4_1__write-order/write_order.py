"""Helpers for page 3.3.3.4.1: histories as lists of events (u, v), their two clocks, and a log that writes any number of
far-apart readings one after the other from a fixed start. One event happened before another when both u and v are smaller."""
from bisect import bisect_left, insort
from fractions import Fraction as F
from itertools import product
import numpy as np

PHI = (1 + 5 ** .5) / 2


# ---- histories ------------------------------------------------------------------------------------------------------------
def golden(U, V):
    """All golden-grid events a + b*phi after a beginning, with light coordinates up to U and V, as whole pairs (a, b)."""
    out = []
    for b in range(int(-V / 5 ** .5) - 2, int(U / 5 ** .5) + 3):
        lo, hi = max(-b * PHI, -b * (1 - PHI)), min(U - b * PHI, V - b * (1 - PHI))
        out += [(a, b) for a in range(int(np.floor(lo)) - 1, int(np.ceil(hi)) + 2) if lo < a <= hi]
    return np.array(out)


def light(ab): return ab[:, 0] + ab[:, 1] * PHI, ab[:, 0] + ab[:, 1] * (1 - PHI)


def boosted(ab):
    """The golden boost about the beginning: multiply by phi^2 = 1 + phi, in whole numbers."""
    a, b = ab[:, 0], ab[:, 1]; return np.stack([a + b, a + 2 * b], 1)


def golden_count(ab):
    """How many golden events after the beginning happened before (a, b), counted exactly row by row."""
    a, b = int(ab[0]), int(ab[1]); u, v = a + b * PHI, a + b * (1 - PHI); n = 0
    B = np.arange(int(-v / 5 ** .5) - 2, int(u / 5 ** .5) + 3)
    lo, hi = np.maximum(-B * PHI, -B * (1 - PHI)), np.minimum((b - B) * PHI, (b - B) * (1 - PHI)) + a
    e = 1e-7                                                # grid points on an edge are not strictly inside
    return int(np.maximum(np.ceil(hi - e) - np.floor(lo + e) - 1, 0).sum()) if u > 0 and v > 0 else 0


def scatter(n, clump, rng, size=1.):
    """n events at random after a beginning; `clump` puts that share of them in one small patch."""
    m = int(n * clump); p = rng.random((n, 2)) * size
    p[:m] = size * (np.array([.35, .30]) + .12 * rng.random((m, 2)))
    return p[:, 0], p[:, 1]


# ---- the two clocks ----------------------------------------------------------------------------------------------------------
def clocks(u, v):
    """Past count, and the longest chain back to the beginning, of every event."""
    order = np.lexsort((-v, u)); count, chain = np.zeros(len(u), int), np.zeros(len(u), int); seen, tails = [], []
    i = 0
    while i < len(order):                                   # events with equal u are not before one another
        j = i
        while j < len(order) and u[order[j]] == u[order[i]]: j += 1
        for k in order[i:j]: count[k], chain[k] = bisect_left(seen, v[k]), bisect_left(tails, v[k])
        for k in order[i:j]:
            insort(seen, v[k]); c = chain[k]
            if c == len(tails): tails.append(v[k])
            elif v[k] < tails[c]: tails[c] = v[k]
        i = j
    return count, chain


def pairs(u, v):
    """Which pairs i < j are far apart."""
    du, dv = u[:, None] - u[None], v[:, None] - v[None]
    return np.triu(~(((du < 0) & (dv < 0)) | ((du > 0) & (dv > 0))), 1)


# ---- a log that writes readings one at a time ----------------------------------------------------------------------------------
def table(state, settings, order):
    """The exact table of answers when the log writes the readings in `order`. `state` maps strings of cells to whole-number
    amplitudes; settings[i] = (c, s) are the fractions the i-th reading turns by. Each value is fixed by one hidden number of its
    own and by what is already written: up when that number is under the chance the written entries leave."""
    out = {}
    for vals in product((0, 1), repeat=len(order)):
        s, p, norm = dict(state), F(1), sum(F(a * a) for a in state.values())
        for i, x in zip(order, vals):
            c, d = settings[i]; w = (c, d) if x == 0 else (-d, c); t = {}
            for cells, a in s.items():
                key = cells[:i] + "." + cells[i + 1:]; t[key] = t.get(key, F(0)) + a * w[int(cells[i])]
            n = sum(a * a for a in t.values()); p *= n / norm; s, norm = t, n
            if not n: break
        out[tuple(x for _, x in sorted(zip(order, vals)))] = p
    return out
