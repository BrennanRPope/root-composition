"""Helpers for page 3.3.3.4.2: two entangled pairs shared by two places, in whole numbers and fractions.
Settings: one place has directions (1, 0) and (0, 1), the other (4/5, 3/5) and (4/5, -3/5). Then twice every chance is a number of tenths."""
from collections import Counter
from fractions import Fraction as F
from itertools import permutations, product

DOT = [[F(4, 5), F(4, 5)], [F(3, 5), F(-3, 5)]]           # DOT[a][b] at A's setting a, B's setting b
T = 10
BIT = (0, 1)
WIRES = [(0, 0), (0, 1), (1, 0), (1, 1)]                   # a wire: which setting a value 0 or 1 chooses


def differ(u, a, b): return u < T * (1 + DOT[a][b]) / 2    # the start's number u settles whether the two values differ


# ---- one entry for the pair ------------------------------------------------------------------------------------------------
def a_leads(s, a, b): c, u = s[:2]; return c, c ^ differ(u, a, b)
def b_leads(s, a, b): c, u = s[:2]; return c ^ differ(u, a, b), c
def alike(s, a, b): return (a_leads if s[2] else b_leads)(s, a, b)      # half the starts lead with A, half with B


def answers(r1, r2, s1, s2, a, b, f, g):
    """How many ways the square's values can fit together: pair 1 at (a, g[y]), pair 2 at (f[x], b)."""
    return sum(x == r1(s1, a, g[y])[0] and y == r2(s2, f[x], b)[1] for x in BIT for y in BIT)


# ---- the hidden order, one fixed start for every pair --------------------------------------------------------------------------
def run(start, order, setting):
    """Write the events in order. An event is (pair, end); start[pair] = (coin, number). `setting(event, record)` may use what was
    written before the event at its place. Returns the record {event: (value, setting)}."""
    rec = {}
    for e in order:
        p, end = e; c, u = start[p]; mine = setting(e, rec); far = rec.get((p, 1 - end))
        if far is None: v = c ^ end
        else: v = far[0] ^ differ(u, *((far[1], mine) if end else (mine, far[1])))
        rec[e] = (int(v), mine)
    return rec


def legal(events, before):
    """Every write order that respects `before`, a set of pairs of events."""
    return [o for o in permutations(events) if all(o.index(x) < o.index(y) for x, y in before)]


def starts(pairs): return product(product(BIT, range(T)), repeat=pairs)


def table(order, setting, pairs):
    n = Counter(); events = sorted(order)
    for s in starts(pairs): r = run(s, order, setting); n[tuple(r[e] for e in events)] += 1
    return n


def half_turn(key, pairs):
    """The half-turn rule's chance of a full record: pairs one by one."""
    p = F(1)
    for i in range(pairs):
        (x, a), (y, b) = key[2 * i], key[2 * i + 1]; p *= (1 - (1 if x == y else -1) * DOT[a][b]) / 4
    return p
