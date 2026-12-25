"""3.3.3.4.6: steps on strands that share one table, written in every legal order. Whole numbers only."""
from itertools import product

def write(T, strands, p, f, n=2):
    """Apply the rule f to strand p's arrow, on each branch (each choice for the other strands) by itself."""
    out = {}
    for rest in product(range(n), repeat=strands - 1):
        at = [rest[:p] + (i,) + rest[p:] for i in range(n)]
        for x, v in zip(at, f([T[x] for x in at])): out[x] = v
    return out
def matrix(M): return lambda w: [sum(m * c for m, c in zip(row, w)) for row in M]
def finish(T, strands, steps, order):
    for e in order: T = write(T, strands, *steps[e])
    return T
def legal(n, before, done=()):
    if len(done) == n: yield done; return
    for e in range(n):
        if e not in done and not any((d, e) in before for d in range(n) if d not in done): yield from legal(n, before, done + (e,))
# the picture's log: four strands, seven steps, on three kinds of rule
HAD, FLIP, SHEAR = ((1, 1), (1, -1)), ((0, 1), (-1, 0)), ((1, 1), (0, 1))
KINDS = [("sum and\ndifference", HAD), ("turn", FLIP), ("slide", SHEAR)]
LOG = [(0, HAD), (1, SHEAR), (2, HAD), (3, FLIP), (1, HAD), (2, SHEAR), (0, SHEAR)]
BEFORE = {(0, 6), (1, 4), (2, 5), (0, 4), (3, 5)}
START = {x: 1 if len(set(x)) == 1 else 0 for x in product((0, 1), repeat=4)}     # all four strands alike: a tie among four
