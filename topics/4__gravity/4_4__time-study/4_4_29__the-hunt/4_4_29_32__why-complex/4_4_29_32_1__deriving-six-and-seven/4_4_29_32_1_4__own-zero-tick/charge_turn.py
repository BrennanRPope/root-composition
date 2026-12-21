"""Round 66 (on a branch): charge as the colour centre's turn. Run as fixed in the README before computing. Q1: on
the circle the centre's turns add for fillings with no slot in common. Q2: which states the circle cannot tell apart.
Q3: read on the helix, one smallest third-turn per filled slot, the turn adds outright and the full filling is one
whole turn."""
import itertools
from fractions import Fraction as Fr

fills = [frozenset(s for s in range(3) if b[s]) for b in itertools.product([0, 1], repeat=3)]


def circle(f):          # round 65: the centre turns a filling by its count of filled slots, mod 3 (in thirds)
    return (sum(f) - sum((s - 1) % 3 for s in f)) % 3


def helix(f):           # one smallest third-turn per filled slot, not wrapped
    return len(f)


q1 = all(circle(f | g) == (circle(f) + circle(g)) % 3 for f in fills for g in fills if not f & g)
print("== Q1: on the circle, the centre's turns add for disjoint fillings: %s ==" % ("passes" if q1 else "fails"))
print("\n== Q2: states the circle reads alike though their charges differ ==")
states = [(sorted(f), -Fr(len(f), 3), circle(f)) for f in fills] + \
         [("anti" + str(sorted(f)), Fr(len(f), 3), (-circle(f)) % 3) for f in fills if f]
by_turn = {}
for name, q, t in states:
    by_turn.setdefault(t, set()).add(q)
for t in sorted(by_turn):
    qs = sorted(by_turn[t])
    print("  circle turn %d thirds: charges %s" % (t, ", ".join(str(q) for q in qs)))
print("  the circle fixes charge only up to whole units: 0 with -1 (neutrino, electron), -1/3 with +2/3 (down, up)")
print("\n== Q3: on the helix ==")
orders_free = all(len(set(len(p) for p in itertools.permutations(f))) <= 1 for f in fills)
adds = all(helix(f | g) == helix(f) + helix(g) for f in fills for g in fills if not f & g)
wraps = all(helix(f) % 3 == circle(f) for f in fills)
full = helix(frozenset(range(3)))
print("  (a) order of filling does not matter: %s (each step is the same third, so this holds by construction)" % orders_free)
print("  (b) adds for disjoint fillings: %s" % adds)
print("  (c) wraps round the circle to the centre's turn: %s" % wraps)
print("  (d) the full filling is %d thirds = one whole turn: %s" % (full, full == 3))
for f in sorted(fills, key=lambda f: (len(f), sorted(f))):
    print("  filled %-9s helix %d thirds  charge %s" % (sorted(f), helix(f), -Fr(helix(f), 3)))
print("  with each step read as -2/3 instead of +1/3 the full filling would be two whole turns: the smallest-turn reading sets the unit")
