"""Round 49: deriving the ninth. A tick's turn, shared among the parts of round 44's nine-part numbers: the clock and
shift translations Z^a X^b move any of the nine points (a, b) of the 3 x 3 torus to any other in exactly one way, so a
share they keep is the same at every point, a ninth of the whole. This script checks that, compares the other ways
of sharing the theory offers (fixed before computing), and names what stays assumed."""
import itertools, math
from fractions import Fraction as Fr

L, U = Fr(555553, 2500000), Fr(111119, 500000)   # the leptons' band in radians (round 48)

pts = list(itertools.product(range(3), repeat=2))
reg = all(sum(((p[0] + t[0]) % 3, (p[1] + t[1]) % 3) == q for t in pts) == 1 for p in pts for q in pts)
print("translations Z^a X^b act on the nine points regularly (one translation from any point to any other):", reg)
sl23 = [m for m in itertools.product(range(3), repeat=4) if (m[0] * m[3] - m[1] * m[2]) % 3 == 1]
nonzero = [p for p in pts if p != (0, 0)]
orbit = {((m[0] * 1 + m[1] * 0) % 3, (m[2] * 1 + m[3] * 0) % 3) for m in sl23}
print("SL(2,3) moves the direction (1, 0) to", len(orbit), "of the 8 nonzero directions (so it shares among 8)")

print("\n== Sharing one radian per tick, a hop taking two shares (fixed before computing) ==")
ways = [("9 points of the 3x3 torus (translations)", 9), ("8 nonzero directions (SL(2,3))", 8),
        ("27 elements of the clock-shift group", 27), ("3 generations", 3), ("6 hexagon units", 6),
        ("12 Hesse lines", 12), ("24 tetrahedral turns", 24)]
for name, n in ways:
    ph = Fr(2, n)
    print("  %-44s share 1/%-2d hop 2/%-2d = %8.4f deg  in band: %s" % (name, n, n, math.degrees(float(ph)), L <= ph <= U))
print("\n== Sharing a whole turn instead of a radian ==")
print("  a whole turn over 9 points, hop 2 shares: %.2f deg (whole-turn fractions miss, as in rounds 28 to 42)" % (720 / 9))

print("\n== What is derived and what is assumed ==")
for line in ("derived: the share is equal at all nine points (the translations act regularly; Lean)",
             "derived: a hop between generations is a meeting in both orders, two shares (round 37; Lean)",
             "assumed: a tick turns the whole nine-point cell by one radian, the exponential's own unit (the radian clock)",
             "assumed: each order of the meeting takes one point's share"):
    print("  -", line)
