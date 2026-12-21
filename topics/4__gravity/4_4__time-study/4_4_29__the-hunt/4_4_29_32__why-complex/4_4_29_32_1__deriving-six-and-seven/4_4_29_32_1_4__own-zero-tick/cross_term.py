"""Round 61 (with the axiom 8 proposal, on a branch): the cross term on a curved dial, run as fixed in the README
before computing. On the quarter-turn dial (k = i) the meeting of a = 1/3 and b = 2/3 is a + b + i a b; three
readings turn the cross term into an angle (walked, the excess of a spherical right triangle, the area of a curved
patch), each compared with the leptons' band."""
import math
from fractions import Fraction as Fr

L, U = 0.2222212, 0.2222380
a, b = Fr(1, 3), Fr(2, 3)
along, across = a + b, a * b
print("== The meeting on the quarter-turn dial ==")
print("  a o b = %s + i*%s: %s along, %s across (the cross term)" % (a + b, a * b, along, across))
rows = [("C1 walked: the across part, in radians", float(across)),
        ("C2 excess of a spherical right triangle, legs 1/3 and 2/3", 2 * math.atan(math.tan(1 / 6) * math.tan(1 / 3))),
        ("C3 curved patch, 1/3 wide, 2/3 high", (1 / 3) * math.sin(2 / 3)),
        ("C3 curved patch, 2/3 wide, 1/3 high", (2 / 3) * math.sin(1 / 3))]
print("\n== Readings as an angle, against the band %.7f to %.7f rad ==" % (L, U))
for name, ang in rows:
    print("  %-58s %.5f rad (%6.3f deg)  %s" % (name, ang, math.degrees(ang), "in band" if L <= ang <= U else "not in band"))
print("\n== The same dial ==")
print("  round 54: on the quarter-turn dial a walk of one arm in fine steps curls to one radian (the tick)")
print("  here: on that dial the two quark shares meet one along and two ninths across; walked, two ninths of a radian")
print("  so one dial does both jobs, but only through the walk reading; the curved-surface readings (C2, C3) miss")
print("  for small legs the excess is about a*b/2 = %.5f: half the cross term, the triangle being half the patch" % float(a * b / 2))
