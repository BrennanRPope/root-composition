"""Round 62 (with the axiom 8 proposal, on a branch): two gears, a quarter-turn and a third-turn, run as fixed in the
README before computing. Q1 the twelve places; Q2 sorting today's numbers into one factor from each gear; Q3 whether
the cell sets anything new; Q4 whether the leptons' phase sits on the twelve-click clock."""
import math
from fractions import Fraction as Fr

print("== Q1: the clicks ==")
pairs = {(n % 4, n % 3) for n in range(12)}
print("  twelve clicks reach %d distinct (quarter, third) pairs of 12; one twelfth = %s turn = 30 deg" % (len(pairs), Fr(1, 4) - Fr(1, 3)))

print("\n== Q2: today's numbers, sorted by gear ==")
rows = [("Koide's two thirds", "2/3 = 1/(3 cos^2 45 deg)", "the 45 deg: an eighth turn, half the quarter gear's click", "the 3: three generations"),
        ("the leptons' phase, two ninths of a radian", "(2/9) x 1 rad", "the radian: the walk on the quarter-turn dial", "the 2/9: 1/3 x 2/3, or two ninths of the 3 x 3 grid"),
        ("the charges", "0, -1/3, -2/3, -1", "none", "thirds of the three colour slots"),
        ("the generations' spacing", "120 deg", "none", "the third gear's click")]
for name, form, q, t in rows:
    print("  %-42s %-24s quarter gear: %-52s third gear: %s" % (name, form, q, t))
print("  every number is one piece from each gear or from the third gear alone: the split is clean")

print("\n== Q3: does the cell set something new? ==")
print("  generations' spacing: 120 deg is the third gear's own click, already set (the ring of three): nothing new")
print("  the tick's dial: the quarter gear is the quarter-turn dial by construction, so it does not choose it: nothing new")

print("\n== Q4: the phase on the twelve-click clock ==")
ph = math.degrees(2 / 9)
print("  two ninths of a radian = %.4f deg = %.4f clicks of 30 deg: not a whole or simple number of clicks" % (ph, ph / 30))
print("  (the radian is not a rational part of a turn, so no rational click count can hold it)")
