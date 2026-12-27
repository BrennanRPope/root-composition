/-
  Tests of Lean_9_2_5_4_19__NumberCurveRules: a number curve on a smaller interval, sums, scaling and shifts. How tests work here:
  docs/TESTS.md.
-/
import FusedAlgebraTest.SmallNumberCurves
import FusedAlgebra.Foundations.Lean_9_2_5_4_19__NumberCurveRules

open Moves Moves.Limits Moves.Limits.NumberCurves SmallBrackets SmallNumberCurves

/-- What a number curve holds at its first three steps: the height at t, and the gap. -/
private def heightAndGap {a b : Fraction} (c : NumberCurve a b) (t : Fraction) : List (Fraction × Fraction) :=
  [0, 1, 2].map fun k => (c.approx k t, c.gap k)

-- `settledLine` at 4: 12, then 14, then 15, with the gaps 4, 1 and 0 and the slope bound 4.
#guard heightAndGap settledLine 4 = [(12, 4), (14, 1), (15, 0)]

-- Between 3 and 5 only, nothing else changes. The area is taken from 3 to 5: 9 high and 2 wide at first, with an error bar of 8 and
-- twice the gap, 8.
#guard heightAndGap (settledLine.restrict 3 5 (by decide) (by decide)) 4 = [(12, 4), (14, 1), (15, 0)]
#guard (settledLine.restrict 3 5 (by decide) (by decide)).slope = 4
#guard (settledLine.restrict 3 5 (by decide) (by decide)).areaLo 0 = 2
-- From 3 to 4: 9 high and 1 wide, with an error bar of 2 and the gap, 4.
#guard (settledLine.restrict 3 4 (by decide) (by decide)).areaLo 0 = 3

-- Times −2 the heights turn over. The gaps and the slope bound don't: they grow to twice as much.
#guard heightAndGap (settledLine.scale (-2)) 4 = [(-24, 8), (-28, 2), (-30, 0)]
#guard (settledLine.scale (-2)).slope = 8
-- Half the line has half the slope bound.
#guard (settledLine.scale (1 / 2)).slope = 2
#guard heightAndGap (settledLine.scale 0) 4 = [(0, 0), (0, 0), (0, 0)]

-- One step further along: what was at step 1 comes first.
#guard heightAndGap settledLine.shift 4 = [(14, 1), (15, 0), (15, 0)]
#guard settledLine.shift.slope = 4

-- The line and −2 times the line add up to −1 times the line, with the gaps and slope bounds of both.
#guard heightAndGap (settledLine.add (settledLine.scale (-2))) 4 = [(-12, 12), (-14, 3), (-15, 0)]
#guard (settledLine.add (settledLine.scale (-2))).slope = 12
