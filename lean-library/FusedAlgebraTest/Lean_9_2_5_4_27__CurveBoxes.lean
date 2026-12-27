/-
  Tests of Lean_9_2_5_4_27__CurveBoxes: how far apart a curve's boxes can be, and the flat curve. How tests work here: docs/TESTS.md.
-/
import FusedAlgebraTest.SmallNumberCurves
import FusedAlgebra.Foundations.Lean_9_2_5_4_27__CurveBoxes

open Moves Moves.Limits Moves.Limits.CurveBoxes SmallNumberCurves

-- Slope 4 times boxes 3, 3/2 and 3/4 wide, with gaps 4, 1 and 0, across a length of 3.
#guard [0, 1, 2].map (nudge settledLine) = [48, 21, 9]

#guard ((oneCurve (2 : Fraction) 5).approx 1 3, (oneCurve (2 : Fraction) 5).slope, (oneCurve (2 : Fraction) 5).gap 1) = (1, 0, 0)
