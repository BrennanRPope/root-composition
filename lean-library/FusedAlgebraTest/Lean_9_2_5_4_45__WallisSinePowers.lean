/-
  Tests of Lean_9_2_5_4_45__WallisSinePowers: sine and cosine from the slope s of half the angle, and areas under powers of sine.
  How tests work here: docs/TESTS.md.
-/
import FusedAlgebra.Foundations.Lean_9_2_5_4_45__WallisSinePowers

open Moves Moves.Limits Moves.Limits.WallisSinePowers

-- The slope 1/2 gives the triangle 3, 4, 5, and the slope 1/3 does too, with 3 and 4 the other way round.
#guard [1 / 2, 1 / 3].map (halfAngleRate (α := Fraction)) = [8 / 5, 9 / 5]
#guard [1 / 2, 1 / 3].map (halfAngleSine (α := Fraction)) = [4 / 5, 3 / 5]
#guard [1 / 2, 1 / 3].map (halfAngleCosine (α := Fraction)) = [3 / 5, 4 / 5]

-- 9/5 times 1, 3/5 and 9/25.
#guard [0, 1, 2].map (fun m => sinePowerCurve m (1 / 3 : Fraction)) = [9 / 5, 27 / 25, 81 / 125]
#guard [0, 1, 2, 3].map (sinePowSlope (α := Fraction)) = [0, 2, 4, 6]
#guard [0, 1, 2, 3].map (curveSlope (α := Fraction)) = [4, 8, 12, 16]

-- One box: the height at 0, which is 2 for the power 0 and then 0, with half of the slope bound to each side.
#guard [0, 1, 2].map (fun m => ((sinePowerArea (α := Fraction) m).lo 0, (sinePowerArea (α := Fraction) m).hi 0)) =
  [(0, 4), (-4, 4), (-6, 6)]
-- Two boxes for the power 1: half of 4/5·8/5, with 2 to each side.
#guard ((sinePowerArea (α := Fraction) 1).lo 1, (sinePowerArea (α := Fraction) 1).hi 1) = (-34 / 25, 66 / 25)

-- 4 times 27/125·9/5, less 5 times 243/3125·9/5.
#guard reductionCurve 3 (1 / 3 : Fraction) = 2673 / 3125
-- 2/3, times 4/5, times 6/7.
#guard [0, 1, 2, 3].map (oddShare (α := Fraction)) = [1, 2 / 3, 8 / 15, 16 / 35]
