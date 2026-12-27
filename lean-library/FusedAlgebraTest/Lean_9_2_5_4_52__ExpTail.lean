/-
  Tests of Lean_9_2_5_4_52__ExpTail: the area under e^(−t) from any start, outward. How tests work here: docs/TESTS.md.
-/
import FusedAlgebra.Foundations.Lean_9_2_5_4_52__ExpTail

open Moves Moves.Limits Moves.Limits.Bracket Moves.Limits.NumberCurves Moves.Limits.ExpTail

/-- e^(−t) from 1/2 to 3/2. -/
private def expFromHalf : NumberCurve (1 / 2 : Fraction) (3 / 2) := expNegPiece (1 / 2) (3 / 2) (by decide) (by decide)

-- Five terms at 1/2 and at 1. The slope bound and the gap are the ceiling and twice the next term at 3/2, the far end.
#guard (expFromHalf.approx 0 (1 / 2), expFromHalf.approx 0 1) = (233 / 384, 3 / 8)
#guard (expFromHalf.slope, expFromHalf.gap 0) = (181 / 40, 81 / 640)

/-- The area under e^(−t) from 1/2 to 1/2 + j. -/
private def fromHalf (j : Nat) : Bracket Fraction := tailArea (1 / 2) (by decide) j

#guard ((fromHalf 0).lo 0, (fromHalf 0).hi 0) = (0, 0)
-- One box: the height at 1/2, with half of the slope bound and the gap to each side.
#guard ((fromHalf 1).lo 0, (fromHalf 1).hi 0) = (233 / 384 - 181 / 80 - 81 / 640, 233 / 384 + 181 / 80 + 81 / 640)
-- Out to 5/2 it is e^(−1/2) − e^(−5/2), about 0.5244.
#guard 1 / 4 < (fromHalf 2).lo 7 ∧ (fromHalf 2).hi 7 < 3 / 4
-- One box of width 2 out to 5/2: seven terms at 1/2, the ceiling at 5/2 for the slope, and twice the next term for the gap.
#guard ((fromHalf 2).lo 0, (fromHalf 2).hi 0) =
  (27949 / 23040 - 32933 / 1344 - 15625 / 32256, 27949 / 23040 + 32933 / 1344 + 15625 / 32256)

-- 4 over 1, 2 and 3.
#guard [0, 1, 2].map (tailOutward (1 / 2 : Fraction) (by decide)).tail = [4, 2, 4 / 3]
#guard ((tailOutward (1 / 2 : Fraction) (by decide)).area 1).hi 0 = 719 / 240
