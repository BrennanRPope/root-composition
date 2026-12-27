/-
  Tests of Lean_9_2_5_4_32__ExpOfLog: the cut points from 1 to y, and e^(log) there. How tests work here: docs/TESTS.md.
-/
import FusedAlgebraTest.SmallBrackets
import FusedAlgebra.Foundations.Lean_9_2_5_4_32__ExpOfLog

open Moves Moves.Limits Moves.Limits.ExpOfLog SmallBrackets

-- From 1 to 4 in three steps, and the third of four from 1 to 2.
#guard [0, 1, 2, 3].map (cutPoint (4 : Fraction) 3) = [1, 2, 3, 4]
#guard cutPoint (2 : Fraction) 4 3 = 7 / 4

/-- The number is inside the bracket at that step, and neither end is a tenth away from it. -/
private def closeTo (number : Fraction) (step : Nat) (bracket : Bracket Fraction) : Bool :=
  number - 1 / 10 < bracket.lo step ∧ bracket.lo step ≤ number ∧ number ≤ bracket.hi step ∧ bracket.hi step < number + 1 / 10

-- At the cut points 1, 2 and 3, e^(log) gives 1, 2 and 3 back.
#guard firstThree (expLogAt (show (1 : Fraction) ≤ 4 by decide) 3 0) = [(1, 1), (1, 1), (1, 1)]
#guard closeTo 2 8 (expLogAt (show (1 : Fraction) ≤ 4 by decide) 3 1)
#guard closeTo 3 8 (expLogAt (show (1 : Fraction) ≤ 4 by decide) 3 2)
-- At the third of four cut points from 1 to 2, 7/4.
#guard closeTo (7 / 4) 8 (expLogAt (show (1 : Fraction) ≤ 2 by decide) 4 3)
-- From one cut point to the next it grows by 2/1, 3/2 and 4/3.
#guard closeTo 2 8 (expRiseAt (show (1 : Fraction) ≤ 4 by decide) 3 0)
#guard closeTo (3 / 2) 8 (expRiseAt (show (1 : Fraction) ≤ 4 by decide) 3 1)
#guard closeTo (4 / 3) 11 (expRiseAt (show (1 : Fraction) ≤ 4 by decide) 3 2)
