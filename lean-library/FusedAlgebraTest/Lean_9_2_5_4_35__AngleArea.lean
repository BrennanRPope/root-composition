/-
  Tests of Lean_9_2_5_4_35__AngleArea: how fast an angle turns, and the angle of a slope up to 1 as a number. How tests work here:
  docs/TESTS.md.
-/
import FusedAlgebraTest.SmallBrackets
import FusedAlgebra.Foundations.Lean_9_2_5_4_35__AngleArea

open Moves Moves.Limits Moves.Limits.AngleArea SmallBrackets

-- 1/(1 + s²): the same for a slope down as for a slope up.
#guard [0, 2, -3].map (angleRate (α := Fraction)) = [1, 1 / 5, 1 / 10]

/-- The angle of slope 1/2. -/
private def angleOfHalf : Bracket Fraction := gregory (1 / 2) (by decide) (by decide)

-- The sums of 1/2 − 1/24 + 1/160 − 1/896 + 1/4608: an even number of terms below, one more above.
#guard [0, 1].map (fun n => (angleOfHalf.lo n, angleOfHalf.hi n)) = [(0, 1 / 2), (11 / 24, 223 / 480)]
