/-
  Tests of Lean_9_2_5_4_11__ArctanAngle: the turn that a slope makes, without square roots, and twice its angle as a number. How
  tests work here: docs/TESTS.md.
-/
import FusedAlgebra.Foundations.Lean_9_2_5_4_11__ArctanAngle

open Moves Moves.Limits Moves.Limits.ArctanAngle

-- 1 − 4 + 16 and 1 + 4 + 16, one more term each time. With 3 for 2: 1 − 9 + 81 and 1 + 9 + 81.
#guard [0, 1, 2, 3].map (geoAlt (2 : Fraction)) = [0, 1, -3, 13]
#guard geoAlt (3 : Fraction) 3 = 73
#guard [0, 1, 2, 3].map (evenSum (2 : Fraction)) = [0, 1, 5, 21]
#guard evenSum (3 : Fraction) 3 = 91

/-! ## The turn

(1 + 2i)² is −3 + 4i, and its length is 5. (1 + 3i)² is −8 + 6i, and its length is 10. -/

#guard [0, 2, 3, -3].map (fun y : Fraction => (wr y, wi y)) = [(1, 0), (-3 / 5, 4 / 5), (-4 / 5, 3 / 5), (-4 / 5, -3 / 5)]
-- From the first to the second: 12/25 + 12/25 and −9/25 + 16/25. The other way it turns back.
#guard (tr (2 : Fraction) 3, ti (2 : Fraction) 3) = (24 / 25, 7 / 25)
#guard (tr (3 : Fraction) 2, ti (3 : Fraction) 2) = (24 / 25, -7 / 25)
-- 5 + 10i against the turn of 2: −3 + 8 and −6 − 4.
#guard (Fr (2 : Fraction) 5 10, Fi (2 : Fraction) 5 10) = (5, -10)

/-! ## Twice the angle -/

/-- Twice the angle of slope 1/2. -/
private def twiceAngleOfHalf : Bracket Fraction := doubleArctanBracket (1 / 2) (by decide) (by decide)

-- Twice 1/2 − 1/24 + 1/160 − 1/896 + 1/4608: an even number of terms below, one more above.
#guard [0, 1, 2].map (fun n => (twiceAngleOfHalf.lo n, twiceAngleOfHalf.hi n)) =
  [(0, 1), (11 / 12, 223 / 240), (6229 / 6720, 74783 / 80640)]
