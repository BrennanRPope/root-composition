/-
  Tests of Lean_9_2_5_4_31__AreaLog: the rates behind log, and the area under 1/x. How tests work here: docs/TESTS.md.
-/
import FusedAlgebra.Foundations.Lean_9_2_5_4_31__AreaLog

open Moves Moves.Limits Moves.Limits.AreaLog

-- 2, and then 2·9 and 2·81 with it.
#guard [0, 1, 2, 3].map (atRateSum (3 : Fraction)) = [0, 2, 20, 182]
#guard [0, 2, 3].map (zRate (𝕜 := Fraction)) = [2, 2 / 9, 1 / 8]
-- The larger square, on either side, whatever the signs.
#guard (sqTop (3 : Fraction) 4, sqTop (-2 : Fraction) 3, sqTop (-3 : Fraction) 2, sqTop (-3 : Fraction) (-2)) = (16, 9, 9, 9)

/-- The area under 1/x from 2 to 5, which is log(5/2). -/
private def twoToFive : Bracket Fraction := areaUnderReciprocal 2 5 (by decide) (by decide)

-- One box of height 1/2 is 3/2, give or take 9/8. Two of heights 1/2 and 2/7 are 33/28, give or take 9/16.
-- Four are 3/4 of 1/2 + 4/11 + 2/7 + 4/17, give or take 9/32.
#guard [0, 1, 2].map (fun n => (twoToFive.lo n, twoToFive.hi n)) = [(3 / 8, 21 / 8), (69 / 112, 195 / 112), (31719 / 41888, 55281 / 41888)]
-- From 3 to 6, which is log 2: one box of height 1/3 is 1, give or take half of 1/9 · 3 · 3.
#guard ((areaUnderReciprocal (3 : Fraction) 6 (by decide) (by decide)).lo 0,
  (areaUnderReciprocal (3 : Fraction) 6 (by decide) (by decide)).hi 0) = (1 / 2, 3 / 2)
