/-
  Tests of Lean_9_2_5_4_37__HalfSquare: a height read at any point, the bell e^(−t²), and the rows of a square under two bells.
  How tests work here: docs/TESTS.md.
-/
import FusedAlgebra.Foundations.Lean_9_2_5_4_37__HalfSquare

open Moves Moves.Limits Moves.Limits.Bracket Moves.Limits.BoxAreas Moves.Limits.HalfSquare

/-- The height 10·t, given from 1 to 3 only. -/
private def tenTimes : Heights (1 : Fraction) 3 := fun t _ => ofRat (10 * t)

-- Both ends count, and outside the height is 0.
#guard [0, 1, 2, 3, 4].map (fun t => (atPt tenTimes t).lo 0) = [0, 10, 20, 30, 0]
-- To the left of 1 the line itself would give −10 and 5.
#guard [-1, 1 / 2].map (fun t => (atPt tenTimes t).lo 0) = [0, 0]

/-- e^(−t²) from 1 to 2. -/
private def bellFromOneToTwo : RisingFalling (1 : Fraction) 2 := bellOn 1 2 (by decide) (by decide)

#guard ((bellFromOneToTwo.rising (3 / 2) (by decide)).lo 0, (bellFromOneToTwo.rising (3 / 2) (by decide)).hi 0) = (1, 1)
#guard ((bellFromOneToTwo.falling (3 / 2) (by decide)).lo 0, (bellFromOneToTwo.falling (3 / 2) (by decide)).hi 1) =
  ((exp (-9 / 4)).lo 0, (exp (-9 / 4)).hi 1)

-- From 0 to 2 one box is at least e^(−4) high and at most 1. Two boxes are at least e^(−1) and e^(−4) high, and at most 1 and e^(−1).
#guard ((bellArea (2 : Fraction) (by decide)).lo 0, (bellArea (2 : Fraction) (by decide)).hi 0) = (2 * (exp (-4)).lo 0, 2)
#guard ((bellArea (2 : Fraction) (by decide)).lo 1, (bellArea (2 : Fraction) (by decide)).hi 1) =
  ((exp (-1)).lo 0 + (exp (-4)).lo 0, 1 + (exp (-1)).hi 0)

/-- The bell's area so far times the bell, from 0 to 3. -/
private def areaTimesBell : RisingFalling (0 : Fraction) 3 := bellAreaSide 3 (by decide)

-- At 3/2: one box from 0 to 3/2, at least e^(−9/4) high and at most 1, and then e^(−9/4).
#guard ((areaTimesBell.rising (3 / 2) (by decide)).lo 0, (areaTimesBell.rising (3 / 2) (by decide)).hi 0) =
  (3 / 2 * (exp (-9 / 4)).lo 0, 3 / 2)
#guard ((areaTimesBell.falling (3 / 2) (by decide)).lo 0, (areaTimesBell.falling (3 / 2) (by decide)).hi 1) =
  ((exp (-9 / 4)).lo 0, (exp (-9 / 4)).hi 1)

-- In the row 3/2, at the slope 1/3: 3/2, and e^(−(9/4 + 1/4)).
#guard ((rowSide (3 / 2 : Fraction) (by decide)).rising (1 / 3) (by decide)).lo 0 = 3 / 2
#guard (((rowSide (3 / 2 : Fraction) (by decide)).falling (1 / 3) (by decide)).lo 0,
  ((rowSide (3 / 2 : Fraction) (by decide)).falling (1 / 3) (by decide)).hi 1) = ((exp (-5 / 2)).lo 0, (exp (-5 / 2)).hi 1)
