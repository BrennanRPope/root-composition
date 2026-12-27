/-
  Tests of Lean_9_2_5_4_38__SwapOrder: the columns of the wedge t·e^(−t²(1 + s²)), and what each adds up to. How tests work here:
  docs/TESTS.md.
-/
import FusedAlgebraTest.SmallBrackets
import FusedAlgebra.Foundations.Lean_9_2_5_4_38__SwapOrder

open Moves Moves.Limits Moves.Limits.Bracket Moves.Limits.BoxAreas Moves.Limits.SwapOrder SmallBrackets

/-- The column at the slope 1/3, from 0 to 3. -/
private def columnAtThird : RisingFalling (0 : Fraction) 3 := colSide 3 (by decide) (1 / 3)

-- At 3/2: 3/2, and e^(−(9/4 + 1/4)).
#guard (columnAtThird.rising (3 / 2) (by decide)).lo 0 = 3 / 2
#guard ((columnAtThird.falling (3 / 2) (by decide)).lo 0, (columnAtThird.falling (3 / 2) (by decide)).hi 1) =
  ((exp (-5 / 2)).lo 0, (exp (-5 / 2)).hi 1)

-- 1 − e^(−5/2) over 2·10/9, and half of 1 − e^(−9/4).
#guard ((colRule (1 / 3 : Fraction) (3 / 2)).lo 0, (colRule (1 / 3 : Fraction) (3 / 2)).hi 1) =
  (9 / 20 * (1 - (exp (-5 / 2)).hi 0), 9 / 20 * (1 - (exp (-5 / 2)).lo 1))
#guard ((lowConst (3 / 2 : Fraction)).lo 0, (lowConst (3 / 2 : Fraction)).hi 1) =
  (1 / 2 * (1 - (exp (-9 / 4)).hi 0), 1 / 2 * (1 - (exp (-9 / 4)).lo 1))

-- For t from 2 to 3 and s from 1/3 to 1/2: at least 2·e^(−(9 + 9/4)), and at most 3·e^(−(4 + 4/9)).
#guard [0, 1].map (fun m => wedgeFloor (4 : Fraction) (by decide) m 2 3 (1 / 3) (1 / 2)) =
  [2 * (exp (-45 / 4)).lo 0, 2 * (exp (-45 / 4)).lo 1]
#guard [0, 1].map (fun m => wedgeCeiling (4 : Fraction) (by decide) m 2 3 (1 / 3) (1 / 2)) =
  [3 * (exp (-40 / 9)).hi 0, 3 * (exp (-40 / 9)).hi 1]

/-- The columns' areas out to 2, for slopes from 0 to 1. -/
private def columnsToTwo : RisingFalling (0 : Fraction) 1 := wedgeColumns 2 (by decide)

-- At the slope 1/2 with one box: between 0 and 2·2·1. With two: at least 1·e^(−5), and at most 1·1 and 2·e^(−5/4).
#guard (columnsToTwo.rising (1 / 2) (by decide)).lo 0 = 1
#guard ((columnsToTwo.falling (1 / 2) (by decide)).lo 0, (columnsToTwo.falling (1 / 2) (by decide)).hi 0) = (0, 4)
#guard ((columnsToTwo.falling (1 / 2) (by decide)).lo 1, (columnsToTwo.falling (1 / 2) (by decide)).hi 1) =
  ((exp (-5)).lo 0, 1 + 2 * (exp (-5 / 4)).hi 0)

/-- 2, given by its bracket, times the rate 1/(1 + s²). -/
private def twiceAngleRate : RisingFalling (0 : Fraction) 1 :=
  angleBox two
    (fun | 0 => (by decide : (0 : Fraction) ≤ 4) | 1 => (by decide : (0 : Fraction) ≤ 3) | _ + 2 => (by decide : (0 : Fraction) ≤ 2))

#guard firstThree (twiceAngleRate.rising (1 / 2) (by decide)) = [(1, 4), (3 / 2, 3), (2, 2)]
#guard (twiceAngleRate.falling (1 / 2) (by decide)).lo 0 = 4 / 5
