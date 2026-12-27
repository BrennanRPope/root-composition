/-
  Tests of Lean_9_2_5_4_30__AreasUnderExp: the area under tᵖ·e^(Xt) from 0 to 1. How tests work here: docs/TESTS.md.
-/
import FusedAlgebraTest.SmallBrackets
import FusedAlgebra.Foundations.Lean_9_2_5_4_30__AreasUnderExp

open Moves Moves.Limits Moves.Limits.Bracket Moves.Limits.CosOfNumber Moves.Limits.AreasUnderExp SmallBrackets

-- The weights are the areas under 1, t, t², and under t², t³, t⁴.
#guard [0, 1, 2].map (areaWeight (α := Fraction) 0) = [1, 1 / 2, 1 / 3]
#guard [0, 1, 2].map (areaWeight (α := Fraction) 2) = [1 / 3, 1 / 4, 1 / 5]

-- Three terms at X = 2: 1 + 2/2 + 2/3 = 8/3, and for p = 1, 1/2 + 2/3 + 2/4 = 5/3.
#guard seriesAt (areaWeight 0) (2 : Fraction) 3 = 8 / 3
#guard seriesAt (areaWeight 1) (2 : Fraction) 3 = 5 / 3

-- At X = 0 the area is 1/(p + 1), with no width at all: nothing is divided by X.
#guard firstThree (areaUnderPowerTimesExp 0 (ofRat (0 : Fraction))) = [(1, 1), (1, 1), (1, 1)]
#guard firstThree (areaUnderPowerTimesExp 2 (ofRat (0 : Fraction))) = [(1 / 3, 1 / 3), (1 / 3, 1 / 3), (1 / 3, 1 / 3)]

/-- The bracket at step n holds the decimal and is no wider than the width. -/
def closesOn (X : Bracket Fraction) (n : Nat) (decimal width : Fraction) : Bool :=
  decide (X.lo n ≤ decimal) && decide (decimal ≤ X.hi n) && decide (X.hi n - X.lo n ≤ width)

-- Under e^t the area is e − 1 = 1.71828…, under e^(−t) it is 1 − 1/e = 0.63212…, under t·e^t it is exactly 1.
#guard closesOn (areaUnderPowerTimesExp 0 (ofRat 1)) 6 (171828 / 100000) (1 / 1000)
#guard closesOn (areaUnderPowerTimesExp 0 (ofRat (-1))) 6 (63212 / 100000) (1 / 1000)
#guard closesOn (areaUnderPowerTimesExp 1 (ofRat 1)) 6 1 (1 / 1000)
-- and not on a number near by.
#guard !closesOn (areaUnderPowerTimesExp 1 (ofRat 1)) 6 (101 / 100) (1 / 1000)
