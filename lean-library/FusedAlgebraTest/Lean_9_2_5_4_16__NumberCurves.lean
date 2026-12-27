/-
  Tests of Lean_9_2_5_4_16__NumberCurves: a curve whose heights are numbers, given by fraction curves that close in on it, and
  e^(−t) as such a curve. How tests work here: docs/TESTS.md.
-/
import FusedAlgebraTest.SmallNumberCurves
import FusedAlgebra.Foundations.Lean_9_2_5_4_16__NumberCurves

open Moves Moves.Limits Moves.Limits.NumberCurves SmallBrackets SmallNumberCurves

/-! ## A line that settles

`settledLine` is 3t, then 3t + 2, and from step 2 on 3t + 3, between 2 and 5. The gaps are 4, 1 and 0, and the slope bound is 4. -/

-- At 2: 6 within 4, 8 within 1, and 9.
#guard firstThree (settledLine.value 2 (by decide)) = [(2, 10), (7, 9), (9, 9)]
-- The left sums are 18, 99/4 + 6 and 225/8 + 9. Off come the error bar, 18, 9 and 9/2, and 3 times the gap, 12, 3 and 0.
#guard [0, 1, 2].map settledLine.areaLo = [-12, 75 / 4, 261 / 8]
#guard [0, 1, 2].map settledLine.areaHi = [48, 171 / 4, 333 / 8]
-- Those cuts already close in step by step. The area under 3t + 3 is 81/2 and stays inside.
#guard firstThree (settledLine.area (by decide)) = [(-12, 48), (75 / 4, 171 / 4), (261 / 8, 333 / 8)]

/-! ## e^(−t) -/

-- The series of e^(1/2) halves from its third term on: 1 + 1/2 + 1/8, and twice 1/48. That of e starts later: 8/3 and twice 1/24.
#guard [1 / 2, 1].map (expSumCeiling (α := Fraction)) = [5 / 3, 11 / 4]

/-- e^(−t) between 0 and 1/2. -/
private def exponentialToHalf : NumberCurve (0 : Fraction) (1 / 2) := expNegCurve (1 / 2) (by decide)

-- Three terms and then four: 1 − t + t²/2, and −t³/6 with it. At 1/2 that is 5/8, and 1/48 less.
#guard ([0, 1].map fun k => (exponentialToHalf.approx k 0, exponentialToHalf.approx k (1 / 2))) = [(1, 5 / 8), (1, 29 / 48)]
#guard exponentialToHalf.slope = 5 / 3
-- Twice the next term of the series of e^(1/2): 2/48 and 2/384.
#guard [0, 1].map exponentialToHalf.gap = [1 / 24, 1 / 192]

-- 1/2 for the first, then (1 + 0)/2, (3 + 3/2)/3 and (9/2 + 9/2)/4.
#guard [0, 1, 2, 3].map (secondCoef (3 : Fraction)) = [0, 1 / 2, 3 / 2, 9 / 4]
-- One term more than the curve has, with a minus: −(1 − 1/2 + 1/8 − 1/48), and at the next step −1/384 with it.
#guard [0, 1].map (fun k => expNegAntiderivative (1 / 2 : Fraction) k (1 / 2)) = [-29 / 48, -233 / 384]
#guard expNegAntiderivative (1 / 2 : Fraction) 0 0 = -1
-- How many terms there are goes by the end of the interval, here 1, and not by t: 5 terms at −1/4.
#guard expNegAntiderivative (1 : Fraction) 0 (1 / 4) = -1595 / 2048
