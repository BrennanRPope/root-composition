/-
  Tests of Lean_9_2_5_1__DividingOutAPoint: leading coefficients, dividing out a point, and differences of coefficient lists.
  How tests work here: docs/TESTS.md.
-/
import FusedAlgebra.Foundations.Lean_9_2_5_1__DividingOutAPoint

open Moves.InvariantDerivative

/-! ## Lists of coefficients, lowest power first -/

-- 5 + 6x + 7x² has 7 in front of its highest power. The empty list has 0 there.
#guard leadingCoefficient ([5, 6, 7] : List Int) = 7
#guard leadingCoefficient ([5] : List Int) = 5
#guard leadingCoefficient ([] : List Int) = 0

-- x² − 5x + 6 is (x − 2)(x − 3), so dividing out 2 leaves −3 + x. Its value at 4 is 2, so (p(x) − 2)/(x − 4) = −1 + x: with x = 0,
-- (6 − 2)/(−4) = −1.
#guard divideOutPoint 2 ([6, -5, 1] : List Int) = [-3, 1]
#guard divideOutPoint 4 ([6, -5, 1] : List Int) = [-1, 1]
#guard divideOutPoint 2 ([6] : List Int) = []
#guard divideOutPoint 2 ([] : List Int) = []

-- Place by place, with either list the longer one.
#guard coefficientDifference ([5, 6, 7] : List Int) [1, 2] = [4, 4, 7]
#guard coefficientDifference ([5] : List Int) [1, 2, 3] = [4, -2, -3]
#guard coefficientDifference ([] : List Int) [] = []
