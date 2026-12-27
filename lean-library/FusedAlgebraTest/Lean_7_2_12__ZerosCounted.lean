/-
  Tests of Lean_7_2_12__ZerosCounted: coefficient lists of Tₙ, dividing out a point, and which angle belongs to which zero.
  How tests work here: docs/TESTS.md.
-/
import FusedAlgebra.Topics.Lean_7_2_12__ZerosCounted

open ChebyshevCircle Moves Moves.Limits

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

/-! ## The coefficients of Tₙ -/

-- T₀ = 1, T₁ = x, T₂ = 2x² − 1, T₃ = 4x³ − 3x and T₄ = 8x⁴ − 8x² + 1.
#guard multipleAngleCoefficients (R := Int) 0 = [1]
#guard multipleAngleCoefficients (R := Int) 1 = [0, 1]
#guard multipleAngleCoefficients (R := Int) 2 = [-1, 0, 2]
#guard multipleAngleCoefficients (R := Int) 3 = [0, -3, 0, 4]
#guard multipleAngleCoefficients (R := Int) 4 = [1, 0, -8, 0, 8]

/-! ## The angles of the zeros

  A quarter turn is 1.5707…, so for n = 3 the angles are 0.5235…, 1.5707… and 2.6179…: a third of 1, 3 and 5 quarter turns. -/

#guard (zeroAngle (α := Fraction) 3 0).lo 6 ≤ 5236 / 10000 ∧ 5235 / 10000 ≤ (zeroAngle (α := Fraction) 3 0).hi 6
#guard (zeroAngle (α := Fraction) 3 1).lo 6 ≤ 15708 / 10000 ∧ 15707 / 10000 ≤ (zeroAngle (α := Fraction) 3 1).hi 6
#guard (zeroAngle (α := Fraction) 3 2).lo 6 ≤ 26180 / 10000 ∧ 26179 / 10000 ≤ (zeroAngle (α := Fraction) 3 2).hi 6
#guard (zeroAngle (α := Fraction) 3 2).hi 6 - (zeroAngle (α := Fraction) 3 2).lo 6 < 1 / 1000

-- T₁ = x has one zero, and it is the shadow of a quarter turn.
example : ∃ j, j < 1 ∧ (0 : BracketConstructiveReals.BracketConstructiveReal Fraction) = zeroShadow 1 j :=
  every_zero_is_listed_on_circle (n := 1) (by decide) rfl
