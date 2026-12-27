/-
  Tests of Lean_7_2_12__ZerosCounted: coefficient lists of Tₙ, and which angle belongs to which zero.
  How tests work here: docs/TESTS.md.
-/
import FusedAlgebra.Topics.Lean_7_2_12__ZerosCounted

open ChebyshevCircle Moves Moves.Limits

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
-- Each bracket is narrow, so a wrong angle could not hide in it.
#guard (zeroAngle (α := Fraction) 3 0).hi 6 - (zeroAngle (α := Fraction) 3 0).lo 6 < 1 / 1000
#guard (zeroAngle (α := Fraction) 3 1).hi 6 - (zeroAngle (α := Fraction) 3 1).lo 6 < 1 / 1000
#guard (zeroAngle (α := Fraction) 3 2).hi 6 - (zeroAngle (α := Fraction) 3 2).lo 6 < 1 / 1000

-- T₁ = x has one zero, and it is the shadow of a quarter turn.
example : ∃ j, j < 1 ∧ (0 : BracketConstructiveReals.BracketConstructiveReal Fraction) = zeroShadow 1 j :=
  every_zero_is_listed_on_circle (n := 1) (by decide) rfl
