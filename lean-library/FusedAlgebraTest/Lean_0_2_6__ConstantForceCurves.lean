/-
  Tests of Lean_0_2_6__ConstantForceCurves: sums of pieces c·tᵖ·e^(μt), read by giving the shape tᵖ·e^(μt) the worth 10p + μ. How
  tests work here: docs/TESTS.md.
-/
import FusedAlgebra.Topics.Lean_0_2_6__ConstantForceCurves

open DecrementPaths ExponentialPolynomial Lean.Grind

/-- Tells tᵖ·e^(μt) apart by its two numbers. -/
def worth (p : Nat) (μ : Int) : Int := 10 * p + μ

/-- What a curve comes to when every shape is worth that much, and some more. -/
def curveReading (f : ExponentialPolynomial Int) (more : Int := 0) : Int := f.total fun p μ => worth p μ + more

-- 5·t²·e^(3t) comes to 5·23, and the steady 7 to 0.
#guard curveReading (piece 5 2 3) = 115
#guard curveReading (steady 7) = 0

-- (t + e^t)·(t − e^t) = t² − e^(2t), which comes to 20 − 2.
#guard curveReading ((piece 1 1 0 + piece 1 0 1) * (piece 1 1 0 - piece 1 0 1)) = 18
-- Powers of t and forces add: t·e^t times 2·t²·e^(−4t) is 2·t³·e^(−3t).
#guard curveReading (piece 1 1 1 * piece 2 2 (-4)) = 2 * 27

-- t²·e^(3t) rises at 3·t²·e^(3t) + 2·t·e^(3t), which comes to 3·23 + 2·13; a steady curve doesn't rise, nor does it borrow a power.
#guard curveReading (rate (piece 1 2 3)) = 95
#guard curveReading (rate (steady 7)) = 0
#guard curveReading (rate ExponentialAreas.climb) 1 = 1

-- The same curve written two ways: e^t + e^t − 2·e^t is nothing, whatever the shapes are worth.
#guard curveReading (piece 1 0 1 + piece 1 0 1 - piece 2 0 1) 4 = 0

-- Survivors of forces 2 and 3 together are the survivors of 5.
#guard curveReading (ExponentialAreas.survivors 2 * ExponentialAreas.survivors 3) = curveReading (ExponentialAreas.survivors 5)
#guard curveReading (ExponentialAreas.survivors 5) = -5
