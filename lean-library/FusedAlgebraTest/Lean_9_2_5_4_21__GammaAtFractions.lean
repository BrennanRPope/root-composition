/-
  Tests of Lean_9_2_5_4_21__GammaAtFractions: the curves uⁿ·e^(−u^q), and Γ at fractions. The second number given is one less than q.
  How tests work here: docs/TESTS.md.
-/
import FusedAlgebra.Foundations.Lean_9_2_5_4_21__GammaAtFractions

open Moves Moves.Limits Moves.Limits.NumberCurves Moves.Limits.GammaFractions

/-- u·e^(−u²) between 0 and 1/2. -/
private def tiltedBell : NumberCurve (0 : Fraction) (1 / 2) := fracCurve 1 1 (1 / 2) (by decide)

-- 1/2 times 1 − 1/4 + 1/32, and then −1/384 with it. The gap is half of twice 1/384.
#guard [0, 1].map (fun k => tiltedBell.approx k (1 / 2)) = [25 / 64, 299 / 768]
#guard tiltedBell.gap 0 = 1 / 384
-- Out to 1 there are four terms at first, also at 1/2.
#guard (fracCurve 1 1 (1 : Fraction) (by decide)).approx 0 (1 / 2) = 299 / 768
-- 1/2 times the bell's own 247/192, and 1 + (247/192)/4 for the factor u.
#guard tiltedBell.slope = 503 / 256

-- The flat curve at 0 has nothing to close in on.
#guard ((zeroCurve (2 : Fraction) 5).approx 1 3, (zeroCurve (2 : Fraction) 5).slope, (zeroCurve (2 : Fraction) 5).gap 0) = (0, 0, 0)

-- e^(−u²) from 0 to 1: the left sum is 1, half of the slope bound 11/2 and the gap 1/12.
#guard ((fracArea 0 1 0).lo 0, (fracArea 0 1 0).hi 0) = ((-11 / 6, 23 / 6) : Fraction × Fraction)
-- u·e^(−u³) from 0 to 1: no height at 0, half of the slope bound 33/4 + 15/4, and the same gap.
#guard ((fracArea 1 2 0).lo 0, (fracArea 1 2 0).hi 0) = ((-73 / 12, 73 / 12) : Fraction × Fraction)
#guard (((fracOutward (α := Fraction) 0 1).area 0).lo 0, ((fracOutward (α := Fraction) 1 2).area 0).lo 0) = (-11 / 6, -73 / 12)
#guard ((fracOutward (α := Fraction) 0 1).area 1).lo 0 = (fracArea (α := Fraction) 0 1 1).lo 0
-- e^(−u) from 0 to 2, as on page 9.2.5.4.17: the left sum 2, the error bar 2·67/9 and the gap 2·8/45.
#guard ((fracArea 0 0 1).lo 0, (fracArea 0 0 1).hi 0) = ((-596 / 45, 776 / 45) : Fraction × Fraction)
-- Twice 24, over 1, 2 and 3.
#guard [0, 1, 2].map (fracOutward (α := Fraction) 2 1).tail = [48, 24, 16]
-- Γ(1/2) is twice the area out to infinity, whose first cut leaves room for 4 more on either side.
#guard ((gammaAtFraction 0 1).lo 0, (gammaAtFraction 0 1).hi 0) = ((-35 / 3, 47 / 3) : Fraction × Fraction)
-- Γ(2/3) is three times its area, with room for 12 more.
#guard ((gammaAtFraction 1 2).lo 0, (gammaAtFraction 1 2).hi 0) = ((-217 / 4, 217 / 4) : Fraction × Fraction)
