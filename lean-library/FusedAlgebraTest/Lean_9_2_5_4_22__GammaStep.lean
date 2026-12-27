/-
  Tests of Lean_9_2_5_4_22__GammaStep: the pieces of Γ(s + 1) = s·Γ(s) at fractions. The second number given is one less than q.
  How tests work here: docs/TESTS.md.
-/
import FusedAlgebraTest.SmallBrackets
import FusedAlgebra.Foundations.Lean_9_2_5_4_22__GammaStep

open Moves Moves.Limits Moves.Limits.NumberCurves Moves.Limits.GammaStep SmallBrackets

#guard [0, 1, 2].map (overQ (α := Fraction)) = [1, 1 / 2, 1 / 3]
-- (2 + 1)/(3 + 1), and the other way round.
#guard (frac (α := Fraction) 2 3, frac (α := Fraction) 3 2) = (3 / 4, 4 / 3)

/-- u²·e^(−u²) less half of e^(−u²), between 0 and 1/2. -/
private def halfStep : NumberCurve (0 : Fraction) (1 / 2) := stepCurve 0 1 (1 / 2) (by decide)

-- At 1/2: 1/4 times 25/32, less half of 299/384, which is one step further along the bell.
#guard halfStep.approx 0 (1 / 2) = -149 / 768
-- At 1/4: 1/16 times 481/512, less half of 481/512 − 1/24576.
#guard halfStep.approx 0 (1 / 4) = -20201 / 49152
-- 1/4 of 1/192, and half of 1/3072.
#guard halfStep.gap 0 = 3 / 2048

/-- u⁴·e^(−u³) less two thirds of u·e^(−u³), between 0 and 1/2. -/
private def twoThirdsStep : NumberCurve (0 : Fraction) (1 / 2) := stepCurve 1 2 (1 / 2) (by decide)

-- At 1/2: 1/16 times 113/128, less 1/3 of 2711/3072. The gaps are 1/16 of 1/1536 and 1/3 of 1/49152.
#guard (twoThirdsStep.approx 0 (1 / 2), twoThirdsStep.gap 0) = (-4405 / 18432, 7 / 147456)

-- −(1/2)·e^(−1), and −(1/4)·e^(−1/2). At step 0 those are from 103/280 to 14833/40320 and from 2329/3840 to 27949/46080.
#guard ((endTerm 0 1 (1 : Fraction)).lo 0, (endTerm 0 1 (1 : Fraction)).hi 0) = (-14833 / 80640, -103 / 560)
#guard ((endTerm 1 0 (1 / 2 : Fraction)).lo 0, (endTerm 1 0 (1 / 2 : Fraction)).hi 0) = (-27949 / 184320, -2329 / 15360)
-- −(1/16)·e^(−1/4), whose first six and seven terms add up to 95699/122880 and 2296777/2949120.
#guard ((endTerm 2 1 (1 / 2 : Fraction)).lo 0, (endTerm 2 1 (1 / 2 : Fraction)).hi 0) = (-2296777 / 47185920, -95699 / 1966080)

-- 2/3 of twice 6/2, and 2·3! over 2.
#guard stepBound (α := Fraction) 1 2 1 = 10
-- 3/4 of twice 24/5, and 2·4! over 5.
#guard stepBound (α := Fraction) 2 3 4 = 84 / 5
