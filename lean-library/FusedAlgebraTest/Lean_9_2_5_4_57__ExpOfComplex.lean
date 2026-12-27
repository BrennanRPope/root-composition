/-
  Unit tests for 9.2.5.4.57, e, cos and sin of a constructive real and e to a complex number. A constructive real can't be
  printed, so each test has two halves: the value is the number of a stated bracket, and that bracket closes on a number worked
  by hand. How tests work here: docs/TESTS.md.
-/
import FusedAlgebraTest.SmallBrackets
import FusedAlgebra.Foundations.Lean_9_2_5_4_57__ExpOfComplex

open Moves Moves.Limits SmallBrackets Moves.Limits.Bracket Moves.Limits.BracketConstructiveReals Moves.Limits.ExpOfComplex
open Moves.Limits.PowerOfNumber Moves.Limits.CosOfNumber

private abbrev one : Bracket Fraction := ofRat 1

-- e = 2.71828…, cos 1 = 0.54030…, sin 1 = 0.84147….
example : expOfConstructiveReal (BracketConstructiveReal.mk one) = BracketConstructiveReal.mk (expOfNumber one) := rfl
#guard closesBetween (expOfNumber one) 8 (27182 / 10000) (27183 / 10000)
example : cosOfConstructiveReal (BracketConstructiveReal.mk one) = BracketConstructiveReal.mk (cosOfNumber one) := rfl
#guard closesBetween (cosOfNumber one) 8 (5403 / 10000) (5404 / 10000)
example : sinOfConstructiveReal (BracketConstructiveReal.mk one) = BracketConstructiveReal.mk (sinOfNumber one) := rfl
#guard closesBetween (sinOfNumber one) 8 (8414 / 10000) (8415 / 10000)

-- A value read off a bracket that closes in: e^(1/4) = 1.28402….
example : expOfConstructiveReal (BracketConstructiveReal.mk quarter) = BracketConstructiveReal.mk (expOfNumber quarter) := rfl
#guard closesBetween (expOfNumber quarter) 8 (12840 / 10000) (12841 / 10000)

-- e^(1 + i/4), off both axes: e·cos(1/4) = 2.63377… and e·sin(1/4) = 0.67251…. With cos and sin turned round, or the two parts
-- of the exponent, neither line would hold.
example : expOfComplex ⟨BracketConstructiveReal.mk one, BracketConstructiveReal.mk quarter⟩
    = ⟨BracketConstructiveReal.mk (mul (expOfNumber one) (cosOfNumber quarter)), BracketConstructiveReal.mk (mul (expOfNumber one) (sinOfNumber quarter))⟩ := rfl
#guard closesBetween (mul (expOfNumber one) (cosOfNumber quarter)) 8 (26337 / 10000) (26339 / 10000)
#guard closesBetween (mul (expOfNumber one) (sinOfNumber quarter)) 8 (6725 / 10000) (6726 / 10000)
