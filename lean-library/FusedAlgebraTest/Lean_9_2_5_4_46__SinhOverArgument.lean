/-
  Tests of Lean_9_2_5_4_46__SinhOverArgument: sinh, and twice its coefficients. How tests work here: docs/TESTS.md.
-/
import FusedAlgebra.Foundations.Lean_9_2_5_4_46__SinhOverArgument

open Moves Moves.Limits Moves.Limits.Bracket Moves.Limits.SinhOverArgument

-- Twice 1, 1/3! and 1/5! at the odd places, and nothing at the even ones.
#guard [0, 1, 2, 3, 4, 5].map (oddCoeff (α := Fraction)) = [0, 2, 0, 1 / 3, 0, 1 / 60]

-- Half of e² less e^(−2), which is about 3.6269. Turned round below 0, and 0 at 0.
#guard ((sinh (2 : Fraction)).lo 0, (sinh (2 : Fraction)).hi 1) =
  (1 / 2 * ((exp 2).lo 0 - (exp (-2)).hi 0), 1 / 2 * ((exp 2).hi 1 - (exp (-2)).lo 1))
#guard 3626 / 1000 < (sinh (2 : Fraction)).lo 6 ∧ (sinh (2 : Fraction)).hi 6 < 3627 / 1000
#guard -3627 / 1000 < (sinh (-2 : Fraction)).lo 6 ∧ (sinh (-2 : Fraction)).hi 6 < -3626 / 1000
#guard ((sinh (0 : Fraction)).lo 0, (sinh (0 : Fraction)).hi 0) = (0, 0)
