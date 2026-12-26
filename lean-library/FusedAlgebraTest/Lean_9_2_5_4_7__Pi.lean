/-
  Tests of Lean_9_2_5_4_7__Pi: π as a number given by shrinking brackets. How tests work here: docs/TESTS.md.
-/
import FusedAlgebraTest.SmallBrackets
import FusedAlgebra.Foundations.Lean_9_2_5_4_7__Pi

open Moves Moves.Limits SmallBrackets

-- 16·arctan(1/5) − 4·arctan(1/239), with arctan z = z − z³/3 + z⁵/5 − …. The lower end stops the first sum after an even number
-- of terms and the second after an odd number, and the upper end the other way round.
#guard ((pi (α := Fraction)).lo 0, (pi (α := Fraction)).hi 0) = (-4 / 239, 16 / 5)
#guard (pi (α := Fraction)).lo 1 =
  16 * (1 / 5 - 1 / (3 * 5 ^ 3)) - 4 * (1 / 239 - 1 / (3 * 239 ^ 3) + 1 / (5 * 239 ^ 5))
#guard (pi (α := Fraction)).hi 1 =
  16 * (1 / 5 - 1 / (3 * 5 ^ 3) + 1 / (5 * 5 ^ 5)) - 4 * (1 / 239 - 1 / (3 * 239 ^ 3))
-- After two rounds it is between 3.1415 and 3.1416.
#guard (31415 / 10000 : Fraction) < (pi (α := Fraction)).lo 2 ∧ (pi (α := Fraction)).hi 2 < 31416 / 10000
