/-
  Tests of Lean_0_9__FractionCore: the operation on a dial, on fractions.
  Every value is worked out by hand. How tests work here: docs/TESTS.md.
-/
import FusedAlgebra.Topics.Lean_0_9__FractionCore

open FractionCore

-- 3 and 4 on dial 2: 3 + 4 + 2·12 = 31.
#guard opk (2 : Moves.Fraction) 3 4 = 31
-- A third and a quarter on dial one half: 7/12 + 1/24 = 15/24.
#guard opk (1/2 : Moves.Fraction) (1/3) (1/4) = 5/8
-- On dial 0 it is plain adding, and on dial −1 the wall is 1: 1 + 7 − 7.
#guard opk (0 : Moves.Fraction) (1/3) (1/4) = 7/12
#guard opk (-1 : Moves.Fraction) 1 7 = 1
