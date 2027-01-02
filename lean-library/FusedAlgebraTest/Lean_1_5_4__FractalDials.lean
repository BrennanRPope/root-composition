/-
  Tests of Lean_1_5_4__FractalDials: the operation on dial 1.
  Every value is worked out by hand. How tests work here: docs/TESTS.md.
-/
import FusedAlgebra.Topics.Lean_1_5_4__FractalDials

open FractalDials

-- 2 and 4: 2 + 4 + 8 = 14, which is 3·5 less 1.
#guard mulAdd 2 4 = 14
-- The wall is −1: −1 + 5 − 5.
#guard mulAdd (-1) 5 = -1
