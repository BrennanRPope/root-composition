/-
  Tests of Lean_7_1_1__AbstractAlgebra: the finite sum that undoes a nilpotent element, on the clock with 8 hours.
  How tests work here: docs/TESTS.md.
-/
import FusedAlgebra.Topics.Lean_7_1_1__AbstractAlgebra

open AbstractAlgebra CircleOp

-- 1 + 2 + 4 = 7, and no terms add to 0.
#guard geom (2 : Int) 3 = 7
#guard geom (2 : Int) 0 = 0

-- On the clock with 8 hours 2 is nilpotent, 2·2·2 = 0. On dial 3 the sum is 1 − 6 + 36 = 31, which reads 7, so the way back
-- is −2·7 = −14, which reads 2: 2 + 2 + 3·4 = 16 = 0.
#guard -2 * geom (-(3 * 2)) 3 = (2 : Fin 8)
example : circK (3 : Fin 8) 2 (-2 * geom (-(3 * 2)) 3) = 0 := nilpotent_element_has_inverse_on_every_dial (by decide) 3

-- The power has to be 0. 3 is not nilpotent there (3·3 = 1), and on dial 5 it meets the wall, 1 + 5·3 = 0: nothing undoes it.
example : ¬ ∃ b, circK (5 : Fin 8) 3 b = 0 := by decide
